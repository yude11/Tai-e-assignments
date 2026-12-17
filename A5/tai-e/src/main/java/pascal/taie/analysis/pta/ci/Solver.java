/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.pta.ci;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraphs;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.DefaultCallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.ci.WorkList.Entry;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StmtVisitor;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.language.type.Type;

import java.util.List;

class Solver {

    private static final Logger logger = LogManager.getLogger(Solver.class);

    private final HeapModel heapModel;

    private DefaultCallGraph callGraph;

    private PointerFlowGraph pointerFlowGraph;

    private WorkList workList;

    private StmtProcessor stmtProcessor;

    private ClassHierarchy hierarchy;

    Solver(HeapModel heapModel) {
        this.heapModel = heapModel;
    }

    /**
     * Runs pointer analysis algorithm.
     */
    void solve() {
        initialize();
        analyze();
    }

    /**
     * Initializes pointer analysis.
     */
    private void initialize() {
        workList = new WorkList();
        pointerFlowGraph = new PointerFlowGraph();
        callGraph = new DefaultCallGraph();
        stmtProcessor = new StmtProcessor();
        hierarchy = World.get().getClassHierarchy();
        // initialize main method
        JMethod main = World.get().getMainMethod();
        callGraph.addEntryMethod(main);
        addReachable(main);
    }

    /**
     * Processes new reachable method.
     */
    private void addReachable(JMethod method) {
        if (!callGraph.contains(method)) {
            callGraph.addReachableMethod(method);
            for (Stmt stmt :method.getIR().getStmts()) {
                stmt.accept(stmtProcessor);
            }
        }
    }

    /**
     * Processes statements in new reachable methods.
     */
    private class StmtProcessor implements StmtVisitor<Void> {
        public Void visit(New newstmt) {
            Pointer p = pointerFlowGraph.getVarPtr(newstmt.getLValue());
            Obj obj = heapModel.getObj(newstmt);
            workList.addEntry(p, new PointsToSet(obj));
            return null;
        }

        public Void visit(Copy copy) {
            Pointer source = pointerFlowGraph.getVarPtr(copy.getRValue());
            Pointer target = pointerFlowGraph.getVarPtr(copy.getLValue());
            addPFGEdge(source, target);
            return null;
        }

        public Void visit(LoadField load) {
            if (load.isStatic()) {
                JField field = load.getFieldRef().resolve();
                Pointer source = pointerFlowGraph.getStaticField(field);
                Pointer target = pointerFlowGraph.getVarPtr(load.getLValue());
                addPFGEdge(source, target);
            }
            return null;
        }

        public Void visit(StoreField store) {
            if (store.isStatic()) {
                JField field = store.getFieldRef().resolve();
                Pointer source = pointerFlowGraph.getVarPtr(store.getRValue());
                Pointer target = pointerFlowGraph.getStaticField(field);
                addPFGEdge(source, target); 
            }
            return null;
        }

        @Override
        public Void visit(Invoke invoke) {
            if (invoke.isStatic()) {
                JMethod callee = resolveCallee(null, invoke);
                if (callee != null) {
                    addCall(invoke, callee);
                }
            }
            return null;
        }
    }

    /**
     * Adds the call graph edge and pointer flow edges for a resolved call.
     */
    private void addCall(Invoke invoke, JMethod callee) {
        if (!callGraph.addEdge(new Edge<>(
                CallGraphs.getCallKind(invoke), invoke, callee))) {
            return;
        }
        addReachable(callee);
        List<Var> args = invoke.getInvokeExp().getArgs();
        List<Var> params = callee.getIR().getParams();
        for (int i = 0; i < args.size(); i++) {
            addPFGEdge(pointerFlowGraph.getVarPtr(args.get(i)),
                    pointerFlowGraph.getVarPtr(params.get(i)));
        }
        Var result = invoke.getResult();
        if (result != null) {
            Pointer resultPtr = pointerFlowGraph.getVarPtr(result);
            for (Var ret : callee.getIR().getReturnVars()) {
                addPFGEdge(pointerFlowGraph.getVarPtr(ret), resultPtr);
            }
        }
    }

    /**
     * Adds an edge "source -> target" to the PFG.
     */
    private void addPFGEdge(Pointer source, Pointer target) {
        if (pointerFlowGraph.addEdge(source, target)) {
            if (!source.getPointsToSet().isEmpty()) {
                workList.addEntry(target, source.getPointsToSet());
            }
        }
    }

    /**
     * Processes work-list entries until the work-list is empty.
     */
    private void analyze() {
        callGraph.entryMethods().forEach(this::addReachable);
        while (!workList.isEmpty()) {
            Entry e = workList.pollEntry();
            PointsToSet delta = propagate(e.pointer(), e.pointsToSet());
            Pointer n = e.pointer();
            if (n instanceof VarPtr varPtr) {
                Var var = varPtr.getVar();
                for (Obj obj : delta) {
                    for (LoadField stmt : var.getLoadFields()) {
                        JField field = stmt.getFieldRef().resolve();
                        Pointer source = pointerFlowGraph.getInstanceField(obj, field);
                        Pointer target = pointerFlowGraph.getVarPtr(stmt.getLValue());
                        addPFGEdge(source, target);
                    }
                    for (StoreField stmt : var.getStoreFields()) {
                        JField field = stmt.getFieldRef().resolve();
                        Pointer source = pointerFlowGraph.getVarPtr(stmt.getRValue());
                        Pointer target = pointerFlowGraph.getInstanceField(obj, field);
                        addPFGEdge(source, target);
                    }
                    for (LoadArray stmt : var.getLoadArrays()) {
                        Pointer source = pointerFlowGraph.getArrayIndex(obj);
                        Pointer target = pointerFlowGraph.getVarPtr(stmt.getLValue());
                        addPFGEdge(source, target);
                    }
                    for (StoreArray stmt : var.getStoreArrays()) {
                        Pointer source = pointerFlowGraph.getVarPtr(stmt.getRValue());
                        Pointer target = pointerFlowGraph.getArrayIndex(obj);
                        addPFGEdge(source, target);
                    }
                    processCall(var, obj);
                }
            }

        }
    }

    /**
     * Propagates pointsToSet to pt(pointer) and its PFG successors,
     * returns the difference set of pointsToSet and pt(pointer).
     */
    private PointsToSet propagate(Pointer pointer, PointsToSet pointsToSet) {
        PointsToSet pt = pointer.getPointsToSet();
        PointsToSet delta = new PointsToSet();
        for (Obj o : pointsToSet.getObjects()) {
            if (!pt.contains(o)) {
                delta.addObject(o);
            }
        }
        if (!delta.isEmpty()) {
            delta.objects().forEach(pt::addObject);
            for (Pointer p : pointerFlowGraph.getSuccsOf(pointer)) {
                workList.addEntry(p, delta);
            }
        }
        return delta;
    }

    /**
     * Processes instance calls when points-to set of the receiver variable changes.
     *
     * @param var the variable that holds receiver objects
     * @param recv a new discovered object pointed by the variable.
     */
    private void processCall(Var var, Obj recv) {
        for (Invoke invoke : var.getInvokes()) {
            JMethod callee = resolveCallee(recv, invoke);
            if (callee == null) {
                continue;
            }
            addCall(invoke, callee);
            Var thisVar = callee.getIR().getThis();
            if (thisVar != null) {
                workList.addEntry(pointerFlowGraph.getVarPtr(thisVar),
                        new PointsToSet(recv));
            }
        }
    }

    /**
     * Resolves the callee of a call site with the receiver object.
     *
     * @param recv     the receiver object of the method call. If the callSite
     *                 is static, this parameter is ignored (i.e., can be null).
     * @param callSite the call site to be resolved.
     * @return the resolved callee.
     */
    private JMethod resolveCallee(Obj recv, Invoke callSite) {
        Type type = recv != null ? recv.getType() : null;
        return CallGraphs.resolveCallee(type, callSite);
    }

    CIPTAResult getResult() {
        return new CIPTAResult(pointerFlowGraph, callGraph);
    }
}
