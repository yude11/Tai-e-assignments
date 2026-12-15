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

package pascal.taie.analysis.dataflow.analysis;

import pascal.taie.analysis.MethodAnalysis;
import pascal.taie.analysis.dataflow.analysis.constprop.CPFact;
import pascal.taie.analysis.dataflow.analysis.constprop.ConstantPropagation;
import pascal.taie.analysis.dataflow.analysis.constprop.Value;
import pascal.taie.analysis.dataflow.fact.DataflowResult;
import pascal.taie.analysis.dataflow.fact.SetFact;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.analysis.graph.cfg.Edge;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.*;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;

import java.util.*;

public class DeadCodeDetection extends MethodAnalysis {

    public static final String ID = "deadcode";

    public DeadCodeDetection(AnalysisConfig config) {
        super(config);
    }

    @Override
    public Set<Stmt> analyze(IR ir) {
        // obtain CFG
        CFG<Stmt> cfg = ir.getResult(CFGBuilder.ID);
        // obtain result of constant propagation
        DataflowResult<Stmt, CPFact> constants =
                ir.getResult(ConstantPropagation.ID);
        // obtain result of live variable analysis
        DataflowResult<Stmt, SetFact<Var>> liveVars =
                ir.getResult(LiveVariableAnalysis.ID);
        // keep statements (dead code) sorted in the resulting set
        Set<Stmt> deadCode = new TreeSet<>(Comparator.comparing(Stmt::getIndex));
        Set<Stmt> deadAssignments = new HashSet<>();
        // 1 detect unreachable code
        // 1.1 detect control-flow unreachable code
        // 1.2 detect unreachable branch
        ArrayDeque<Stmt> queue = new ArrayDeque<>();
        Set<Stmt> visited = new HashSet<>();
        queue.add(cfg.getEntry());
        while (!queue.isEmpty()) {
            Stmt s = queue.removeFirst();
            if (visited.contains(s)) {
                continue;
            }
            visited.add(s);
            if (s instanceof AssignStmt assign) {
                SetFact<Var> liveOut = liveVars.getOutFact(assign);
                assign.getDef().ifPresent(def -> {
                    if (def instanceof Var lhs
                            && !liveOut.contains(lhs)
                            && hasNoSideEffect(assign.getRValue())) {
                        deadAssignments.add(assign);
                    }
                });
            }
            if (s instanceof If i) {
                Value v = ConstantPropagation.evaluate
                        (i.getCondition(), constants.getInFact(s));
                if (v.isConstant()) {
                    Edge.Kind Kind = v.getConstant() == 1
                            ? Edge.Kind.IF_TRUE
                            : Edge.Kind.IF_FALSE;
                    for (Edge<Stmt> edge : cfg.getOutEdgesOf(i)) {
                        if (edge.getKind() == Kind) {
                            Stmt target = edge.getTarget();
                            if (!visited.contains(target)) {
                                queue.addLast(target);
                            }
                        }
                    }
                    continue;
                }
            } else if (s instanceof SwitchStmt c) {
                Value value = ConstantPropagation.evaluate(c.getVar(), constants.getInFact(c));
                if (value.isConstant()) {
                    int v =  value.getConstant();
                    Edge<Stmt> defaultEdge = null;
                    Edge<Stmt> selectedEdge = null;
                    for (Edge<Stmt> edge : cfg.getOutEdgesOf(c)) {
                        if (edge.isSwitchCase() && edge.getCaseValue() == v) {
                            selectedEdge = edge;
                            break;
                        } else if (edge.getKind() == Edge.Kind.SWITCH_DEFAULT) {
                            defaultEdge = edge;
                        }
                    }
                    if (selectedEdge == null) {
                        selectedEdge = defaultEdge;
                    }
                    if (selectedEdge != null && !visited.contains(selectedEdge.getTarget())) {
                        queue.addLast(selectedEdge.getTarget());
                    }
                    continue;
                }
            }
            for (Stmt stmt : cfg.getSuccsOf(s)) {
                if (!visited.contains(stmt)) {
                    queue.addLast(stmt);
                }
            }

        }
        for (Stmt s : ir.getStmts()) {
            if (!visited.contains(s) || deadAssignments.contains(s)) {
                deadCode.add(s);
            }
        }
        // 2 detect dead assignment
        return deadCode;
    }

    /**
     * @return true if given RValue has no side effect, otherwise false.
     */
    private static boolean hasNoSideEffect(RValue rvalue) {
        // new expression modifies the heap
        if (rvalue instanceof NewExp ||
                // cast may trigger ClassCastException
                rvalue instanceof CastExp ||
                // static field access may trigger class initialization
                // instance field access may trigger NPE
                rvalue instanceof FieldAccess ||
                // array access may trigger NPE
                rvalue instanceof ArrayAccess) {
            return false;
        }
        if (rvalue instanceof ArithmeticExp) {
            ArithmeticExp.Op op = ((ArithmeticExp) rvalue).getOperator();
            // may trigger DivideByZeroException
            return op != ArithmeticExp.Op.DIV && op != ArithmeticExp.Op.REM;
        }
        return true;
    }
}
