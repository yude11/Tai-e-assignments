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

package pascal.taie.analysis.dataflow.analysis.constprop;

import pascal.taie.analysis.dataflow.analysis.AbstractDataflowAnalysis;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.BinaryExp;
import pascal.taie.ir.exp.BitwiseExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.ShiftExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

public class ConstantPropagation extends
        AbstractDataflowAnalysis<Stmt, CPFact> {

    public static final String ID = "constprop";

    public ConstantPropagation(AnalysisConfig config) {
        super(config);
    }

    @Override
    public boolean isForward() {
        return true;
    }

    @Override
    public CPFact newBoundaryFact(CFG<Stmt> cfg) {
        return new CPFact();
    }

    @Override
    public CPFact newInitialFact() {
        return new CPFact();
    }

    @Override
    public void meetInto(CPFact fact, CPFact target) {
        fact.entries().forEach(entry -> {
            Var var = entry.getKey();
            target.update(var, meetValue(entry.getValue(), target.get(var)));
        });
        target.entries().toList().forEach(entry -> {
            if (!fact.keySet().contains(entry.getKey())) {
                target.update(entry.getKey(), meetValue(Value.getUndef(), entry.getValue()));
            }
        });
    }

    /**
     * Meets two Values.
     */
    public Value meetValue(Value v1, Value v2) {
        if (v1.isUndef()) return v2;
        if (v2.isUndef()) return v1;
        if (v1.isNAC() || v2.isNAC()) return Value.getNAC();
        return v1.equals(v2) ? v1 : Value.getNAC();
    }

    @Override
    public boolean transferNode(Stmt stmt, CPFact in, CPFact out) {
        CPFact before = out.copy();
        out.clear();
        out.copyFrom(in);
        if (stmt instanceof DefinitionStmt<?, ?> definition
                && definition.getLValue() instanceof Var lhs) {
            if (canHoldInt(lhs)) {
                out.update(lhs, evaluate(definition.getRValue(), in));
            } else {
                out.remove(lhs);
            }
        }
        return !before.equals(out);
    }

    /**
     * @return true if the given variable can hold integer value, otherwise false.
     */
    public static boolean canHoldInt(Var var) {
        Type type = var.getType();
        if (type instanceof PrimitiveType) {
            switch ((PrimitiveType) type) {
                case BYTE:
                case SHORT:
                case INT:
                case CHAR:
                case BOOLEAN:
                    return true;
            }
        }
        return false;
    }

    /**
     * Evaluates the {@link Value} of given expression.
     *
     * @param exp the expression to be evaluated
     * @param in  IN fact of the statement
     * @return the resulting {@link Value}
     */
    public static Value evaluate(Exp exp, CPFact in) {
        if (exp instanceof IntLiteral literal) {
            return Value.makeConstant(literal.getValue());
        }
        if (exp instanceof Var var) {
            if (var.isTempConst() && var.getTempConstValue() instanceof IntLiteral literal) {
                return Value.makeConstant(literal.getValue());
            }
            return canHoldInt(var) ? in.get(var) : Value.getNAC();
        }
        if (!(exp instanceof BinaryExp binary)) {
            return Value.getNAC();
        }
        Var op1 = binary.getOperand1();
        Var op2 = binary.getOperand2();
        Value v1 = evaluate(op1, in);
        Value v2 = evaluate(op2, in);
        if (v1.isUndef() || v2.isUndef()) {
            return Value.getUndef();
        }
        if (v1.isNAC() || v2.isNAC()) {
            return Value.getNAC();
        }
        int a = v1.getConstant();
        int b = v2.getConstant();
        try {
            if (binary instanceof ArithmeticExp arithmetic) {
                return Value.makeConstant(switch ((ArithmeticExp.Op) arithmetic.getOperator()) {
                    case ADD -> a + b;
                    case SUB -> a - b;
                    case MUL -> a * b;
                    case DIV -> a / b;
                    case REM -> a % b;
                });
            }
            if (binary instanceof BitwiseExp bitwise) {
                return Value.makeConstant(switch ((BitwiseExp.Op) bitwise.getOperator()) {
                    case OR -> a | b;
                    case AND -> a & b;
                    case XOR -> a ^ b;
                });
            }
            if (binary instanceof ShiftExp shift) {
                return Value.makeConstant(switch ((ShiftExp.Op) shift.getOperator()) {
                    case SHL -> a << b;
                    case SHR -> a >> b;
                    case USHR -> a >>> b;
                });
            }
            if (binary instanceof ConditionExp condition) {
                boolean result = switch ((ConditionExp.Op) condition.getOperator()) {
                    case EQ -> a == b;
                    case NE -> a != b;
                    case LT -> a < b;
                    case GT -> a > b;
                    case LE -> a <= b;
                    case GE -> a >= b;
                };
                return Value.makeConstant(result ? 1 : 0);
            }
        } catch (ArithmeticException e) {
            return Value.getNAC();
        }
        return Value.getNAC();
    }
}
