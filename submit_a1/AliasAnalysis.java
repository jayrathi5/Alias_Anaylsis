package submit_a1;

import dont_submit.AliasQuery;
import soot.Body;
import soot.BodyTransformer;
import soot.Local;
import soot.SootField;
import soot.Unit;
import soot.Value;
import soot.jimple.AssignStmt;
import soot.jimple.InstanceFieldRef;
import soot.jimple.InvokeExpr;
import soot.jimple.NewExpr;
import soot.jimple.Stmt;
import soot.jimple.VirtualInvokeExpr;
import soot.toolkits.graph.BriefBlockGraph;
import soot.toolkits.graph.Block;
import java.util.*;

public class AliasAnalysis extends BodyTransformer {
    private static final int OG = -1;
    private static class State {
        HashMap<String, ArrayList<Integer>> hmap;
        HashMap<String, HashMap<String, ArrayList<Integer>>> sigma;
        public State() {
            hmap = new HashMap<>();
            sigma = new HashMap<>();
        }
        public State(State s) {
            hmap = new HashMap<>();
            for (String key : s.hmap.keySet())
                hmap.put(key, new ArrayList<>(s.hmap.get(key)));
            sigma = new HashMap<>();
            for (String var : s.sigma.keySet()) {
                HashMap<String, ArrayList<Integer>> inner = new HashMap<>();
                for (String field : s.sigma.get(var).keySet())
                    inner.put(field, new ArrayList<>(s.sigma.get(var).get(field)));
                sigma.put(var, inner);
            }
        }

        public boolean union(State other) {
            boolean changed = false;
            for (String key : other.hmap.keySet()) {
                ArrayList<Integer> listOther = other.hmap.get(key);
                if (!this.hmap.containsKey(key)) {
                    this.hmap.put(key, new ArrayList<>(listOther));
                    changed = true;
                } else {
                    ArrayList<Integer> listThis = this.hmap.get(key);
                    int oldSize = listThis.size();
                    for (Integer x : listOther) {
                        if (!listThis.contains(x))
                            listThis.add(x);
                    }
                    if (listThis.size() != oldSize)
                        changed = true;
                }
            }
            for (String var : other.sigma.keySet()) {
                HashMap<String, ArrayList<Integer>> innerOther = other.sigma.get(var);
                if (!this.sigma.containsKey(var)) {
                    this.sigma.put(var, new HashMap<>(innerOther));
                    changed = true;
                } else {
                    HashMap<String, ArrayList<Integer>> innerThis = this.sigma.get(var);
                    for (String field : innerOther.keySet()) {
                        ArrayList<Integer> listOther = innerOther.get(field);
                        if (!innerThis.containsKey(field)) {
                            innerThis.put(field, new ArrayList<>(listOther));
                            changed = true;
                        } else {
                            ArrayList<Integer> listThis = innerThis.get(field);
                            int oldSize = listThis.size();
                            for (Integer x : listOther) {
                                if (!listThis.contains(x))
                                    listThis.add(x);
                            }
                            if (listThis.size() != oldSize)
                                changed = true;
                        }
                    }
                }
            }
            return changed;
        }
        
        @Override
        public boolean equals(Object o) {
            if (!(o instanceof State))
                return false;
            State other = (State) o;
            return this.hmap.equals(other.hmap) && this.sigma.equals(other.sigma);
        }
        
        @Override
        public String toString() {
            return "hmap: " + hmap + "\nsigma: " + sigma;
        }
    }
    
   
    private int counter = 0;
    
   
    private void initializeField(State state, String var) {
        HashMap<String, ArrayList<Integer>> inner = state.sigma.getOrDefault(var, new HashMap<>());
        if (inner.isEmpty()) {
            ArrayList<Integer> def = new ArrayList<>();
            def.add(OG);
            inner.put("x", def);
        } else {
            for (String field : inner.keySet()) {
                ArrayList<Integer> def = new ArrayList<>();
                def.add(OG);
                inner.put(field, def);
            }
        }
        state.sigma.put(var, inner);
    }
    

    private ArrayList<Integer> defaultAlias(ArrayList<Integer> alias) {
        if (alias == null || alias.isEmpty()) {
            return new ArrayList<>(Arrays.asList(OG));
        } else if (alias.contains(OG)) {
            return new ArrayList<>(Arrays.asList(OG));
        }
        return new ArrayList<>(alias);
    }
    
   
    private State transfer(State in, Block block) {
        State out = new State(in); 
        for (Unit u : block) {
            Stmt s = (Stmt) u;
            if (s instanceof AssignStmt) {
                AssignStmt assign = (AssignStmt) s;
                Value lhs = assign.getLeftOp();
                Value rhs = assign.getRightOp();
                
              
                if (lhs.getType() instanceof soot.RefType || lhs.getType() instanceof soot.ArrayType) {
                    String lhsStr = lhs.toString();
                    
                    out.hmap.remove(lhsStr);
                    
                  
                    if (rhs.toString().equals("this")) {
                        out.hmap.put(lhsStr, new ArrayList<>(Arrays.asList(OG)));
                    }
                   
                    else if (rhs instanceof NewExpr) {

                        if (lhsStr.contains("this.<"))
                            out.hmap.put(lhsStr, new ArrayList<>(Arrays.asList(OG)));
                        else {
                            out.hmap.put(lhsStr, new ArrayList<>(Arrays.asList(counter)));
                            counter++;
                        }
                    }
                    
                    else if (rhs.getType() instanceof soot.RefType || rhs.getType() instanceof soot.ArrayType) {
                        String rhsStr = rhs.toString();
                        ArrayList<Integer> alias = out.hmap.get(rhsStr);
                        out.hmap.put(lhsStr, defaultAlias(alias));
                    }
                    else if (rhs instanceof InstanceFieldRef) {
                        InstanceFieldRef fieldRef = (InstanceFieldRef) rhs;
                        Value base = fieldRef.getBase();
                        SootField field = fieldRef.getField();
                        String baseStr = (base instanceof Local) ? ((Local) base).getName() : base.toString();
                        ArrayList<Integer> alias = null;
                        if (out.sigma.containsKey(baseStr))
                            alias = out.sigma.get(baseStr).get(field.getName());
                        out.hmap.put(lhsStr, defaultAlias(alias));
                    }
                    
                    else if (rhs instanceof VirtualInvokeExpr) {
                    
                        if (rhs.toString().contains("this")) {
                            out.hmap.put(lhsStr, new ArrayList<>(Arrays.asList(OG)));
                        } else {
                            out.hmap.put(lhsStr, new ArrayList<>());
                        }
                        VirtualInvokeExpr invokeExpr = (VirtualInvokeExpr) rhs;
                        Value base = invokeExpr.getBase();
                        initializeField(out, base.toString());
                        for (Value arg : invokeExpr.getArgs()) {
                            if (arg.getType() instanceof soot.RefType || arg.getType() instanceof soot.ArrayType)
                                initializeField(out, arg.toString());
                        }
                    }
                }
                else if (lhs instanceof InstanceFieldRef) {
                    InstanceFieldRef fieldRef = (InstanceFieldRef) lhs;
                    Value base = fieldRef.getBase();
                    SootField field = fieldRef.getField();
                    String baseStr = (base instanceof Local) ? ((Local) base).getName() : base.toString();
               
                    if (rhs.getType() instanceof soot.RefType || rhs.getType() instanceof soot.ArrayType) {
                        ArrayList<Integer> alias = out.hmap.get(rhs.toString());
                        out.sigma.computeIfAbsent(baseStr, k -> new HashMap<>());
                        out.sigma.get(baseStr).put(field.getName(), defaultAlias(alias));
                    }
                    else if (rhs instanceof InstanceFieldRef) {
                        InstanceFieldRef rhsFieldRef = (InstanceFieldRef) rhs;
                        Value rhsBase = rhsFieldRef.getBase();
                        SootField rhsField = rhsFieldRef.getField();
                        String rhsBaseStr = (rhsBase instanceof Local) ? ((Local) rhsBase).getName() : rhsBase.toString();
                        ArrayList<Integer> alias = null;
                        if (out.sigma.containsKey(rhsBaseStr))
                            alias = out.sigma.get(rhsBaseStr).get(rhsField.getName());
                        out.sigma.computeIfAbsent(baseStr, k -> new HashMap<>());
                        out.sigma.get(baseStr).put(field.getName(), defaultAlias(alias));
                    }
                    else if (rhs instanceof VirtualInvokeExpr) {
                        out.sigma.computeIfAbsent(baseStr, k -> new HashMap<>());
                       
                        out.sigma.get(baseStr).put(field.getName(), new ArrayList<>(Arrays.asList(OG)));
                        VirtualInvokeExpr invokeExpr = (VirtualInvokeExpr) rhs;
                        Value baseObj = invokeExpr.getBase();
                        initializeField(out, baseObj.toString());
                        for (Value arg : invokeExpr.getArgs()) {
                            if (arg.getType() instanceof soot.RefType || arg.getType() instanceof soot.ArrayType)
                                initializeField(out, arg.toString());
                        }
                    }
                }
            }
            else if (s.containsInvokeExpr()) {
                InvokeExpr invokeExpr = s.getInvokeExpr();
                if (invokeExpr instanceof VirtualInvokeExpr) {
                    VirtualInvokeExpr virtualInvoke = (VirtualInvokeExpr) invokeExpr;
                    Value base = virtualInvoke.getBase();
                    if (!base.toString().equals("this"))
                        initializeField(out, base.toString());
                    for (Value arg : virtualInvoke.getArgs()) {
                        if (arg.getType() instanceof soot.RefType || arg.getType() instanceof soot.ArrayType)
                            initializeField(out, arg.toString());
                    }
                }
            }
        }
        return out;
    }
    
    @Override
    protected void internalTransform(Body body, String phaseName, Map<String, String> options) {
        BriefBlockGraph blockGraph = new BriefBlockGraph(body);

        Map<Block, State> inState = new HashMap<>();
        Map<Block, State> outState = new HashMap<>();
        for (Block b : blockGraph.getBlocks()) {
            inState.put(b, new State());
            outState.put(b, new State());
        }
        
        
        List<Local> params = body.getParameterLocals();
        for (Block head : blockGraph.getHeads()) {
            State state = inState.get(head);
            for (Local param : params) {
                String paramName = param.getName();
                state.hmap.put(paramName, new ArrayList<>(Arrays.asList(OG)));
                HashMap<String, ArrayList<Integer>> inner = new HashMap<>();
                inner.put("x", new ArrayList<>(Arrays.asList(OG)));
                state.sigma.put(paramName, inner);
            }
        }
        
        Set<Block> worklist = new LinkedHashSet<>(blockGraph.getBlocks());  // Ordered Set
        Map<Block, State> previousState = new HashMap<>();  // Store last known state
        Set<Block> stableBlocks = new HashSet<>(); // Track stabilized blocks (fixpoint reached)
        int count=10000;
        int j=0;
        while (!worklist.isEmpty()&&j<count) {
        	j++;
            
            Iterator<Block> iterator = worklist.iterator();
            Block b = iterator.next();
            iterator.remove(); 
       
            State newIn = new State();
            for (Block p : blockGraph.getPredsOf(b)) {
                newIn.union(outState.getOrDefault(p, new State()));
            }

            if (!newIn.equals(inState.getOrDefault(b, new State()))) {
                inState.put(b, newIn);
            }

           
            State newOut = transfer(inState.get(b), b);

     
            if (!newOut.equals(outState.getOrDefault(b, new State()))) {
                outState.put(b, newOut);
                previousState.put(b, newOut);  
               
                for (Block succ : blockGraph.getSuccsOf(b)) {
                    if (!stableBlocks.contains(succ)) {  
                        worklist.add(succ);
                    }
                }
            } else {
                stableBlocks.add(b);  
            }
        }



        
        
        State global = new State();
        for (Block b : blockGraph.getBlocks()) {
            for (Unit u : b) {
                if (u.toString().startsWith("return")) {
                    global.union(outState.get(b));
                    break;
                }
            }
        }
        
        if (global.hmap.isEmpty() && global.sigma.isEmpty()) {
            for (Block tail : blockGraph.getTails()) {
                global.union(outState.get(tail));
            }
        }
        
       
        for (Local l : body.getLocals()) {
            String localName = l.getName();
            if (!global.hmap.containsKey(localName) || global.hmap.get(localName).isEmpty()) {
                global.hmap.put(localName, new ArrayList<>(Arrays.asList(OG)));
            }
            
            if (!global.sigma.containsKey(localName) || global.sigma.get(localName).isEmpty()) {
                HashMap<String, ArrayList<Integer>> inner = new HashMap<>();
                inner.put("x", new ArrayList<>(Arrays.asList(OG)));
                global.sigma.put(localName, inner);
            }
        }
        
        System.out.println("---------- Final Analysis Results ----------");
        System.out.println(global);
        System.out.println("--------------------------------------------");
        
    
        String currentClass = body.getMethod().getDeclaringClass().getName();
        String currentMethod = body.getMethod().getName();
        if (A1.queryList != null) {
            for (int i = 0; i < A1.queryList.size(); i++) {
                AliasQuery q = A1.queryList.get(i);
                if (q.getClassName().equals(currentClass) && q.getMethodName().equals(currentMethod)) {
                       
                    ArrayList<Integer> set1 = global.hmap.get(q.getLeftVar());
                    ArrayList<Integer> set2 = global.hmap.get(q.getRightVar());
                    if (set1 == null) {
                        set1 = new ArrayList<>(Arrays.asList(OG));
                    }
                    if (set2 == null) {
                        set2 = new ArrayList<>(Arrays.asList(OG));
                    }
                    boolean alias = false;
                    if (set1.contains(OG) || set2.contains(OG)) {
                        alias = true;
                    } else {
                        for (Integer a : set1) {
                            if (set2.contains(a)) {
                                alias = true;
                                break;
                            }
                        }
                    }
                    A1.answers[i] = alias ? "yes" : "no";
                }
            }
        }
    }
}
