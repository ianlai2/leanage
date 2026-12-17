#!/usr/bin/env python3
"""Mutation test on throwaway copies: plant known bugs in the encoder (enc) or
the scanner (scn) and check that the repo's own checks catch each one.
Needs Lean for enc. Usage: python mutation_test.py enc|scn [--min-caught N]
Exits 1 if the unchanged copy fails, or if fewer than N bugs are caught."""
import os, shutil, subprocess, sys, tempfile
REPO=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..")).replace(os.sep,"/"); PV="core/proof-verifier/"; SC="instances/content-validity/format-arbitrage-scanner/"
P=PV+"proof_verifier.py"; S=SC+"scanner.py"
ENC=[("baseline",P,"",""),
("lean % -> /",P,'ast.Mod:"%"}','ast.Mod:"/"}'),
("lean iff -> and",P,'{node(n.args[0])} ↔ {node','{node(n.args[0])} ∧ {node'),
("lean ** -> *",P,'ast.Pow:"^"','ast.Pow:"*"'),
("lean == -> <=",P,'ast.Eq:"=",ast.NotEq','ast.Eq:"≤",ast.NotEq'),
("lean unary minus dropped",P,'f"(-{node(n.operand)})" if','f"({node(n.operand)})" if'),
("lean Int typed as Real",P,'"Int": "ℤ"','"Int": "ℝ"'),
("z3 implies swapped",P,'z3.Implies(self._truth(self._node(n.args[0])), self._truth(self._node(n.args[1])))','z3.Implies(self._truth(self._node(n.args[1])), self._truth(self._node(n.args[0])))'),
("z3 iff -> implies",P,'return self._truth(self._node(n.args[0])) == self','return z3.Implies(self._truth(self._node(n.args[0])), self._truth(self._node(n.args[1]))) if 1 else self' ),
("z3 <= -> <",P,'ast.LtE: operator.le','ast.LtE: operator.lt'),
("z3 pow off by one",P,'for _ in range(exp):','for _ in range(exp+1):'),
("allow Int/Real mix",P,"if l.is_int() != r.is_int():","if False:"),
("allow Int division",P,"if any(isinstance(v, z3.ArithRef) and v.is_int() for v in (l, r)):","if False:"),
("allow any %",P,"if isinstance(n.op, ast.Mod) and not (","if False and not ("),
("z3 literal via float",P,"z3.RealVal(str(Fraction(n.kind)))","z3.RealVal(str(Fraction(repr(float(n.kind)))))"),
("lean literal via float",P,"return n.kind or str(n.value)","return str(n.value)"),
("exponent limit gone",P,"if exp is None or exp > MAX_EXPONENT:","if exp is None:"),
("lean not -> id",P,'else f"(¬{node(n.operand)})"','else f"({node(n.operand)})"'),
("z3 and -> or",P,"z3.And(*vals) if","z3.Or(*vals) if"),
("lean chain drops last",P,'return parts[0] if len(parts) == 1 else','return parts[0] if parts else'),
("lean drops first premise",P,'for prem in claim.get("premises", []))\n        goal','for prem in claim.get("premises", [])[1:])\n        goal'),
]
SCN=[("baseline",S,"",""),
("weights sum 1.3",S,'PAYOUT_WEIGHTS = {"rpm": .40','PAYOUT_WEIGHTS = {"rpm": .70'),
("RPM falls with CPM",S,'f = lambda cpm, mult, g, seas=1.0: cpm *','f = lambda cpm, mult, g, seas=1.0: 100/cpm *'),
("success_prob up to 5.25",S,'round(0.25 + 0.05 *','round(0.25 + 0.5 *'),
("expected = gross*10",S,'round(gross * p_success)','round(gross * 10)'),
("platform payout weight .9",S,'score = (0.50 * payout + 0.20 * ev','score = (0.90 * payout + 0.20 * ev'),
("outlier lowers score",S,"score_x = 5 + demand_z * 1.5 + math.log10(med_out + 1)","score_x = 5 + demand_z * 1.5 - math.log10(med_out + 1)"),
("fb seeded above yt",S,'("facebook_long", 7.5','("facebook_long", 10'),
]
def run(repo,code,*a):
    return subprocess.run([sys.executable,*(["-c",code] if code else []),*a],cwd=repo+"/"+PV,capture_output=True,text=True,encoding="utf-8",env=dict(os.environ,PYTHONUTF8="1")) 
def copy(path,a,b):
    d=tempfile.mkdtemp(); r=d+"/r"; shutil.copytree(REPO,r,ignore=shutil.ignore_patterns(".git",".lake","__pycache__"))
    v=r+"/"+PV+"verify_loop.py"; t=open(v,encoding="utf-8").read()
    t=t.replace('PROJ = os.path.join(HERE, "lean-project")',f'PROJ = "{REPO}/{PV}lean-project"'); open(v,"w",encoding="utf-8").write(t)
    if a:
        t=open(r+"/"+path,encoding="utf-8").read(); assert t.count(a)==1,(a,t.count(a)); open(r+"/"+path,"w",encoding="utf-8").write(t.replace(a,b))
    return d,r
which=sys.argv[1]
need=int(sys.argv[sys.argv.index("--min-caught")+1]) if "--min-caught" in sys.argv else 0
seen={}
for name,path,a,b in (ENC if which=="enc" else SCN):
    d,r=copy(path,a,b); caught=[]
    # regenerate Lean files, as an author changing the code would
    g=run(r,"import verify_loop as L,os\nfrom proof_verifier import encode_lean\nfor p in L.GENERATED: open(os.path.join(L.REPO,p),'w',encoding='utf-8',newline='\\n').write(encode_lean(L.generated_claims(p)))")
    if g.returncode: caught.append("regen:"+g.stderr.strip().splitlines()[-1][:80])
    if which=="enc":
        for t in ("test_encoder_conformance.py","test_workflow.py","test_false_passes.py","test_anti_theater.py"):
            if run(r,None,t).returncode: caught.append(t); break
        s=run(r,"import verify_loop as L\nb=L.stage_prove()[0] if not %r else [1]\nprint(len(b),b[:1])" % caught)
        if not caught and not s.stdout.startswith("0 "): caught.append("prove:"+(s.stdout or s.stderr).strip()[-120:])
    else:
        s=run(r,"import verify_loop as L\nL.lean_audit=lambda p:(True,'')\nb=L.stage_prove()[0]\nprint(len(b),b[:1])")
        if not s.stdout.startswith("0 "): caught.append("prove:"+(s.stdout or s.stderr).strip()[-120:])
    print(f"{'MISSED' if not caught else 'caught'}  {name}  {caught}",flush=True); shutil.rmtree(d,ignore_errors=True)
    seen[name]=bool(caught)
planted=[n for n in seen if n!="baseline"]; got=sum(seen[n] for n in planted)
print(f"{got}/{len(planted)} planted bugs caught; baseline {'FAILED' if seen.get('baseline') else 'clean'}")
sys.exit(1 if seen.get("baseline") or got<need else 0)
