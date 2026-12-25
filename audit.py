"""Check the release files against the archived transcript, or rebuild with Lean."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,sys,tempfile

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def declarations(source):
    """Report the names and source lines in the project's top-level Sampling namespaces."""
    ns = ""
    out = {}
    for number,line in enumerate(source.splitlines(),1):
        if line.startswith("namespace Sampling"):
            ns=line.split()[1]
        m=re.match(r"^(?:theorem|lemma)\s+(\S+)",line)
        if m:
            name=ns+"."+m[1]
            if name in out: raise ValueError("Duplicate "+name)
            out[name]=number
    if len(out)!=len(re.findall(r"^#print axioms ",source,re.M)):
        raise ValueError("Source and report counts disagree")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|sorryAx)\b",source):
        raise ValueError("Unexpected keyword in source")
    return out

def reports(log):
    if re.search("sorryAx|: error|: warning:|failed",log):
        raise ValueError("Lean reported an error or warning")
    found={}
    for name,deps in re.findall(r"'(Sampling\.[^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",log):
        if name in found: raise ValueError("Duplicate result for "+name)
        axioms=sorted(a.strip() for a in deps.split(",") if a.strip())
        if set(axioms)-{"Classical.choice","propext","Quot.sound"}:
            raise ValueError("Unexpected dependency for "+name)
        found[name]=axioms
    return found

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded",action="store_true",help="Compare the included transcript and sources without invoking Lean")
    parser.add_argument("--local",action="store_true",help=argparse.SUPPRESS)
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    manifest=json.loads((root/"audit.json").read_text(encoding="utf8"))
    sources={}
    for file,sha in manifest["files"].items():
        p=root/file
        if digest(p)!=sha: raise ValueError("Source changed: "+file)
        for name,line in declarations(p.read_text(encoding="utf-8-sig")).items():
            if name in sources: raise ValueError("Duplicate: "+name)
            sources[name]=(file,line)
    statements=manifest["declarations"]
    if {x["name"]:(x["file"],x["line"]) for x in statements}!=sources or len(statements)!=len(sources):
        raise ValueError("Source locations changed")
    if args.recorded:
        logged=(root/"verification.txt").read_text(encoding="utf8")
        print("Comparing archived build records. Lean is not invoked in this mode.")
    elif args.local:
        with tempfile.TemporaryDirectory() as tmp:
            env=os.environ.copy()
            env["LEAN_PATH"]=tmp+os.pathsep+env.get("LEAN_PATH","")
            logged=""
            for file in manifest["files"]:
                print("Building",file,flush=True)
                out=Path(tmp)/(Path(file).stem+".olean")
                p=subprocess.run(["lean","-j","3","-o",str(out),file],cwd=root,env=env,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
                if p.returncode:
                    print(p.stdout)
                    sys.exit(p.returncode)
                logged+=p.stdout+"\n"
    else:
        sys.exit(subprocess.call(["lake","env",sys.executable,str(Path(__file__).resolve()),"--local"],cwd=root))
    if reports(logged)!={d["name"]:sorted(d["axioms"]) for d in statements}:
        raise ValueError("Lean reports disagree with audit.json")
    print("Matched",len(sources),"theorems and lemmas in",len(manifest["files"]),"source files.")
if __name__=="__main__":
    main()

