"""Compare production lg interfaces with the verified Algorithm W model.

Random terms use non-expansive let right-hand sides. The pure model
generalizes applications, whereas the production language has effects.
"""
import random
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LG = ROOT / "_build/default/bin/lg.exe"
MODEL = ROOT / "examples/unify/lean/UnifyGen.lean"
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc2"


def render(term, lean=False):
    tag, *args = term
    if lean:
        parts = [render(x, True) if isinstance(x, tuple) else str(x) for x in args]
        return f"(Expr.e{tag} {' '.join(parts)})"
    return {"int": "{}", "var": "x{}", "lam": "(fn [x{}] {})",
            "app": "({} {})", "let": "(let [x{} {}] {})"}[tag].format(
        *(render(x) if isinstance(x, tuple) else x for x in args))


def corpus():
    rng = random.Random(1977)
    x, y, n = ("var", 1), ("var", 2), ("int", 7)
    identity = ("lam", 1, x)
    cases = [
        n, x, identity, ("lam", 1, ("lam", 2, x)),
        ("lam", 1, ("lam", 1, x)), ("app", n, n),
        ("lam", 1, ("app", x, x)), ("app", identity, identity),
        ("lam", 1, ("lam", 2, ("app", y, x))),
        ("lam", 1, ("app", x, ("app", x, n))),
        ("let", 1, identity, ("app", x, x)),
        ("let", 1, identity, ("let", 2, ("app", x, n), ("app", x, identity))),
        ("let", 1, identity, ("let", 2, ("app", x, n), x)),
        ("lam", 1, ("let", 2, x, ("let", 3, ("app", y, n), ("app", y, identity)))),
        ("lam", 1, ("let", 2, ("lam", 3, x),
                    ("let", 4, ("app", y, n), ("app", y, identity)))),
    ]

    def generate(depth, env, value=False):
        if depth == 0:
            return ("var", rng.choice(env)) if env and rng.randrange(3) else n
        binder = rng.randrange(1, 5)
        kind = rng.choice(["lam", "atom"] if value else ["lam", "app", "let", "atom"])
        if kind == "lam":
            return kind, binder, generate(depth - 1, env + [binder])
        if kind == "app":
            return kind, generate(depth - 1, env), generate(depth - 1, env)
        if kind == "let":
            return kind, binder, generate(depth - 1, env, True), generate(depth - 1, env + [binder])
        return generate(0, env)

    return list(dict.fromkeys(cases + [generate(5, []) for _ in range(200)]))


# Use the generated model itself, including its substitution and occurs check.
RUNNER = r"""
namespace Unify
partial def pretty : Tyx → String
  | .tint => "int"
  | .tvar id => "'a" ++ toString id
  | .tfun [a] b => "(fn [" ++ pretty a ++ "] " ++ pretty b ++ ")"
  | _ => "unexpected model type"

def fuel : Nat → Fuel
  | 0 => .fz
  | n+1 => .fs (fuel n)

def result (ex : Expr) : String :=
  match w_infer .enil ex .snil 0 (fuel 500) with
  | none => "reject"
  | some (.mk_wresult t s _) => pretty (resolve t s)
"""


def model(work, cases):
    path = work / "Compare.lean"
    commands = [f'#eval IO.println ("RESULT " ++ result {render(t, True)})' for t in cases]
    path.write_text(MODEL.read_text() + RUNNER + "\n".join(commands) + "\nend Unify\n")
    output = subprocess.check_output(["elan", "run", TOOLCHAIN, "lean", str(path)], text=True)
    results = re.findall(r"^RESULT (.+)$", output, re.M)
    if len(results) != len(cases):
        raise RuntimeError(f"expected {len(cases)} results, got {len(results)}")
    return results


def infer(work, index, term):
    path = work / f"case{index}.lg"
    path.write_text(f"(def result {render(term)})\n")
    proc = subprocess.run([LG, "lgi", path], text=True, capture_output=True)
    if proc.returncode:
        if not re.search(r"error\[E10[012]\]", proc.stderr):
            raise RuntimeError(proc.stderr)
        return "reject"
    interface = path.with_suffix(".lgi").read_text()
    return re.search(r"^\(def result (.+)\)$", interface, re.M)[1].split(" :escapes ")[0]


def normalize(ty):
    ids = {}
    return re.sub(r"'a\d+", lambda m: f"t{ids.setdefault(m[0], len(ids))}", ty)


def main():
    cases = corpus()
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        expected = model(work, cases)
        for index, term in enumerate(cases):
            actual = infer(work, index, term)
            if normalize(actual) != normalize(expected[index]):
                failures += 1
                print(render(term), "model", expected[index], "compiler", actual)
    print(f"HM differential: {len(cases)} terms, {expected.count('reject')} rejected, {failures} mismatches")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
