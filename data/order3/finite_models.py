"""Checks finite_models.json: the smallest collection of finite magmas that settles, together with the implications
known to hold, every implication between the 149 laws of order at most 3 (laws.txt) in finite magmas.

1. Laws. Each magma satisfies exactly the laws listed for it. Tables are checked by brute force. Eight magmas are
   constructions: five from large_magmas.py, checked there, and three x*y = y + F(x - y) on F_5^5 and F_5^10.
2. Completeness. A set of laws is closed if it contains every law that follows from it by implications.json and the
   finite-only implications of finite_models.json, with their duals. Every closed set is an intersection of sets of
   laws satisfied by the magmas and their opposites. So an implication that does not follow fails in one of them.
3. Minimality. Without any one of the magmas, 2 fails; so no such collection has fewer, counting a magma and its
   opposite as one.

usage: python3 finite_models.py [--skip-large]    (skips the brute force on the five magmas of large_magmas.py)
"""
import json
import random
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import large_magmas  # noqa: E402

LAWS = {int(n): law for n, law in (line.split(": ") for line in (HERE / "laws.txt").read_text(encoding="utf-8").splitlines())}
COMPILED = {n: large_magmas.compiled(law) for n, law in LAWS.items()}
DATA = json.loads((HERE / "finite_models.json").read_text(encoding="utf-8"))


# --- 1. Laws ---
def satisfied(table):
    """The laws a table satisfies, by brute force."""
    result = []
    for n, (variables, _, body) in COMPILED.items():
        loops = " ".join(f"for {v} in R" for v in variables)
        if eval(f"lambda T, R: all({body} {loops})")(table, range(len(table))):
            result.append(n)
    return result


class Shifted:
    """x*y = y + F(x - y) on vectors over F_5, where F permutes the moved differences and fixes the others."""

    def __init__(self, *factors):
        maps = []
        for cycles in factors:
            f = {}
            for cycle in cycles:
                for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                    f[self.digits(a)] = self.digits(b)
            maps.append(f)
        self.moved = maps[0]
        for f in maps[1:]:     # a pair is moved if both of its parts are
            self.moved = {a + b: x + y for a, x in self.moved.items() for b, y in f.items()}
        self.zero = (0,) * 5 * len(factors)

    @staticmethod
    def digits(number):
        return tuple(number // 5 ** k % 5 for k in range(5))

    def __getitem__(self, x):      # so that T[x][y] is x*y
        return _Row(self, x)

    def satisfied(self):
        """Exact for laws in at most two variables. Translations are automorphisms, so y = 0 is enough. If x is not a
        moved difference, neither is -x; then x*0 = x and 0*x = 0, and every term equals its first variable."""
        assert self.zero not in self.moved and all(tuple(-c % 5 for c in d) in self.moved for d in self.moved)
        rng, moved, result = random.Random(0), list(self.moved), []
        for n, (variables, holds, _) in COMPILED.items():
            if len(variables) <= 2:
                first = [next(c for c in side if c.isalpha()) for side in LAWS[n].split(" = ")]
                if first[0] == first[1] and all(holds(self, *(d, self.zero)[:len(variables)]) for d in moved):
                    result.append(n)
            else:
                assert any(not holds(self, self.zero, *(rng.choice(moved) for _ in variables[1:]))
                           for _ in range(100000)), f"E{n} is not decided"
        return result


class _Row:
    def __init__(self, magma, x):
        self.magma, self.x = magma, x

    def __getitem__(self, y):
        d = tuple([(a - b) % 5 for a, b in zip(self.x, y)])
        return tuple([(a + b) % 5 for a, b in zip(y, self.magma.moved.get(d, d))])


def check_laws(model):
    if "table" in model:
        table = model["table"]
        size = model["size"]
        assert len(table) == size and all(len(row) == size and all(0 <= v < size for v in row) for row in table)
        found = satisfied(table)
    elif "cycles" in model:
        factors = [DATA["cycles"][name] for name in model["cycles"]]
        assert model["size"] == 5 ** (5 * len(factors))
        found = Shifted(*factors).satisfied()
    else:
        found = large_magmas.SATISFIED[model["size"]]
        if "--skip-large" not in sys.argv:
            large_magmas.check(model["size"], LAWS)
    return model["name"], found == model["satisfies"]


# --- 2 and 3. Sets of laws as bit masks ---
IDS = sorted(LAWS)
BIT = {n: 1 << k for k, n in enumerate(IDS)}
FULL = (1 << len(IDS)) - 1


def mask(laws):
    return FULL if laws == "everything" else sum(BIT[n] for n in laws)


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def duals():
    """For each law, the position of the listed law that is its dual, up to the names of the variables and the sides."""
    def canonical(law, opposite):
        def text(term):
            tokens = [c for c in term if c.isalpha() or c in "()"]
            return "".join({"(": ")", ")": "("}.get(c, c) for c in reversed(tokens)) if opposite else "".join(tokens)
        forms = []
        for sides in (law.split(" = "), law.split(" = ")[::-1]):
            names, form = {}, "=".join(text(s) for s in sides)
            forms.append("".join(names.setdefault(c, chr(97 + len(names))) if c.isalpha() else c for c in form))
        return min(forms)
    position = {canonical(LAWS[n], False): k for k, n in enumerate(IDS)}
    return [position[canonical(LAWS[n], True)] for n in IDS]


DUAL = duals()


def opposite(m):
    return sum(1 << DUAL[k] for k in bits(m))


def check_collection():
    rows = {r for m in DATA["models"] for r in (mask(m["satisfies"]), opposite(mask(m["satisfies"])))}
    implications = json.loads((HERE / "implications.json").read_text(encoding="utf-8")) + DATA["finite_only"]
    pairs = {(mask(i["premise"]), mask(i["conclusion"])) for i in implications}
    pairs |= {(opposite(p), opposite(c)) for p, c in pairs}
    assert all(p & ~r or not c & ~r for p, c in pairs for r in rows), "a magma violates an implication"

    using = [[(p, c) for p, c in pairs if p >> k & 1] for k in range(len(IDS))]

    def follows(closed, law, target):
        """Whether the implications derive all of `target` from the set `closed` and one more law."""
        have, new = closed | 1 << law, [law]
        for p, c in pairs:
            if not p:
                new += bits(c & ~have)
                have |= c
        while new and target & ~have:
            for p, c in using[new.pop()]:
                if not p & ~have and c & ~have:
                    new += bits(c & ~have)
                    have |= c
        return not target & ~have

    theories = {FULL}
    for r in rows:
        theories |= {t & r for t in theories}
    ordered = sorted(rows, key=int.bit_count)
    smallest = min(theories, key=int.bit_count)
    assert all(not smallest & ~t for t in theories) and follows(0, 0, smallest)
    for t in theories:
        if t > opposite(t):
            continue           # its dual is checked
        above = [r for r in ordered if not t & ~r]
        for law in bits(FULL & ~t):
            target = FULL
            for r in above:
                if r >> law & 1:
                    target &= r
            assert follows(t, law, target), "an implication is neither derived nor refuted"
    for r in rows:
        above = FULL
        for q in rows:
            if q != r and not r & ~q:
                above &= q
        assert above != r, "a magma is not needed"
    assert len({min(r, opposite(r)) for r in rows}) == len(DATA["models"])
    return len(theories), len(rows)


if __name__ == "__main__":
    MODELS = sorted(DATA["models"], key=lambda m: ("construction" in m, m["size"]), reverse=True)
    with Pool() as pool:
        collection = pool.apply_async(check_collection)
        for NAME, OK in pool.imap_unordered(check_laws, MODELS):
            if not OK:
                sys.exit(f"{NAME}: the laws listed are not those it satisfies")
        print(f"{len(MODELS)} magmas satisfy exactly the laws listed for them")
        print("The {} sets of laws satisfied by finite magmas are the intersections of {} rows; every other implication "
              "follows, and no magma can be left out".format(*collection.get()))
