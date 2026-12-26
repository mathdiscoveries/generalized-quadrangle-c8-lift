"""Hermetic exact computation script for generalized-quadrangle-c8-lift."""

from collections import defaultdict
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

from ouropen_emit import Emitter


class GF:
    """Small finite field arithmetic wrapper supporting prime fields and extensions."""

    def __init__(self, q: int, elems: list, zero, one, add, sub, neg, mul, inv):
        self.q = q
        self.elems = elems
        self.zero = zero
        self.one = one
        self.add = add
        self.sub = sub
        self.neg = neg
        self.mul = mul
        self.inv = inv


def make_prime_field(p: int) -> GF:
    elems = list(range(p))
    return GF(
        q=p,
        elems=elems,
        zero=0,
        one=1,
        add=lambda a, b: (a + b) % p,
        sub=lambda a, b: (a - b) % p,
        neg=lambda a: (-a) % p,
        mul=lambda a, b: (a * b) % p,
        inv=lambda a: 0 if a == 0 else pow(a, -1, p),
    )


def make_f4() -> GF:
    """Explicit F_4 = F_2[t]/(t^2 + t + 1) encoded as pairs (c0, c1)."""
    elems = [(a, b) for b in range(2) for a in range(2)]

    def mul(x, y):
        a0, a1 = x
        b0, b1 = y
        return ((a0 * b0 - a1 * b1) % 2, (a0 * b1 + a1 * b0 - a1 * b1) % 2)

    def inv(x):
        if x == (0, 0):
            return x
        return mul(x, x)

    return GF(
        q=4,
        elems=elems,
        zero=(0, 0),
        one=(1, 0),
        add=lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2),
        sub=lambda x, y: ((x[0] - y[0]) % 2, (x[1] - y[1]) % 2),
        neg=lambda x: x,
        mul=mul,
        inv=inv,
    )


def make_f25() -> GF:
    """Explicit F_25 = F_5[t]/(t^2 + t + 1), matching Witnesses.lean F25."""
    elems = [(a, b) for b in range(5) for a in range(5)]

    def mul(x, y):
        c0 = (x[0] * y[0] - x[1] * y[1]) % 5
        c1 = (x[0] * y[1] + x[1] * y[0] - x[1] * y[1]) % 5
        return (c0, c1)

    def pow23(x):
        x2 = mul(x, x)
        x4 = mul(x2, x2)
        x8 = mul(x4, x4)
        x16 = mul(x8, x8)
        return mul(mul(mul(x, x2), x4), x16)

    return GF(
        q=25,
        elems=elems,
        zero=(0, 0),
        one=(1, 0),
        add=lambda x, y: ((x[0] + y[0]) % 5, (x[1] + y[1]) % 5),
        sub=lambda x, y: ((x[0] - y[0]) % 5, (x[1] - y[1]) % 5),
        neg=lambda x: ((-x[0]) % 5, (-x[1]) % 5),
        mul=mul,
        inv=pow23,
    )


def make_f27() -> GF:
    """Explicit F_27 = F_3[t]/(t^3 + 2t^2 + 1), matching Witnesses.lean F27."""
    elems = [(a, b, c) for c in range(3) for b in range(3) for a in range(3)]

    def mul(x, y):
        c0 = (x[0] * y[0] - (x[1] * y[2] + x[2] * y[1]) - x[2] * y[2]) % 3
        c1 = (x[0] * y[1] + x[1] * y[0] - x[2] * y[2]) % 3
        c2 = (
            x[0] * y[2]
            + x[1] * y[1]
            + x[2] * y[0]
            + (x[1] * y[2] + x[2] * y[1])
            + x[2] * y[2]
        ) % 3
        return (c0, c1, c2)

    def pow25(x):
        x2 = mul(x, x)
        x4 = mul(x2, x2)
        x8 = mul(x4, x4)
        x16 = mul(x8, x8)
        return mul(mul(x, x8), x16)

    return GF(
        q=27,
        elems=elems,
        zero=(0, 0, 0),
        one=(1, 0, 0),
        add=lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2]) % 3),
        sub=lambda x, y: ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3, (x[2] - y[2]) % 3),
        neg=lambda x: ((-x[0]) % 3, (-x[1]) % 3, (-x[2]) % 3),
        mul=mul,
        inv=pow25,
    )


def is_planar_prime(vals: tuple[int, ...], p: int) -> bool:
    for s in range(1, p):
        seen = set()
        for x in range(p):
            d = (vals[(x + s) % p] - vals[x]) % p
            if d in seen:
                return False
            seen.add(d)
    return True


def count_c8_bg3_generic(F: GF) -> int:
    """Exact 8-cycle count in BGamma_3(F; p1*l1, p1*l1^2) via translation orbits."""
    elems = F.elems
    idx = {x: i for i, x in enumerate(elems)}
    sub, mul, zero = F.sub, F.mul, F.zero
    z = idx[zero]
    q = F.q
    sq = [mul(b, b) for b in elems]
    t2 = [[idx[mul(a, b)] for b in elems] for a in elems]
    t3 = [[idx[mul(a, sq[j])] for j in range(q)] for a in elems]
    sub_tbl = [[idx[sub(x, y)] for y in elems] for x in elems]
    directed = 0
    for a0 in range(q):
        buckets = defaultdict(list)
        for b0 in range(q):
            l0_2, l0_3 = t2[a0][b0], t3[a0][b0]
            for a1 in range(q):
                if a1 == a0:
                    continue
                x1_2 = sub_tbl[t2[a1][b0]][l0_2]
                x1_3 = sub_tbl[t3[a1][b0]][l0_3]
                x1 = (a1, x1_2, x1_3)
                for b1 in range(q):
                    if b1 == b0:
                        continue
                    l1_2 = sub_tbl[t2[a1][b1]][x1_2]
                    l1_3 = sub_tbl[t3[a1][b1]][x1_3]
                    L0 = (b0, l0_2, l0_3)
                    L1 = (b1, l1_2, l1_3)
                    for a2 in range(q):
                        if a2 == a1:
                            continue
                        x2_2 = sub_tbl[t2[a2][b1]][l1_2]
                        x2_3 = sub_tbl[t3[a2][b1]][l1_3]
                        if a2 == a0 and x2_2 == z and x2_3 == z:
                            continue
                        buckets[(a2, x2_2, x2_3)].append((L0, x1, L1))
        for paths in buckets.values():
            n = len(paths)
            if n < 2:
                continue
            for i in range(n):
                L0, x1, L1 = paths[i]
                for j in range(n):
                    if i == j:
                        continue
                    L3, x3, L2 = paths[j]
                    if L0 != L3 and L0 != L2 and L1 != L3 and L1 != L2 and x1 != x3:
                        directed += 1
    return directed * (q ** 2) // 8


def count_c8_bg4_prime(q: int, f2, f3, f4) -> int:
    """Exact 8-cycle count in BGamma_4(F_q; f2, f3, f4) for prime q via orbit reduction."""
    elems = range(q)
    t2 = [[f2(a, b) % q for b in elems] for a in elems]
    t3 = [[f3(a, b) % q for b in elems] for a in elems]
    t4 = [[f4(a, b) % q for b in elems] for a in elems]
    directed = 0
    for a0 in elems:
        buckets = defaultdict(list)
        r2_0, r3_0, r4_0 = t2[a0], t3[a0], t4[a0]
        for b0 in elems:
            l0_2, l0_3, l0_4 = r2_0[b0], r3_0[b0], r4_0[b0]
            L0 = (b0, l0_2, l0_3, l0_4)
            for a1 in elems:
                if a1 == a0:
                    continue
                x1_2 = (t2[a1][b0] - l0_2) % q
                x1_3 = (t3[a1][b0] - l0_3) % q
                x1_4 = (t4[a1][b0] - l0_4) % q
                x1 = (a1, x1_2, x1_3, x1_4)
                r2_1, r3_1, r4_1 = t2[a1], t3[a1], t4[a1]
                for b1 in elems:
                    l1_2 = (r2_1[b1] - x1_2) % q
                    l1_3 = (r3_1[b1] - x1_3) % q
                    l1_4 = (r4_1[b1] - x1_4) % q
                    if b1 == b0 and l1_2 == l0_2 and l1_3 == l0_3 and l1_4 == l0_4:
                        continue
                    L1 = (b1, l1_2, l1_3, l1_4)
                    for a2 in elems:
                        x2_2 = (t2[a2][b1] - l1_2) % q
                        x2_3 = (t3[a2][b1] - l1_3) % q
                        x2_4 = (t4[a2][b1] - l1_4) % q
                        if a2 == a1 and x2_2 == x1_2 and x2_3 == x1_3 and x2_4 == x1_4:
                            continue
                        if a2 == a0 and x2_2 == 0 and x2_3 == 0 and x2_4 == 0:
                            continue
                        buckets[(a2, x2_2, x2_3, x2_4)].append((L0, x1, L1))
        for paths in buckets.values():
            n = len(paths)
            if n < 2:
                continue
            for i in range(n):
                L0, x1, L1 = paths[i]
                for j in range(n):
                    if i == j:
                        continue
                    L3, x3, L2 = paths[j]
                    if L0 != L3 and L0 != L2 and L1 != L3 and L1 != L2 and x1 != x3:
                        directed += 1
    return directed * (q ** 3) // 8


def det3(F: GF, u: list, v: list, i: int, j: int, k: int):
    return F.sub(
        F.mul(F.sub(u[j], u[i]), F.sub(v[k], v[i])),
        F.mul(F.sub(u[k], u[i]), F.sub(v[j], v[i])),
    )


def q4form(F: GF, u: list, v: list, i0: int, i1: int, i2: int, i3: int):
    w0 = det3(F, u, v, i1, i2, i3)
    w1 = F.neg(det3(F, u, v, i0, i2, i3))
    w3 = F.neg(det3(F, u, v, i0, i1, i2))
    t0 = F.mul(F.mul(w0, w0), F.sub(u[i0], u[i1]))
    w01 = F.add(w0, w1)
    t1 = F.mul(F.mul(w01, w01), F.sub(u[i1], u[i2]))
    t2 = F.mul(F.mul(w3, w3), F.sub(u[i2], u[i3]))
    return F.add(F.add(t0, t1), t2)


def verify_cyclotomic_recurrence(p: int) -> bool:
    """Exact verification in Z[X]/(Phi_p(X)) of (zeta^y - 1) B_{k+1}(y) + zeta^y B_k(y) = C(p, k+1)."""
    def red(poly: list[int]) -> list[int]:
        res = [0] * (p - 1)
        for deg, c in enumerate(poly):
            if c == 0:
                continue
            r = deg % p
            if r < p - 1:
                res[r] += c
            else:
                for i in range(p - 1):
                    res[i] -= c
        return res

    def mul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (2 * p - 2)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj != 0:
                    out[i + j] += ai * bj
        return red(out)

    def add(a: list[int], b: list[int]) -> list[int]:
        return [x + y for x, y in zip(a, b)]

    def zpow(e: int) -> list[int]:
        poly = [0] * p
        poly[e % p] = 1
        return red(poly)

    one = zpow(0)
    for y in range(p):
        zy = zpow(y)
        zy_m1 = [a - b for a, b in zip(zy, one)]
        bs = []
        for k in range(p):
            acc = [0] * (p - 1)
            for u in range(p):
                c = comb(u, k)
                if c:
                    zp = zpow((u * y) % p)
                    acc = [a + c * b for a, b in zip(acc, zp)]
            bs.append(acc)
        for k in range(p - 1):
            lhs = add(mul(zy_m1, bs[k + 1]), mul(zy, bs[k]))
            rhs = [comb(p, k + 1) * x for x in one]
            if lhs != rhs:
                return False
    return True


def main() -> None:
    e = Emitter()
    inputs_dir = Path("inputs/lean")
    if not inputs_dir.is_dir():
        inputs_dir = Path(__file__).resolve().parent / "inputs/lean"

    # ------------------------------------------------------------------
    # 1. Lean provenance verification from inputs/lean/
    # ------------------------------------------------------------------
    comp = json.loads((inputs_dir / "comparator.json").read_text(encoding="utf-8"))
    rec = json.loads((inputs_dir / "receipt.json").read_text(encoding="utf-8"))
    tb_path = Path("trust-boundary.json")
    if not tb_path.is_file():
        tb_path = Path(__file__).resolve().parent / "trust-boundary.json"
    tb = json.loads(tb_path.read_text(encoding="utf-8"))
    ax_lines = (inputs_dir / "axioms.out").read_text(encoding="utf-8").splitlines()

    parsed_axioms = []
    cur = ""
    for ln in ax_lines:
        if ln.startswith("'"):
            if cur:
                parsed_axioms.append(cur)
            cur = ln
        elif cur:
            cur += " " + ln.strip()
    if cur:
        parsed_axioms.append(cur)

    allowed_ax = {"propext", "Classical.choice", "Quot.sound"}
    ax_ok = len(parsed_axioms) == rec["declarations_verified"] == 162
    for entry in parsed_axioms:
        if "[" in entry and "]" in entry:
            used = {x.strip() for x in entry.split("[", 1)[1].rsplit("]", 1)[0].split(",") if x.strip()}
            if not used.issubset(allowed_ax):
                ax_ok = False
    e.check("lean_receipt_and_axioms", (
        rec["status"] == "PASS"
        and rec["allow_native_decide"] is False
        and rec["kernel_bound"] is True
        and rec["fidelity"]["ok"] is True
        and ax_ok
    ))

    comp_thms = comp["theorem_names"]
    lean_claims = [c for c in tb["claims"] if c.get("lean_decl")]
    compat_decls = {
        "GeneralizedQuadrangleC8Lift.quadrangleLift_contains_C8",
        "GeneralizedQuadrangleC8Lift.biaffineQuadrangleLift_contains_C8",
    }
    n_comp = len(comp_thms)
    n_ext_hyp = sum(1 for c in lean_claims if c.get("external_hypothesis"))
    n_compat = sum(1 for c in lean_claims if c.get("lean_decl") in compat_decls)
    n_uncond = n_comp - n_compat
    n_main = sum(1 for c in lean_claims if c.get("in_main"))
    n_decls = int(rec["declarations_verified"])
    sanity_theorems = list(rec["sanity"]["theorems"])
    n_nonvac = sum(1 for t in sanity_theorems if "nonvacuous" in t)
    n_sanity_pos = int(rec["sanity"]["positive_tests"])
    n_sanity_neg = int(rec["sanity"]["negative_tests"])
    n_sanity_total = len(sanity_theorems)
    n_core_decls = n_decls - n_sanity_total
    n_lib_files = len(rec.get("per_file_sha256", {}))
    n_all_lean_files = n_lib_files + 2  # + Challenge.lean + Solution.lean
    e.check("lean_counts_consistent", (
        n_comp == len(lean_claims) == 21
        and n_ext_hyp == 0
        and n_uncond == 19
        and n_compat == 2
        and n_main == 9
        and n_decls == 162
        and n_sanity_total == 48
        and n_nonvac == 19
        and n_sanity_pos == 15
        and n_sanity_neg == 14
        and n_lib_files == 12
    ))

    # ------------------------------------------------------------------
    # 2. Exhaustive planar-function census over F_3, F_5, F_7 + cyclotomic check + p=3 gap
    # ------------------------------------------------------------------
    planar_counts = {}
    planar_totals = {}
    for p in (3, 5, 7):
        tot = p ** (p - 2)
        cnt = 0
        inv2 = pow(2, -1, p)
        for rest in product(range(p), repeat=p - 2):
            vals = (0, 0) + rest
            if is_planar_prime(vals, p):
                a = (vals[2] * inv2) % p
                if a != 0 and all(vals[x] == (a * (x * x - x)) % p for x in range(p)):
                    cnt += 1
                else:
                    raise AssertionError(f"Unexpected non-quadratic planar function mod {p}")
        planar_counts[p] = cnt
        planar_totals[p] = tot
    e.check("planar_census_quadratic_only", (
        planar_totals[3] == 3 and planar_counts[3] == 2
        and planar_totals[5] == 125 and planar_counts[5] == 4
        and planar_totals[7] == 16807 and planar_counts[7] == 6
    ))
    e.check("cyclotomic_binom_recurrence_p3_p5_p7", (
        verify_cyclotomic_recurrence(3)
        and verify_cyclotomic_recurrence(5)
        and verify_cyclotomic_recurrence(7)
    ))

    p3_gap_cycles = count_c8_bg4_prime(3, lambda a, b: a * b, lambda a, b: a * b * b, lambda a, b: b * a * a)
    e.check("step3_sharpness_p3_zero_cycles", p3_gap_cycles == 0)

    # ------------------------------------------------------------------
    # 3. Base BGamma_3(F_q; p1*l1, p1*l1^2) two-family C_8 counts
    # ------------------------------------------------------------------
    bg3_counts = {}
    bg3_formulas = {}
    for q, F in (
        (3, make_prime_field(3)),
        (4, make_f4()),
        (5, make_prime_field(5)),
        (7, make_prime_field(7)),
    ):
        bg3_counts[q] = count_c8_bg3_generic(F)
        main_fam = q ** 4 * (q - 1) ** 2 * (q - 2) * (q - 3) // 8
        para_fam = q ** 4 * (q - 1) ** 3 // 8
        bg3_formulas[q] = main_fam + para_fam
        e.check(f"bg3_count_q{q}", bg3_counts[q] == bg3_formulas[q])
    e.check("bg3_known_values", (
        bg3_counts[3] == 81
        and bg3_counts[4] == 1440
        and bg3_counts[5] == 12500
        and bg3_counts[7] == 280917
    ))

    # ------------------------------------------------------------------
    # 4. Biaffine quadrangle isomorphism spot-checks
    # ------------------------------------------------------------------
    def test_biaffine_iso(p: int, g) -> bool:
        for a, p2, p3, p4 in product(range(p), repeat=4):
            for b, l2, l3, l4 in product(range(p), repeat=4):
                adj_left = (
                    (p2 + l2) % p == (a * b) % p
                    and (p3 + l3) % p == (a * l2) % p
                    and (p4 + l4) % p == g(a, b) % p
                )
                lp3 = (p3 + a * p2) % p
                adj_right = (
                    (l2 + p2) % p == (b * a) % p
                    and (l3 + lp3) % p == (b * (a * a % p)) % p
                    and (l4 + p4) % p == g(a, b) % p
                )
                if adj_left != adj_right:
                    return False
        return True

    e.check("biaffine_iso_p2_p3", (
        test_biaffine_iso(2, lambda a, b: a + b * a)
        and test_biaffine_iso(3, lambda a, b: a * a * (b + 1) + 2 * a * b + b)
    ))

    # ------------------------------------------------------------------
    # 5. Twin blow-up witnesses for all q in {13, 17, 19, 23, 25, 27}
    # ------------------------------------------------------------------
    f25 = make_f25()
    f27 = make_f27()

    e.check("f25_irred", all((x * x + x + 1) % 5 != 0 for x in range(5)))
    e.check("f25_inverses", all(f25.mul(x, f25.inv(x)) == f25.one for x in f25.elems if x != f25.zero))
    e.check("f27_irred", all((x ** 3 + 2 * x ** 2 + 1) % 3 != 0 for x in range(3)))
    e.check("f27_inverses", all(f27.mul(x, f27.inv(x)) == f27.one for x in f27.elems if x != f27.zero))

    witness_specs = [
        (
            13,
            make_prime_field(13),
            lambda b: b // 3,
            [0, 1, 9, 2, 7],
            [0, 0, 4, 1, 4],
            "3,3,3,3,1",
        ),
        (
            17,
            make_prime_field(17),
            lambda b: b // 3,
            [0, 1, 15, 11, 8, 7],
            [0, 0, 11, 5, 3, 7],
            "3,3,3,3,3,2",
        ),
        (
            19,
            make_prime_field(19),
            lambda b: b // 3,
            [0, 1, 11, 10, 2, 5, 17],
            [0, 0, 13, 1, 3, 15, 5],
            "3^6,1",
        ),
        (
            23,
            make_prime_field(23),
            lambda b: b // 3,
            [0, 1, 16, 21, 2, 20, 11, 17],
            [0, 0, 2, 15, 5, 22, 22, 9],
            "3^7,2",
        ),
        (
            25,
            f25,
            lambda x: (x[0] + 5 * x[1]) // 3,
            [(0, 0), (1, 0), (4, 0), (0, 3), (3, 0), (1, 4), (2, 2), (4, 3), (2, 1)],
            [(0, 0), (0, 0), (2, 0), (1, 4), (4, 1), (4, 4), (2, 4), (4, 1), (2, 3)],
            "3^8,1",
        ),
        (
            27,
            f27,
            lambda x: (x[0] + 3 * x[1] + 9 * x[2]) // 3,
            [(0, 0, 0), (1, 0, 0), (2, 1, 1), (1, 2, 0), (2, 0, 0), (2, 1, 2), (2, 0, 2), (0, 0, 1), (2, 1, 0)],
            [(0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 2), (2, 0, 1), (0, 1, 1), (2, 1, 2), (2, 1, 1), (2, 2, 1)],
            "3^9",
        ),
    ]

    total_u_pairs = 0
    total_det3 = 0
    total_q4 = 0
    witness_rows = {}
    for q, F, cls_fn, u, v, _fib in witness_specs:
        m = len(u)
        fibres = defaultdict(int)
        for b in F.elems:
            fibres[cls_fn(b)] += 1
        e.check(f"witness_fibre_max3_q{q}", len(fibres) == m and max(fibres.values()) <= 3)

        n_pairs = comb(m, 2)
        for i, j in combinations(range(m), 2):
            e.check(f"u_distinct_q{q}_{i}_{j}", u[i] != u[j])
        total_u_pairs += n_pairs

        n_triples = comb(m, 3)
        for i, j, k in combinations(range(m), 3):
            e.check(f"det3_nz_q{q}_{i}_{j}_{k}", det3(F, u, v, i, j, k) != F.zero)
        total_det3 += n_triples

        n_quads = 3 * comb(m, 4)
        for a, b, c, d in combinations(range(m), 4):
            e.check(f"q4_1_q{q}_{a}_{b}_{c}_{d}", q4form(F, u, v, a, b, c, d) != F.zero)
            e.check(f"q4_2_q{q}_{a}_{b}_{d}_{c}", q4form(F, u, v, a, b, d, c) != F.zero)
            e.check(f"q4_3_q{q}_{a}_{c}_{b}_{d}", q4form(F, u, v, a, c, b, d) != F.zero)
        total_q4 += n_quads

        witness_rows[q] = {
            "m": m,
            "vertices": 2 * (q ** 4),
            "edges": q ** 5,
            "pairs": n_pairs,
            "triples": n_triples,
            "quads": n_quads,
        }

    total_twin_checks = total_u_pairs + total_det3 + total_q4

    # Direct full-graph C_8 count on q=13 witness plus 3 sharpness controls
    u13, v13 = [0, 1, 9, 2, 7], [0, 0, 4, 1, 4]
    q13_direct_c8 = count_c8_bg4_prime(
        13, lambda a, b: a * u13[b // 3], lambda a, b: a * v13[b // 3], lambda a, b: a * a * u13[b // 3]
    )
    q13_ctrl_fibre4 = count_c8_bg4_prime(
        13,
        lambda a, b: a * u13[0 if b == 12 else b // 3],
        lambda a, b: a * v13[0 if b == 12 else b // 3],
        lambda a, b: a * a * u13[0 if b == 12 else b // 3],
    )
    q13_ctrl_collinear = count_c8_bg4_prime(
        13,
        lambda a, b: a * u13[b // 3],
        lambda a, b: a * (0 if b // 3 == 4 else v13[b // 3]),
        lambda a, b: a * a * u13[b // 3],
    )
    q13_ctrl_rep_u = count_c8_bg4_prime(
        13,
        lambda a, b: a * (0 if b // 3 == 4 else u13[b // 3]),
        lambda a, b: a * v13[b // 3],
        lambda a, b: a * a * (0 if b // 3 == 4 else u13[b // 3]),
    )
    e.check("q13_direct_zero_and_controls", (
        q13_direct_c8 == 0
        and q13_ctrl_fibre4 == 113101560
        and q13_ctrl_collinear == 10796058
        and q13_ctrl_rep_u == 18507528
    ))

    mono_q5_c8 = count_c8_bg4_prime(
        5,
        lambda a, b: (a * pow(b, 2, 5)) % 5,
        lambda a, b: (a * pow(b, 4, 5)) % 5,
        lambda a, b: (a * a * pow(b, 2, 5)) % 5,
    )
    mono_q7_c8 = count_c8_bg4_prime(
        7,
        lambda a, b: (a * pow(b, 3, 7)) % 7,
        lambda a, b: (a * pow(b, 6, 7)) % 7,
        lambda a, b: (a * a * pow(b, 3, 7)) % 7,
    )
    mono_q11_c8 = count_c8_bg4_prime(
        11,
        lambda a, b: (a * pow(b, 2, 11)) % 11,
        lambda a, b: (a * pow(b, 8, 11)) % 11,
        lambda a, b: (a * a * pow(b, 2, 11)) % 11,
    )
    e.check("small_field_monomial_c8_zero", (
        mono_q5_c8 == 0 and mono_q7_c8 == 0 and mono_q11_c8 == 0
    ))

    # ------------------------------------------------------------------
    # Emit computed metrics to numbers.json / numbers.gen.tex
    # ------------------------------------------------------------------
    e.emit("lean_decls", n_decls, note="Audited declarations in Verify.lean / axioms.out")
    e.emit("lean_core_decls", n_core_decls, note="Core library declarations (162 - 48 Sanity)")
    e.emit("lean_sanity_decls", n_sanity_total, note="Sanity declarations (19 non-vacuity + 15 pos + 14 neg)")
    e.emit("lean_comp_theorems", n_comp, note="Palomar Comparator theorems in Challenge.lean")
    e.emit("lean_uncond", n_uncond, note="Unconditional Comparator theorem statements")
    e.emit("lean_compat", n_compat, note="Preserved backward-compatible parameterized Comparator API statements")
    e.emit("lean_main_claims", n_main, note="Main claims tracked in trust-boundary.json (3 unconditional GQ/planar + 6 twin-blowup witnesses)")
    e.emit("lean_nonvac", n_nonvac, note="Non-vacuity witnesses in Sanity.lean")
    e.emit("lean_sanity_pos", n_sanity_pos, note="Positive concrete tests in Sanity.lean")
    e.emit("lean_sanity_neg", n_sanity_neg, note="Negative concrete tests in Sanity.lean")
    e.emit("lean_lib_files", n_lib_files, note="Hashed Lean library files in per_file_sha256")
    e.emit("lean_all_files", n_all_lean_files, note="Total Lean source files (12 library + Challenge + Solution)")
    e.emit("lean_perm_axioms", len(allowed_ax), note="Permitted standard Lean axioms")

    e.emit("planar_p3_tot", planar_totals[3], note="Total normalized maps F_3 -> F_3 vanishing at 0,1")
    e.emit("planar_p3_cnt", planar_counts[3], note="Planar normalized quadratics over F_3")
    e.emit("planar_p5_tot", planar_totals[5], note="Total normalized maps F_5 -> F_5 vanishing at 0,1")
    e.emit("planar_p5_cnt", planar_counts[5], note="Planar normalized quadratics over F_5")
    e.emit("planar_p7_tot", planar_totals[7], fmt=",", note="Total normalized maps F_7 -> F_7 vanishing at 0,1")
    e.emit("planar_p7_cnt", planar_counts[7], note="Planar normalized quadratics over F_7")
    e.emit("p3_gap_cycles", p3_gap_cycles, note="8-cycles in BGamma_4(F_3; p1*l1, p1*l1^2, b*a^2)")
    e.emit("mono_q5_c8", mono_q5_c8, note="Direct C_8 count in BGamma_4(F_5; a*b^2, a*b^4, a^2*b^2)")
    e.emit("mono_q7_c8", mono_q7_c8, note="Direct C_8 count in BGamma_4(F_7; a*b^3, a*b^6, a^2*b^3)")
    e.emit("mono_q11_c8", mono_q11_c8, note="Direct C_8 count in BGamma_4(F_11; a*b^2, a*b^8, a^2*b^2)")

    e.emit("bg3_c8_q3", bg3_counts[3], fmt=",", note="Exact 8-cycles in BGamma_3(F_3; p1*l1, p1*l1^2)")
    e.emit("bg3_c8_q4", bg3_counts[4], fmt=",", note="Exact 8-cycles in BGamma_3(F_4; p1*l1, p1*l1^2)")
    e.emit("bg3_c8_q5", bg3_counts[5], fmt=",", note="Exact 8-cycles in BGamma_3(F_5; p1*l1, p1*l1^2)")
    e.emit("bg3_c8_q7", bg3_counts[7], fmt=",", note="Exact 8-cycles in BGamma_3(F_7; p1*l1, p1*l1^2)")

    for q, row in witness_rows.items():
        e.emit(f"w{q}_m", row["m"], note=f"Line classes m at q={q}")
        e.emit(f"w{q}_V", row["vertices"], fmt=",", note=f"Vertices 2*q^4 at q={q}")
        e.emit(f"w{q}_E", row["edges"], fmt=",", note=f"Edges q^5 at q={q}")
        e.emit(f"w{q}_pairs", row["pairs"], note=f"Distinct u_i pairs C(m,2) at q={q}")
        e.emit(f"w{q}_triples", row["triples"], note=f"Collinearity triples C(m,3) at q={q}")
        e.emit(f"w{q}_quads", row["quads"], note=f"Four-class q4 checks 3*C(m,4) at q={q}")

    e.emit("witness_field_count", len(witness_specs), note="Number of verified C_8-free BGamma_4 field orders")
    e.emit("twin_pairs_total", total_u_pairs, fmt=",", note="Total u-distinctness pair checks across q=13..27")
    e.emit("twin_triples_total", total_det3, fmt=",", note="Total det3 triple checks across q=13..27")
    e.emit("twin_quads_total", total_q4, fmt=",", note="Total q4Form cyclic-order checks across q=13..27")
    e.emit("twin_checks_total", total_twin_checks, fmt=",", note="Combined algebraic checks (pairs + triples + quads) across q=13..27")

    e.emit("q13_direct_c8", q13_direct_c8, note="Exhaustive direct 8-cycle count for q=13 witness")
    e.emit("q13_ctrl_fibre4", q13_ctrl_fibre4, fmt=",", note="8-cycles in q=13 fibre-size-4 perturbation")
    e.emit("q13_ctrl_collinear", q13_ctrl_collinear, fmt=",", note="8-cycles in q=13 collinear-triple perturbation")
    e.emit("q13_ctrl_repu", q13_ctrl_rep_u, fmt=",", note="8-cycles in q=13 repeated-u perturbation")

    e.save()


if __name__ == "__main__":
    main()
