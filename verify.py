#!/usr/bin/env python3
"""
Standalone deterministic exact-arithmetic verification suite for
Descartes Numbers and Odd Deficient-Perfect Numbers (Finite-Completion Closure & Lower Bounds).

Zero floating-point trust: uses only Python int, fractions.Fraction, sympy, z3,
and exact integer C++20 cross-validation.
"""

from fractions import Fraction
import hashlib
from math import gcd
from pathlib import Path
import subprocess
import sys
import sympy
import z3

REPO_DIR = Path(__file__).resolve().parent


def sigma_prime_pow(p: int, exp: int) -> int:
    return (pow(p, exp + 1) - 1) // (p - 1)


def verify_descartes_example():
    m = (3**2) * (7**2) * (11**2) * (13**2)
    w = 22021
    n = m * w
    assert m == 3003**2 == 9018009
    assert n == 198585576189
    assert w == (19**2) * 61 and not sympy.isprime(w)
    assert (m * w) % 2 == 1
    assert gcd(m, w) == 1
    sig_m = (
        sigma_prime_pow(3, 2)
        * sigma_prime_pow(7, 2)
        * sigma_prime_pow(11, 2)
        * sigma_prime_pow(13, 2)
    )
    assert sig_m == 13 * 57 * 133 * 183 == 18035199
    assert sig_m * (w + 1) == 2 * m * w
    d = 2 * m - sig_m
    assert d == 819 and m % d == 0
    r = m // d
    assert r == 11011 and 2 * r - 1 == w
    assert gcd(m, sig_m) == d
    print("[PASS] 1. Exact verification of Descartes's example D = 198,585,576,189")


def verify_theorem_1_and_2_symbolic_z3():
    # SymPy exact identity check: (p-1)*(2*A*P - S*(p*P - 1)/(p-1)) == ((2*A - S)*p - 2*A)*P + S
    A_s, S_s, p_s, P_s = sympy.symbols("A S p P", integer=True)
    lhs = sympy.expand((p_s - 1) * (2 * A_s * P_s) - S_s * (p_s * P_s - 1))
    rhs = sympy.expand(((2 * A_s - S_s) * p_s - 2 * A_s) * P_s + S_s)
    assert sympy.simplify(lhs - rhs) == 0

    # Z3 proofs of Theorem 2 inequalities (zero float, exact nonlinear integer/real arithmetic!)
    # Setup: A >= 9 (odd square > 1), A < S < 2*A, D0 = 2*A - S > 0, p >= 3 odd, P >= p^2,
    #        0 < d <= A, (p - 1)*d == (D0*p - 2*A)*P + S.
    def assert_unsat(name: str, constraints):
        s = z3.Solver()
        s.set("timeout", 15000)
        s.add(*constraints)
        res = s.check()
        assert res == z3.unsat, f"Z3 check failed for {name}: got {res}"

    A, S, p, P, d = z3.Ints("A S p P d")
    D0 = 2 * A - S
    base = [
        A >= 9,
        S > A,
        S < 2 * A,
        A % 2 == 1,
        S % 2 == 1,
        p >= 3,
        p % 2 == 1,
        P >= p * p,
        d >= 1,
        d <= A,
        (p - 1) * d == (D0 * p - 2 * A) * P + S,
    ]

    # (a) Delta = D0*p - 2*A is odd, hence != 0
    assert_unsat("Delta_nonzero", base + [D0 * p - 2 * A == 0])

    # (b) Strict lower bound: D0*p > S (equivalently p > S / D0 = 2A/D0 - 1)
    assert_unsat("lower_bound_S_over_D0", base + [D0 * p <= S])

    # (c) Sharp lower bound: 2A - D0*p < D0 / p  <=>  p*(2A - D0*p) < D0  (so p > 2A/D0 - 1/p)
    assert_unsat("sharp_lower_bound_1_over_p", base + [p * (2 * A - D0 * p) >= D0])

    # (d) Half-integer lower bound: 2*(2A - D0*p) < D0  (so p > 2A/D0 - 1/2)
    assert_unsat("half_integer_lower", base + [2 * (2 * A - D0 * p) >= D0])

    # (e) Upper bound: (D0*p - 2A)*p < A
    assert_unsat("upper_bound_quadratic", base + [(D0 * p - 2 * A) * p >= A])

    # (f) Half-integer upper bound: 2*(D0*p - 2A) < D0  (so p < 2A/D0 + 1/2)
    assert_unsat("half_integer_upper", base + [2 * (D0 * p - 2 * A) >= D0])

    # (g) Floor-interval consequence: let q = (2A) div D0 (so D0*q <= 2A < D0*(q+1));
    #     then p == q OR p == q + 1!
    q = z3.Int("q")
    assert_unsat(
        "floor_interval_q_or_q_plus_1",
        base + [D0 * q <= 2 * A, 2 * A < D0 * (q + 1), p != q, p != q + 1],
    )

    # (h) Finite-exponent upper bound for ALL p (allowing d <= A * Pe where Pe = p^e >= 1):
    Pe = z3.Int("Pe")
    base_all = [
        A >= 1,
        S >= A,
        S < 2 * A,
        A % 2 == 1,
        S % 2 == 1,
        p >= 3,
        p % 2 == 1,
        Pe >= 1,
        P >= p * p,
        d >= 1,
        d <= A * Pe,
        (p - 1) * d == (D0 * p - 2 * A) * P + S,
    ]
    # If D0*p < 2A: (2A - D0*p)*P < S
    assert_unsat("exp_bound_neg_Delta", base_all + [D0 * p < 2 * A, (2 * A - D0 * p) * P >= S])
    # If D0*p > 2A: (D0*p - 2A)*P <= (p - 1)*A*Pe - S
    assert_unsat(
        "exp_bound_pos_Delta",
        base_all + [D0 * p > 2 * A, (D0 * p - 2 * A) * P > (p - 1) * A * Pe - S],
    )

    # (i) Exact abundancy lower bounds & 105 \nmid m
    assert Fraction(13, 9) * Fraction(31, 25) * Fraction(57, 49) == Fraction(22971, 11025) > 2
    assert Fraction(13, 9) * Fraction(31, 25) == Fraction(403, 225) > Fraction(5, 3)

    # Verify smallest composite w == 1 (mod 4) for each coprimality case:
    def min_comp_w(coprime_to: int, min_val: int = 5) -> int:
        w = min_val
        while w % 4 != 1:
            w += 1
        while sympy.isprime(w) or gcd(w, coprime_to) != 1:
            w += 4
        return w

    assert min_comp_w(1) == 9
    assert min_comp_w(3) == 25
    assert min_comp_w(15) == 49
    assert min_comp_w(7, 13) == 25
    assert min_comp_w(11, 21) == 21

    # (j) Exact u128 overflow safety check for X = 10^16 (m <= 10^32)
    X_max = 10**16
    UINT128_MAX = (1 << 128) - 1
    # Verify p1 >= 11 is pruned at root (below 9/5) and p1 = 7 is pruned at depth 1 (below 25/13) for X = 10^16:
    prod_p7, ceil_I7 = 1, Fraction(1, 1)
    for pr in sympy.primerange(7, 100):
        if prod_p7 * pr > X_max:
            break
        prod_p7 *= pr
        ceil_I7 *= Fraction(pr, pr - 1)
    assert ceil_I7 < Fraction(25, 13)  # p1 = 7 pruned by Descartes bound 25/13!

    prod_p11, ceil_I11 = 1, Fraction(1, 1)
    for pr in sympy.primerange(11, 100):
        if prod_p11 * pr > X_max:
            break
        prod_p11 *= pr
        ceil_I11 *= Fraction(pr, pr - 1)
    assert ceil_I11 < Fraction(9, 5)  # p1 >= 11 pruned at root by 9/5!
    # Therefore p1 in {3, 5, 7}, so L_num <= 49, L_den <= 25!
    max_intermediate = 3 * (X_max**2) * 49
    assert max_intermediate < UINT128_MAX
    print("[PASS] 2. Exact SymPy & Z3 proofs of Theorems 1 & 2 (all 9 Z3 goals UNSAT) + u128 safety")


def verify_unconditional_coprime_bounds():
    primes = list(sympy.primerange(3, 500))

    # Case p1 = 7 -> I(m) >= 25/13
    prod_I = Fraction(1, 1)
    prod_s = 1
    cnt = 0
    last_p = 0
    for p in primes:
        if p < 7:
            continue
        prod_I *= Fraction(p, p - 1)
        prod_s *= p
        cnt += 1
        last_p = p
        if prod_I > Fraction(25, 13):
            break
    assert cnt == 13 and last_p == 53
    assert prod_s == 1086305282573001491
    assert prod_s**2 == 1180059166946008616862681632688223081
    assert prod_s**2 > 118 * (10**34)  # > 1.18 * 10^36
    assert 25 * (prod_s**2) == 29501479173650215421567040817205577025
    assert 25 * (prod_s**2) > 295 * (10**35)  # > 2.95 * 10^37
    # Confirm cnt - 1 = 12 primes is strictly <= 25/13:
    assert prod_I * Fraction(52, 53) <= Fraction(25, 13)

    # Case p1 >= 11 -> I(m) >= 21/11
    prod_I2 = Fraction(1, 1)
    prod_s2 = 1
    cnt2 = 0
    last_p2 = 0
    for p in primes:
        if p < 11:
            continue
        prod_I2 *= Fraction(p, p - 1)
        prod_s2 *= p
        cnt2 += 1
        last_p2 = p
        if prod_I2 > Fraction(21, 11):
            break
    assert cnt2 == 22 and last_p2 == 101
    assert prod_s2 == 1108868401707130290000301508954796967
    assert prod_s2**2 > 1229 * (10**69)  # > 1.229 * 10^72
    assert 21 * (prod_s2**2) > 2582 * (10**70)  # > 2.582 * 10^73
    assert prod_I2 * Fraction(100, 101) <= Fraction(21, 11)

    # Case 3 \nmid n (p1 >= 5, w >= 25 => I(m) >= 25/13)
    prod_I3 = Fraction(1, 1)
    prod_s3 = 1
    cnt3 = 0
    for p in primes:
        if p < 5:
            continue
        prod_I3 *= Fraction(p, p - 1)
        prod_s3 *= p
        cnt3 += 1
        if prod_I3 > Fraction(25, 13):
            break
    assert cnt3 == 6 and prod_s3 == 5 * 7 * 11 * 13 * 17 * 19 == 1616615
    assert prod_I3 * Fraction(18, 19) <= Fraction(25, 13)

    print("[PASS] 3. Exact unconditional (non-cube-free) Fraction bounds for gcd(m,15)=1 and 3 nmid n")


def complete_core_exact(A: int, sigA: int, used_primes: set):
    D0 = 2 * A - sigA
    if D0 <= 0:
        return []
    sig_pf = set(sympy.factorint(sigA).keys())
    q0 = (2 * A) // D0
    cands = {p for p in sig_pf if p > 2 and p not in used_primes}
    for cand in (q0, q0 + 1):
        if cand >= 3 and (cand & 1) and cand not in used_primes and sympy.isprime(cand):
            cands.add(cand)

    sols = []
    for p in sorted(cands):
        if D0 * p <= sigA:
            continue
        e = 0
        tmp = sigA
        while tmp % p == 0:
            tmp //= p
            e += 1
        Delta = D0 * p - 2 * A
        assert Delta != 0 and (Delta & 1) == 1
        if Delta < 0:
            max_p2a = (sigA - 1) // (-Delta)
        else:
            numer = (p - 1) * A * pow(p, e) - sigA
            if numer < p * p:
                continue
            max_p2a = numer // Delta

        p2 = p * p
        p2a = p2
        a = 1
        sig_p2a = 1 + p + p2
        while p2a <= max_p2a:
            m = A * p2a
            sig_m = sigA * sig_p2a
            if sig_m >= 2 * m:
                break
            d = 2 * m - sig_m
            if m % d == 0:
                sols.append((p, a, m, d, m // d, 2 * (m // d) - 1))
            a += 1
            p2a *= p2
            sig_p2a = sig_p2a * p2 + p + 1
    return sols


def verify_unbounded_core_closures():
    # All 4 three-prime sub-cores of Descartes's example
    descartes_subcores = [
        [(3, 2), (7, 2), (11, 2)],
        [(3, 2), (7, 2), (13, 2)],
        [(3, 2), (11, 2), (13, 2)],
        [(7, 2), (11, 2), (13, 2)],
    ]
    for core in descartes_subcores:
        A, sigA = 1, 1
        used = set()
        for p, e in core:
            A *= p**e
            sigA *= sigma_prime_pow(p, e)
            used.add(p)
        sols = complete_core_exact(A, sigA, used)
        assert len(sols) == 1 and sols[0][2] == 9018009 and sols[0][5] == 22021

    # All 125 non-cube-free power variations 3^{2a} * 7^{2b} * 11^{2c} (1 <= a,b,c <= 5)
    all_sols = []
    for a in range(1, 6):
        for b in range(1, 6):
            for c in range(1, 6):
                A = (3 ** (2 * a)) * (7 ** (2 * b)) * (11 ** (2 * c))
                sigA = sigma_prime_pow(3, 2 * a) * sigma_prime_pow(7, 2 * b) * sigma_prime_pow(11, 2 * c)
                if sigA < 2 * A:
                    all_sols.extend(complete_core_exact(A, sigA, {3, 7, 11}))
    assert len(all_sols) == 1 and all_sols[0][2] == 9018009
    print("[PASS] 4. Complete unbounded Theorem 2 closures of all 4 Descartes sub-cores + 125 non-cube-free cores")


def verify_cpp_cross_validation():
    import tempfile
    tmp_build = Path(tempfile.mkdtemp(prefix="descartes_verify_"))
    brute_src = REPO_DIR / "brute_verify.cpp"
    v2_src = REPO_DIR / "descartes_search_v2.cpp"
    brute_bin = tmp_build / "brute_verify"
    v2_bin = tmp_build / "descartes_search_v2"
    subprocess.run(["g++", "-O3", "-std=c++20", str(brute_src), "-o", str(brute_bin)], check=True)
    subprocess.run(["g++", "-O3", "-std=c++20", "-pthread", str(v2_src), "-o", str(v2_bin)], check=True)
    assert brute_bin.exists() and v2_bin.exists() and v2_src.exists()

    # 1. Run completely independent SPF brute-force verifier up to s = 500,000
    r_brute = subprocess.run([str(brute_bin)], capture_output=True, text=True, check=True)
    assert "dp_hits=1" in r_brute.stdout and "lemma_violations=0" in r_brute.stdout

    # 2. Run v2 exact search up to m <= 10^24 (X = 10^12) for DESCARTES_ONLY (~0.25s)
    r_v2 = subprocess.run([str(v2_bin), "1000000000000", "desc", "3"], capture_output=True, text=True, check=True)
    assert "hits=1" in r_v2.stdout and "s=3003 m=9018009" in r_v2.stdout

    # 3. Record SHA-256 of exact C++20 source
    sha_src = hashlib.sha256(v2_src.read_bytes()).hexdigest()
    print(f"[PASS] 5. C++20 cross-validation (brute_verify s<=500k + v2 m<=10^24) | src SHA-256={sha_src[:16]}...")


if __name__ == "__main__":
    verify_descartes_example()
    verify_theorem_1_and_2_symbolic_z3()
    verify_unconditional_coprime_bounds()
    verify_unbounded_core_closures()
    verify_cpp_cross_validation()
    print("\nALL EXACT VERIFICATIONS PASSED (EXIT 0).")
    sys.exit(0)
