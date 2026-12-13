# An Exact Finite-Completion Closure Theorem and New Lower Bounds for Descartes Numbers ($m > 10^{32}$) and Odd Deficient-Perfect Numbers ($m > 10^{30}$)

[![Live Report](https://img.shields.io/badge/GitHub%20Pages-Live%20Report-38bdf8?style=flat-square)](https://jrobert1430-cyber.github.io/descartes-deficient-perfect-closure-bounds/)
[![Verification](https://img.shields.io/badge/Z3%20%2B%20SymPy%20%2B%20C%2B%2B20-Verified-4ade80?style=flat-square)](verify/verification_receipt.json)

**Author:** Josh Roberts  
**License:** Dual Apache-2.0 (verification & C++20 code) / CC-BY-4.0 (manuscript & docs)  
**Manuscript:** [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) (`math.NT`)  
**Interactive Summary:** [GitHub Pages Report](https://jrobert1430-cyber.github.io/descartes-deficient-perfect-closure-bounds/)

> [!IMPORTANT]
> **Plain-English Bottom Line:** A Descartes number is an odd integer $n = mw$ with $w > 1$ composite, $\gcd(m, w) = 1$, and $\sigma(m)(w + 1) = 2mw$ — equivalently, $m = s^2$ is an odd deficient-perfect number ($0 < 2m - \sigma(m) \mid m$) with $w = 2m/(2m - \sigma(m)) - 1$ composite. By proving an exact algebraic **Finite-Completion Closure Theorem** that pins the largest prime power $p^{2a}$ directly to the core $A$ ($m = A p^{2a}$), we eliminate the outer prime loop ($O(m^{0.35})$ complexity) and certify in overflow-free `unsigned __int128` C++20 — **with no cube-free assumption** — that every counterexample to Descartes's $D = 3003^2 \cdot 22021 = 198{,}585{,}576{,}189$ obeys $m > 10^{32}$ ($n > 9 \times 10^{32}$, a $10^{20}\times$ improvement) and every odd deficient-perfect number $m \neq 3003^2$ obeys $m > 10^{30}$ ($5 \times 10^{17}\times$ improvement).

![Overview](figures/overview.svg)

## Summary

We prove an exact algebraic **Finite-Completion Closure Theorem** (SymPy + 9 Z3 UNSAT proofs) locking the largest prime power $p^{2a}$ of any odd deficient-perfect number $m = A p^{2a}$ ($p \nmid A$) either to a prime divisor of $\sigma(A)$ or to the unique nearest integer $\operatorname{round}(2A / (2A - \sigma(A)))$, with an explicit finite upper bound on $p^{2a}$ for every $p$. Eliminating the outer prime loop cuts exact exhaustive complexity to $O(m^{0.35})$ and yields (in overflow-free `unsigned __int128` C++20, with **no cube-free assumption**):

1. **Descartes Factorizations:** Every $(m, w) \neq (3003^2, 22021)$ satisfies $\mathbf{m > 10^{32}}$ ($n > 9 \times 10^{32}$, $10^{20}\times$ over Tóth 2021).
2. **All Odd Deficient-Perfect Numbers:** Every odd deficient-perfect $m \neq 3003^2$ satisfies $\mathbf{m > 10^{30}}$ ($5 \times 10^{17}\times$ over OEIS A271816).
3. **Unbounded Core Closures:** $3003^2$ is the unique odd deficient-perfect completion $A p^{2a}$ (over all primes $p$ and all exponents $a \ge 1$) of all 4 Descartes 3-prime sub-cores and all 125 non-cube-free cores $3^{2a} 7^{2b} 11^{2c}$ ($1 \le a, b, c \le 5$).
4. **Unconditional Non-Cube-Free Bounds:** $\gcd(m, 15) = 1 \implies \omega(m) \ge 13,\, m > 1.18 \times 10^{36}$ ($n > 2.95 \times 10^{37}$) and $\gcd(m, 105) = 1 \implies \omega(m) \ge 22,\, m > 1.229 \times 10^{72}$ ($n > 2.582 \times 10^{73}$).

## Exhaustive Bound Summary

| Target Class | Prior Bound | New Exact Bound | Improvement | Search Nodes | Completions Checked | Runtime (3 threads) |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| Descartes $(m, w) \neq (3003^2, 22021)$ | $m > 10^{12}$ (Tóth, 2021) | $m > 10^{32}$ ($n > 9 \times 10^{32}$) | $10^{20}\times$ | `1,598,614,798` | `1,010,068,440` | `147.36 s` |
| Odd deficient-perfect $m \neq 3003^2$ | $m > 2 \times 10^{12}$ (OEIS A271816) | $m > 10^{30}$ | $5 \times 10^{17}\times$ | `2,312,101,626` | `1,376,752,854` | `216.45 s` |

## Repository Files

| File | Role |
| :--- | :--- |
| [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) | Full manuscript (`math.NT`), proofs of Lemma 1, Theorem 2 (Finite-Completion Closure), Proposition 1, and Theorem 3 |
| [`verify.py`](verify.py) | Standalone exact-arithmetic verifier (SymPy identity, 9 Z3 `UNSAT` goals, `u128` overflow check, `Fraction` coprime bounds, 4+125 unbounded closures, C++20 cross-validation) |
| [`descartes_search_v2.cpp`](descartes_search_v2.cpp) | Overflow-free `unsigned __int128` C++20 exhaustive search engine (3-thread parallel) |
| [`brute_verify.cpp`](brute_verify.cpp) | Independent linear-SPF brute-force cross-checker up to $s = 500{,}000$ ($m \le 2.5 \times 10^{11}$) |
| [`verify/verification_receipt.json`](verify/verification_receipt.json) | Recorded deterministic verification receipt (`2026-12-07T23:09:40Z`) |
| [`figures/overview.svg`](figures/overview.svg) | Magnitude lower-bound comparison & proof-stack overview figure |
| [`docs/index.html`](docs/index.html) | GitHub Pages summary report |

## Assumptions, Verification & How to Challenge / Reproduce

- **Exact Arithmetic Only (Zero Floating-Point Trust):** `verify.py` uses solely Python arbitrary-precision `int`, `fractions.Fraction`, `sympy`, and `z3` (`UNSAT` proofs over exact nonlinear integers). The C++20 engine uses exact `unsigned __int128` arithmetic and deterministic 64-bit Miller-Rabin (Sinclair 2011 bases).
- **Overflow Safety Ceiling:** For $X_{\max} = 10^{16}$ ($m \le 10^{32}$), `verify.py` proves $p_1 \in \{3, 5, 7\}$, bounding intermediate products below $3 \cdot X_{\max}^2 \cdot 49 = 1.47 \times 10^{34} \ll 2^{128} - 1 \approx 3.40 \times 10^{38}$.
- **Explicit Open Boundary:** Global uniqueness of Descartes's number for $m > 10^{32}$ (and existence of odd deficient-perfect numbers $> 10^{30}$) remains open. Theorem 3 certifies the finite ranges $m \le 10^{32}$ (Descartes) and $m \le 10^{30}$ (odd deficient-perfect), while Theorem 2 and Proposition 1 give unbounded structural obstructions.
- **What Would Falsify a Claim:** Finding any odd deficient-perfect $m = s^2 \neq 3003^2$ with $s \le 10^{15}$ (or Descartes $(m, w)$ with $s \le 10^{16}$), finding an arithmetic discrepancy in any of the 9 Z3 `UNSAT` goals in [`verify.py`](verify.py), or exhibiting a discrepancy between [`brute_verify.cpp`](brute_verify.cpp) and [`descartes_search_v2.cpp`](descartes_search_v2.cpp).

### Reproducible Verification

```bash
# Fast exact verification (~5 s): SymPy, 9 Z3 proofs, unbounded closures, C++20 cross-check to m <= 10^24
python3 verify.py

# Independent linear-SPF brute-force verifier up to s = 500,000 (m <= 2.5e11)
g++ -O3 -std=c++20 brute_verify.cpp -o brute_verify
./brute_verify

# Full C++20 world-record certificates (~147 s and ~216 s on 3 threads)
g++ -O3 -std=c++20 -pthread descartes_search_v2.cpp -o descartes_search_v2
./descartes_search_v2 10000000000000000 desc 3
./descartes_search_v2 1000000000000000 dp 3
```

## AI-Assistance Disclosure

In preparing this research note, C++20 search engine, and exact verification suite, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with literature cross-checking, algebraic proof structuring, and C++20/Z3 verification engineering. Every algebraic identity, Z3 proof, unbounded core closure, and C++20 cross-check is deterministically reproduced by `verify.py` and `descartes_search_v2.cpp`; no LLM or external service is required to check any result.
