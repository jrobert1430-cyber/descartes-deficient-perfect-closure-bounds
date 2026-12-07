# An Exact Finite-Completion Closure Theorem and New Lower Bounds for Descartes Numbers ($m > 10^{32}$) and Odd Deficient-Perfect Numbers ($m > 10^{30}$)

**Author:** Josh Roberts  
**License:** Dual Apache-2.0 (verification & C++20 code) / CC-BY-4.0 (manuscript & docs)  
**Manuscript:** [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) (`math.NT`)

## Summary

We prove an exact algebraic **Finite-Completion Closure Theorem** (SymPy + 9 Z3 UNSAT proofs) locking the largest prime power $p^{2a}$ of any odd deficient-perfect number $m = A p^{2a}$ ($p \nmid A$) either to a prime divisor of $\sigma(A)$ or to the unique nearest integer $\operatorname{round}(2A / (2A - \sigma(A)))$, with an explicit finite upper bound on $p^{2a}$ for every $p$. Eliminating the outer prime loop cuts exact exhaustive complexity to $O(m^{0.35})$ and yields (in overflow-free `unsigned __int128` C++20, with **no cube-free assumption**):

1. **Descartes Factorizations:** Every $(m, w) \neq (3003^2, 22021)$ satisfies **$m > 10^{32}$** ($n > 9 \times 10^{32}$, $10^{20}\times$ over Tóth 2021).
2. **All Odd Deficient-Perfect Numbers:** Every odd deficient-perfect $m \neq 3003^2$ satisfies **$m > 10^{30}$** ($5 \times 10^{17}\times$ over OEIS A271816).
3. **Unbounded Core Closures:** $3003^2$ is the unique odd deficient-perfect completion $A p^{2a}$ (over all primes $p$ and all exponents $a \ge 1$) of all 4 Descartes 3-prime sub-cores and all 125 non-cube-free cores $3^{2a} 7^{2b} 11^{2c}$ ($1 \le a, b, c \le 5$).
4. **Unconditional Non-Cube-Free Bounds:** $\gcd(m, 15) = 1 \implies \omega(m) \ge 13,\, m > 1.18 \times 10^{36}$ and $\gcd(m, 105) = 1 \implies \omega(m) \ge 22,\, m > 1.229 \times 10^{72}$.

## Reproducible Verification

```bash
# Fast exact verification (~5 s): SymPy, 9 Z3 proofs, unbounded closures, C++20 cross-check to m <= 10^24
python3 verify.py

# Full C++20 world-record certificates (~147 s and ~216 s on 3 threads)
g++ -O3 -std=c++20 -pthread descartes_search_v2.cpp -o descartes_search_v2
./descartes_search_v2 10000000000000000 desc 3
./descartes_search_v2 1000000000000000 dp 3
```

## AI-Assistance Disclosure

In preparing this research note, C++20 search engine, and exact verification suite, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with literature cross-checking, algebraic proof structuring, and C++20/Z3 verification engineering. Every algebraic identity, Z3 proof, unbounded core closure, and C++20 cross-check is deterministically reproduced by `verify.py` and `descartes_search_v2.cpp`; no LLM or external service is required to check any result.
