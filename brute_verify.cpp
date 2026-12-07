#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

// Completely independent brute-force verification up to S_MAX = 500,000 (m <= 2.5e11):
// 1. Computes sigma(s^2) directly from SPF sieve for EVERY odd s <= 500,000.
// 2. Checks EVERY odd s for (2*s^2 - sigma(s^2)) | s^2 (ALL odd deficient-perfect numbers).
// 3. Independently tests the Unique-Odd-Completion Lemma on EVERY odd composite s <= 500,000
//    with 0 < d = 2*s^2 - sigma(s^2) <= A = (s / p_max^{a_max})^2 and p_max \nmid sigma(A):
//    asserts p_max is ALWAYS in {floor(2A/D0), floor(2A/D0)+1} AND |p_max - 2A/D0| < 1/2!

int main() {
    const u64 S_MAX = 500000;
    std::vector<u64> spf(S_MAX + 1, 0);
    for (u64 i = 2; i <= S_MAX; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            if (i <= S_MAX / i) {
                for (u64 j = i * i; j <= S_MAX; j += i) {
                    if (spf[j] == 0) spf[j] = i;
                }
            }
        }
    }

    u64 dp_hits = 0;
    u64 lemma_cases = 0;
    u64 lemma_set1_cases = 0;
    u64 lemma_violations = 0;

    for (u64 s = 3; s <= S_MAX; s += 2) {
        // Factor s completely via SPF
        u64 tmp = s;
        u128 sig_m = 1;
        u64 p_max = 0;
        u64 p_max_pow = 1;
        u128 sig_p_max = 1;

        while (tmp > 1) {
            u64 p = spf[tmp];
            u64 pe = 1;
            u128 sp = 1;
            u128 pp = 1;
            while (tmp % p == 0) {
                tmp /= p;
                pe *= p;
                pp *= p; sp += pp;
                pp *= p; sp += pp;
            }
            sig_m *= sp;
            if (p > p_max) {
                p_max = p;
                p_max_pow = pe;
                sig_p_max = sp;
            }
        }

        u128 m = (u128)s * s;
        if (sig_m < 2 * m) {
            u128 d = 2 * m - sig_m;
            if (m % d == 0) {
                ++dp_hits;
                std::cout << "BRUTE HIT: s=" << s << " m=" << (u64)m
                          << " d=" << (u64)d << " r=" << (u64)(m / d) << "\n";
            }

            // Test Unique-Odd-Completion Lemma whenever s has >= 2 distinct primes and d <= A!
            u64 s0 = s / p_max_pow;
            if (s0 > 1) {
                u128 A = (u128)s0 * s0;
                u128 sigA = sig_m / sig_p_max;
                if (d <= A) {
                    if (sigA % p_max == 0) {
                        ++lemma_set1_cases;
                    } else {
                        ++lemma_cases;
                        u128 D0 = 2 * A - sigA;
                        // Check |p_max - 2A/D0| < 1/2  <=>  2*|D0*p_max - 2A| < D0
                        u128 lhs = D0 * p_max;
                        u128 rhs = 2 * A;
                        u128 diff = (lhs > rhs) ? (lhs - rhs) : (rhs - lhs);
                        u128 q = (2 * A) / D0;
                        bool in_q_q1 = (p_max == q || p_max == q + 1);
                        if (!(2 * diff < D0 && in_q_q1)) {
                            ++lemma_violations;
                            std::cerr << "VIOLATION at s=" << s << " p_max=" << p_max << "\n";
                        }
                    }
                }
            }
        }
    }

    std::cout << "BRUTE_VERIFY S_MAX=" << S_MAX
              << " dp_hits=" << dp_hits
              << " lemma_d<=A_nondiv_cases=" << lemma_cases
              << " lemma_d<=A_div_cases=" << lemma_set1_cases
              << " lemma_violations=" << lemma_violations << "\n";
    assert(dp_hits == 1);
    assert(lemma_violations == 0);
    return 0;
}
