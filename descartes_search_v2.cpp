#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + (x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static inline u64 mulmod64(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

static u64 powmod64(u64 a, u64 d, u64 m) {
    u64 r = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        d >>= 1;
    }
    return r;
}

// Deterministic Miller-Rabin for all 64-bit unsigned integers (Sinclair 2011)
static bool is_prime64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small_p) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    static constexpr u64 bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : bases) {
        if (a % n == 0) continue;
        u64 x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static inline u64 gcd64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 gcd128(u128 a, u128 b) {
    while (b) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    u128 res = 0;
    while (b > 0) {
        if (b & 1) {
            if (res >= m - a) res -= (m - a);
            else res += a;
        }
        b >>= 1;
        if (b > 0) {
            if (a >= m - a) a -= (m - a);
            else a += a;
        }
    }
    return res;
}

static u128 powmod128(u128 a, u128 d, u128 m) {
    u128 r = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) r = mulmod128(r, a, m);
        a = mulmod128(a, a, m);
        d >>= 1;
    }
    return r;
}

static bool is_prime128(u128 n) {
    if (n <= (u128)UINT64_MAX) return is_prime64((u64)n);
    static constexpr u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
    for (u64 p : bases) {
        if (n % p == 0) return false;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    for (u64 a : bases) {
        u128 x = powmod128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod128(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static u64 pollard_rho64(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; ; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) { return (mulmod64(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = gcd64(diff, n);
        }
        if (d != n) return d;
    }
}

static void factor64(u64 n, u64* out, int& cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) {
        out[cnt++] = n;
        return;
    }
    u64 d = pollard_rho64(n);
    factor64(d, out, cnt);
    factor64(n / d, out, cnt);
}

static u128 pollard_rho128(u128 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; ; ++c) {
        u128 x = 2, y = 2, d = 1;
        auto f = [&](u128 v) {
            u128 sq = mulmod128(v, v, n);
            sq += c;
            if (sq >= n) sq -= n;
            return sq;
        };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u128 diff = x > y ? x - y : y - x;
            d = gcd128(diff, n);
        }
        if (d != n) return d;
    }
}

static void factor128_buf(u128 n, u64* out, int& cnt, u64 max_prime_needed) {
    if (n <= 1) return;
    static constexpr u64 trial[] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};
    for (u64 p : trial) {
        if (n % p == 0) {
            if (p <= max_prime_needed) out[cnt++] = p;
            while (n % p == 0) n /= p;
        }
    }
    if (n <= 1) return;
    if (n <= (u128)UINT64_MAX) {
        u64 tmp[64];
        int tc = 0;
        factor64((u64)n, tmp, tc);
        for (int i = 0; i < tc; ++i) {
            if (tmp[i] <= max_prime_needed) out[cnt++] = tmp[i];
        }
        return;
    }
    if (is_prime128(n)) {
        if (n <= (u128)max_prime_needed) out[cnt++] = (u64)n;
        return;
    }
    u128 d = pollard_rho128(n);
    factor128_buf(d, out, cnt, max_prime_needed);
    factor128_buf(n / d, out, cnt, max_prime_needed);
}

static std::vector<u64> primes;

// Precomputed prime factors of sigma(p^2) = p^2 + p + 1 for primes[i] with i < CACHE_PRIMES
static constexpr size_t CACHE_PRIMES = 50000; // covers primes up to ~611,953
static std::vector<u64> sigp2_pool;
static std::vector<uint32_t> sigp2_off; // offset into sigp2_pool, size CACHE_PRIMES + 1

static void sieve_primes(u64 limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    for (u64 i = 2; i * i <= limit; ++i) {
        if (!is_comp[i]) {
            for (u64 j = i * i; j <= limit; j += i) is_comp[j] = 1;
        }
    }
    primes.clear();
    for (u64 i = 3; i <= limit; i += 2) {
        if (!is_comp[i]) primes.push_back(i);
    }
}

static void build_sigp2_cache() {
    size_t n = std::min(primes.size(), CACHE_PRIMES);
    sigp2_off.assign(n + 1, 0);
    sigp2_pool.clear();
    sigp2_pool.reserve(n * 3);
    for (size_t i = 0; i < n; ++i) {
        sigp2_off[i] = (uint32_t)sigp2_pool.size();
        u64 p = primes[i];
        u64 val = p * p + p + 1;
        u64 buf[32];
        int cnt = 0;
        // Trial divide by 3 (only small prime <= 3 that can divide p^2+p+1)
        if (val % 3 == 0) {
            buf[cnt++] = 3;
            while (val % 3 == 0) val /= 3;
        }
        // Any prime factor q > 3 of p^2+p+1 is 1 mod 3
        if (val > 1) factor64(val, buf, cnt);
        std::sort(buf, buf + cnt);
        cnt = (int)(std::unique(buf, buf + cnt) - buf);
        for (int k = 0; k < cnt; ++k) {
            if (buf[k] > p) sigp2_pool.push_back(buf[k]);
        }
    }
    sigp2_off[n] = (uint32_t)sigp2_pool.size();
}

struct SearchConfig {
    u64 X = 1000000;
    bool mode_all_dp = false;
    int threads = 3;
};

struct Hit {
    u64 s;
    u128 m;
    u128 sigma_m;
    u128 d;
    u128 r;
    u128 w;
    bool is_descartes;
    bool is_w_composite;
    bool is_coprime;
};

static std::mutex hit_mtx;
static std::vector<Hit> hits;
static std::atomic<u64> total_nodes{0};
static std::atomic<u64> total_completions_tested{0};
static std::atomic<u64> max_prime_recursed{0};

static inline void primorial_ceiling(size_t start_idx, u64 B, u128& Q_num, u128& Q_den, int& count) {
    Q_num = 1;
    Q_den = 1;
    count = 0;
    u64 prod = 1;
    size_t n = primes.size();
    bool stopped = false;
    for (size_t i = start_idx; i < n; ++i) {
        u64 q = primes[i];
        if (q > B / prod) {
            stopped = true;
            break;
        }
        prod *= q;
        Q_num *= q;
        Q_den *= (q - 1);
        ++count;
    }
    if (!stopped) {
        std::cerr << "FATAL: prime table exhausted in primorial_ceiling! start_idx=" << start_idx << " B=" << B << "\n";
        std::abort();
    }
}

static inline void get_lower_bound(bool mode_all_dp, u64 p1, bool has3, bool has5, u64& L_num, u64& L_den) {
    if (mode_all_dp) {
        if (p1 == 0) {
            L_num = 5; L_den = 3;
        } else if (has3 && has5) {
            L_num = 9; L_den = 5;
        } else {
            L_num = 2 * p1 - 1; L_den = p1;
        }
    } else {
        u64 w_min = 9;
        if (has3 && has5) w_min = 49;
        else if (has3) w_min = 25;
        else if (p1 >= 7) {
            u64 cand = 2 * p1 - 1;
            while (is_prime64(cand)) cand += 4;
            w_min = std::max(w_min, cand);
        }
        L_num = w_min;
        L_den = (w_min + 1) / 2;
    }
}

static void check_candidate_completion(
    u64 s0, u128 A, u128 sigA, u64 p, u64 X, bool mode_all_dp, u64& local_comp
) {
    if (p > X / s0) return;
    if (!is_prime64(p)) return;
    ++local_comp;

    u64 s_cur = s0;
    u128 m_cur = A;
    u128 p2 = (u128)p * p;
    u128 sig_p_pow = 1;
    u128 p_pow = 1;

    while (p <= X / s_cur) {
        s_cur *= p;
        m_cur *= p2;
        p_pow *= p;
        sig_p_pow += p_pow;
        p_pow *= p;
        sig_p_pow += p_pow;

        u128 sig_m = sigA * sig_p_pow;
        u128 two_m = m_cur * 2;
        if (sig_m >= two_m) break;

        u128 d = two_m - sig_m;
        if (m_cur % d == 0) {
            u128 r = m_cur / d;
            u128 w = 2 * r - 1;
            bool w_comp = (w > 1) && !is_prime128(w);
            bool cop = (gcd128(m_cur, w) == 1);
            bool desc = w_comp && cop && ((w % 2) == 1);
            if (mode_all_dp || desc) {
                std::lock_guard<std::mutex> lk(hit_mtx);
                hits.push_back(Hit{s_cur, m_cur, sig_m, d, r, w, desc, w_comp, cop});
            }
        }
    }
}

static void test_one_prime_completions(
    u64 s0, u128 A, u128 sigA, size_t next_idx, u64 B,
    u64 L_num, u64 L_den,
    const u64* sig_primes, int sp_cnt,
    const SearchConfig& cfg, u64& local_comp
) {
    if (next_idx >= primes.size() || primes[next_idx] > B) return;
    u64 p_next = primes[next_idx];
    if (sigA * (u128)p_next * L_den <= A * (u128)(p_next - 1) * L_num) return;

    u128 D0 = 2 * A - sigA;
    u64 p_max = B;
    if (sigA * L_den < A * L_num) {
        u128 denom = A * L_num - sigA * L_den;
        u128 numer = A * L_num;
        u128 bound = (numer - 1) / denom;
        if (bound < p_max) p_max = (u64)bound;
    }
    u128 p_min_128 = sigA / D0 + 1;
    if (p_min_128 > (u128)p_max) return;
    u64 p_min = std::max(p_next, (u64)p_min_128);

    // Candidate Set 2: unique odd integer in (2A/D0 - 1, 2A/D0 + 1/2)
    u128 q_approx = (2 * A) / D0;
    u64 cands2[3] = {0, 0, 0};
    int nc2 = 0;
    for (int delta = -1; delta <= 1; ++delta) {
        if (delta == -1 && q_approx == 0) continue;
        u128 cand = (delta < 0) ? (q_approx - 1) : (q_approx + (u64)delta);
        if (cand >= (u128)p_min && cand <= (u128)p_max && (cand & 1)) {
            u64 c = (u64)cand;
            check_candidate_completion(s0, A, sigA, c, cfg.X, cfg.mode_all_dp, local_comp);
            cands2[nc2++] = c;
        }
    }

    // Candidate Set 1: prime divisors of sigA in [p_min, p_max]
    for (int idx = 0; idx < sp_cnt; ++idx) {
        u64 p = sig_primes[idx];
        if (p < p_min || p > p_max) continue;
        bool dup = false;
        for (int j = 0; j < nc2; ++j) if (cands2[j] == p) dup = true;
        if (!dup) {
            check_candidate_completion(s0, A, sigA, p, cfg.X, cfg.mode_all_dp, local_comp);
        }
    }
}

static constexpr int MAX_SP = 256;

static void dfs(
    u64 s0,
    u128 A,
    u128 sigA,
    size_t next_idx,
    u64 p1,
    bool has3,
    bool has5,
    const u64* sig_primes,
    int sp_cnt,
    const SearchConfig& cfg,
    u64& local_nodes,
    u64& local_comp,
    u64& local_max_p
) {
    ++local_nodes;
    u64 B = cfg.X / s0;
    if (next_idx >= primes.size() || primes[next_idx] > B) return;

    u64 L_num, L_den;
    get_lower_bound(cfg.mode_all_dp, p1, has3, has5, L_num, L_den);

    // 1. Exact Primorial Abundancy Ceiling
    u128 Q_num, Q_den;
    int max_rem = 0;
    primorial_ceiling(next_idx, B, Q_num, Q_den, max_rem);
    if (max_rem == 0) return;
    if (sigA * Q_num * L_den <= A * Q_den * L_num) return;

    // 2. Test 1-prime completions via Unique-Odd-Completion Lemma
    test_one_prime_completions(s0, A, sigA, next_idx, B, L_num, L_den, sig_primes, sp_cnt, cfg, local_comp);

    // 3. Recurse to add another prime p_i (need at least 2 more primes!)
    if (max_rem < 2) return;

    u128 D0 = 2 * A - sigA;
    u128 p_min_128 = sigA / D0 + 1;
    if (p_min_128 > (u128)B) return;
    u64 p_min = (u64)p_min_128;

    size_t start_i = next_idx;
    if (primes[start_i] < p_min) {
        auto it = std::lower_bound(primes.begin() + start_i, primes.end(), p_min);
        start_i = (size_t)(it - primes.begin());
    }

    size_t n_primes = primes.size();
    u64 next_sp[MAX_SP];
    u64 new_pf[64];

    for (size_t i = start_i; i + 1 < n_primes; ++i) {
        u64 p = primes[i];
        u64 p_after = primes[i + 1];
        if (p > B / p_after) break;

        u128 Qn_i, Qd_i;
        int rem_i = 0;
        primorial_ceiling(i, B, Qn_i, Qd_i, rem_i);
        if (rem_i < 2) break;
        if (sigA * Qn_i * L_den <= A * Qd_i * L_num) break;

        if (p > local_max_p) local_max_p = p;

        u64 s_new = s0;
        u128 A_new = A;
        u128 p2 = (u128)p * p;
        u128 sig_p = 1;
        u128 p_pow = 1;
        u64 max_s_for_recurse = cfg.X / p_after;
        int exp_a = 0;

        while (p <= max_s_for_recurse / s_new) {
            ++exp_a;
            s_new *= p;
            A_new *= p2;
            p_pow *= p;
            sig_p += p_pow;
            p_pow *= p;
            sig_p += p_pow;

            u128 sigA_new = sigA * sig_p;
            if (sigA_new >= 2 * A_new) break;

            u64 next_p1 = (p1 == 0) ? p : p1;
            bool next_has3 = has3 || (p == 3);
            bool next_has5 = has5 || (p == 5);

            u64 B_new = cfg.X / s_new;
            // Fast non-abundant feasibility check BEFORE factoring sig_p!
            // Any descendant has at least one prime q <= B_new, and we need I(A_new * q^2) < 2 => q > sigA_new / D0_new.
            u128 D0_new = 2 * A_new - sigA_new;
            if (sigA_new / D0_new >= (u128)B_new) continue;

            u64 Ln2, Ld2;
            get_lower_bound(cfg.mode_all_dp, next_p1, next_has3, next_has5, Ln2, Ld2);
            u128 Qn2, Qd2;
            int rem2 = 0;
            primorial_ceiling(i + 1, B_new, Qn2, Qd2, rem2);
            if (rem2 == 0) continue;
            if (sigA_new * Qn2 * Ld2 <= A_new * Qd2 * Ln2) continue;

            // If rem2 == 1, we ONLY test 1-prime completions: check p_min <= p_max BEFORE factoring sig_p!
            if (rem2 == 1 && sigA_new * Ld2 < A_new * Ln2) {
                u128 denom = A_new * Ln2 - sigA_new * Ld2;
                u128 numer = A_new * Ln2;
                u128 bound = (numer - 1) / denom;
                if (sigA_new / D0_new + 1 > bound) continue;
            }

            // Build next_sp on stack (zero heap alloc!)
            int nsp = 0;
            for (int k = 0; k < sp_cnt; ++k) {
                u64 q = sig_primes[k];
                if (q > p && q <= B_new) {
                    if (nsp >= MAX_SP) { std::cerr << "FATAL: MAX_SP exceeded\n"; std::abort(); }
                    next_sp[nsp++] = q;
                }
            }
            if (exp_a == 1 && i < sigp2_off.size() - 1) {
                uint32_t beg = sigp2_off[i];
                uint32_t end = sigp2_off[i + 1];
                for (uint32_t k = beg; k < end; ++k) {
                    u64 q = sigp2_pool[k];
                    if (q <= B_new) {
                        if (nsp >= MAX_SP) { std::cerr << "FATAL: MAX_SP exceeded\n"; std::abort(); }
                        next_sp[nsp++] = q;
                    }
                }
            } else {
                int npf = 0;
                factor128_buf(sig_p, new_pf, npf, B_new);
                for (int k = 0; k < npf; ++k) {
                    u64 q = new_pf[k];
                    if (q > p && q <= B_new) {
                        if (nsp >= MAX_SP) { std::cerr << "FATAL: MAX_SP exceeded\n"; std::abort(); }
                        next_sp[nsp++] = q;
                    }
                }
            }
            std::sort(next_sp, next_sp + nsp);
            nsp = (int)(std::unique(next_sp, next_sp + nsp) - next_sp);

            if (rem2 == 1) {
                ++local_nodes;
                test_one_prime_completions(s_new, A_new, sigA_new, i + 1, B_new, Ln2, Ld2, next_sp, nsp, cfg, local_comp);
            } else {
                dfs(s_new, A_new, sigA_new, i + 1, next_p1, next_has3, next_has5, next_sp, nsp, cfg, local_nodes, local_comp, local_max_p);
            }
        }
    }
}

struct Task {
    u64 s0;
    u128 A;
    u128 sigA;
    size_t next_idx;
    u64 p1;
    bool has3;
    bool has5;
    std::vector<u64> sig_primes;
};

static std::vector<u64> merge_sp(const std::vector<u64>& base, u128 sig_p, u64 p, u64 B_new) {
    std::vector<u64> out;
    for (u64 q : base) if (q > p && q <= B_new) out.push_back(q);
    u64 buf[64];
    int cnt = 0;
    factor128_buf(sig_p, buf, cnt, B_new);
    for (int k = 0; k < cnt; ++k) if (buf[k] > p && buf[k] <= B_new) out.push_back(buf[k]);
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

int main(int argc, char** argv) {
    SearchConfig cfg;
    if (argc >= 2) cfg.X = std::stoull(argv[1]);
    if (argc >= 3) cfg.mode_all_dp = (std::string(argv[2]) == "all");
    if (argc >= 4) cfg.threads = std::min(3, std::max(1, std::stoi(argv[3])));

    auto t0 = std::chrono::steady_clock::now();

    u64 sq = 1;
    while (sq * sq <= cfg.X) ++sq;
    // Cap sieve_lim cleanly; primorial_ceiling has a hard runtime abort() if ever insufficient!
    u64 sieve_lim = std::max<u64>(200000, std::min<u64>(sq + 100000, 12000000));
    sieve_primes(sieve_lim);
    build_sigp2_cache();

    auto t_prep = std::chrono::steady_clock::now();

    std::vector<Task> tasks;
    u64 L0_num, L0_den;
    get_lower_bound(cfg.mode_all_dp, 0, false, false, L0_num, L0_den);

    u64 prep_comp = 0;
    test_one_prime_completions(1, 1, 1, 0, cfg.X, L0_num, L0_den, nullptr, 0, cfg, prep_comp);

    // Split top levels cleanly so all 3 threads stay balanced even at X = 10^16
    for (size_t i = 0; i + 1 < primes.size(); ++i) {
        u64 p = primes[i];
        u64 p_after = primes[i + 1];
        if (p > cfg.X / p_after) break;

        u128 Qn, Qd;
        int rem = 0;
        primorial_ceiling(i, cfg.X, Qn, Qd, rem);
        if (rem < 2) break;
        if (Qn * L0_den <= Qd * L0_num) break;

        u64 s1 = 1;
        u128 A1 = 1;
        u128 p2 = (u128)p * p;
        u128 sig_p = 1;
        u128 p_pow = 1;
        u64 max_s1 = cfg.X / p_after;

        while (p <= max_s1 / s1) {
            s1 *= p;
            A1 *= p2;
            p_pow *= p;
            sig_p += p_pow;
            p_pow *= p;
            sig_p += p_pow;
            if (sig_p >= 2 * A1) break;

            u64 B1 = cfg.X / s1;
            std::vector<u64> sp1 = merge_sp({}, sig_p, p, B1);

            if (p == 3 && s1 <= 81) {
                u64 L1_num, L1_den;
                get_lower_bound(cfg.mode_all_dp, 3, true, false, L1_num, L1_den);
                test_one_prime_completions(s1, A1, sig_p, i + 1, B1, L1_num, L1_den, sp1.data(), (int)sp1.size(), cfg, prep_comp);

                for (size_t j = i + 1; j + 1 < primes.size(); ++j) {
                    u64 p2_pr = primes[j];
                    u64 p2_after = primes[j + 1];
                    if (p2_pr > B1 / p2_after) break;
                    u128 Qn2, Qd2;
                    int rem2 = 0;
                    primorial_ceiling(j, B1, Qn2, Qd2, rem2);
                    if (rem2 < 2) break;
                    if (sig_p * Qn2 * L1_den <= A1 * Qd2 * L1_num) break;

                    u64 s2 = s1;
                    u128 A2 = A1;
                    u128 p2_sq = (u128)p2_pr * p2_pr;
                    u128 sig_p2 = 1;
                    u128 p2_pow = 1;
                    u64 max_s2 = cfg.X / p2_after;
                    while (p2_pr <= max_s2 / s2) {
                        s2 *= p2_pr;
                        A2 *= p2_sq;
                        p2_pow *= p2_pr;
                        sig_p2 += p2_pow;
                        p2_pow *= p2_pr;
                        sig_p2 += p2_pow;
                        u128 sigA2 = sig_p * sig_p2;
                        if (sigA2 >= 2 * A2) break;
                        u64 B2 = cfg.X / s2;
                        std::vector<u64> sp2 = merge_sp(sp1, sig_p2, p2_pr, B2);

                        // Split heaviest depth-2 branches into depth-3 tasks for fine 3-thread load balance!
                        if (s2 <= (cfg.mode_all_dp ? 21ULL : 75ULL)) {
                            u64 L2_num, L2_den;
                            get_lower_bound(cfg.mode_all_dp, 3, true, (p2_pr == 5), L2_num, L2_den);
                            test_one_prime_completions(s2, A2, sigA2, j + 1, B2, L2_num, L2_den, sp2.data(), (int)sp2.size(), cfg, prep_comp);
                            for (size_t k = j + 1; k + 1 < primes.size(); ++k) {
                                u64 p3_pr = primes[k];
                                u64 p3_after = primes[k + 1];
                                if (p3_pr > B2 / p3_after) break;
                                u128 Qn3, Qd3;
                                int rem3 = 0;
                                primorial_ceiling(k, B2, Qn3, Qd3, rem3);
                                if (rem3 < 2) break;
                                if (sigA2 * Qn3 * L2_den <= A2 * Qd3 * L2_num) break;

                                u64 s3 = s2;
                                u128 A3 = A2;
                                u128 p3_sq = (u128)p3_pr * p3_pr;
                                u128 sig_p3 = 1;
                                u128 p3_pow = 1;
                                u64 max_s3 = cfg.X / p3_after;
                                while (p3_pr <= max_s3 / s3) {
                                    s3 *= p3_pr;
                                    A3 *= p3_sq;
                                    p3_pow *= p3_pr;
                                    sig_p3 += p3_pow;
                                    p3_pow *= p3_pr;
                                    sig_p3 += p3_pow;
                                    u128 sigA3 = sigA2 * sig_p3;
                                    if (sigA3 >= 2 * A3) break;
                                    u64 B3 = cfg.X / s3;
                                    std::vector<u64> sp3 = merge_sp(sp2, sig_p3, p3_pr, B3);
                                    tasks.push_back(Task{s3, A3, sigA3, k + 1, 3, true, (p2_pr == 5), std::move(sp3)});
                                }
                            }
                        } else {
                            tasks.push_back(Task{s2, A2, sigA2, j + 1, 3, true, (p2_pr == 5), std::move(sp2)});
                        }
                    }
                }
            } else {
                tasks.push_back(Task{s1, A1, sig_p, i + 1, p, (p == 3), (p == 5), std::move(sp1)});
            }
        }
    }

    total_completions_tested.fetch_add(prep_comp, std::memory_order_relaxed);

    std::atomic<size_t> next_task{0};
    auto worker = [&]() {
        u64 ln = 0, lc = 0, lmp = 0;
        while (true) {
            size_t idx = next_task.fetch_add(1, std::memory_order_relaxed);
            if (idx >= tasks.size()) break;
            const auto& t = tasks[idx];
            dfs(t.s0, t.A, t.sigA, t.next_idx, t.p1, t.has3, t.has5,
                t.sig_primes.data(), (int)t.sig_primes.size(), cfg, ln, lc, lmp);
        }
        total_nodes.fetch_add(ln, std::memory_order_relaxed);
        total_completions_tested.fetch_add(lc, std::memory_order_relaxed);
        u64 cur = max_prime_recursed.load(std::memory_order_relaxed);
        while (lmp > cur && !max_prime_recursed.compare_exchange_weak(cur, lmp)) {}
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < cfg.threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    auto t1 = std::chrono::steady_clock::now();
    double prep_s = std::chrono::duration<double>(t_prep - t0).count();
    double total_s = std::chrono::duration<double>(t1 - t0).count();

    std::sort(hits.begin(), hits.end(), [](const Hit& a, const Hit& b) { return a.s < b.s; });

    std::cout << "V2 MODE=" << (cfg.mode_all_dp ? "ALL_ODD_DEFICIENT_PERFECT" : "DESCARTES_ONLY")
              << " X=" << cfg.X << " (m <= " << u128_to_str((u128)cfg.X * cfg.X) << ")"
              << " threads=" << cfg.threads
              << " tasks=" << tasks.size()
              << " nodes=" << total_nodes.load()
              << " completions_tested=" << total_completions_tested.load()
              << " max_p_rec=" << max_prime_recursed.load()
              << " hits=" << hits.size()
              << " prep=" << std::fixed << std::setprecision(3) << prep_s << "s"
              << " time=" << std::fixed << std::setprecision(4) << total_s << "s\n";

    for (const auto& h : hits) {
        std::cout << "  HIT: s=" << h.s
                  << " m=" << u128_to_str(h.m)
                  << " sigma(m)=" << u128_to_str(h.sigma_m)
                  << " d=" << u128_to_str(h.d)
                  << " r=" << u128_to_str(h.r)
                  << " w=" << u128_to_str(h.w)
                  << " w_comp=" << h.is_w_composite
                  << " coprime=" << h.is_coprime
                  << " descartes=" << h.is_descartes << "\n";
    }
    return 0;
}
