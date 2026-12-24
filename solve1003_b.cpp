// Solver B (Independent) for Erdos Problem #1003 (phi(n) = phi(n+1)):
// Independent architecture from Solver A:
//   - Base-3 smooth-exponent Fermat check: 3^{phi(O)} == 1 (mod M) (valid unconditionally since 3 | T => gcd(3, M) = 1).
//   - Reverse prime-order recursion (largest prime outer loop -> smallest prime inner loop).
//   - Disjoint forbidden-prime pre-sieve using primes in (4000, 12000] (no overlap with Solver A's <= 4000).
//   - Outputs JSON summary with exact candidate counts and every candidate passing 3^{phi(O)} == 1 (mod M).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <chrono>
#include <thread>
#include <atomic>
#include <mutex>
#include <fstream>

extern "C" {
typedef struct { int _mp_alloc; int _mp_size; unsigned long *_mp_d; } __mpz_struct;
typedef __mpz_struct mpz_t[1];
typedef __mpz_struct *mpz_ptr;
typedef const __mpz_struct *mpz_srcptr;
void __gmpz_init(mpz_ptr);
void __gmpz_init_set(mpz_ptr, mpz_srcptr);
void __gmpz_init_set_ui(mpz_ptr, unsigned long);
void __gmpz_clear(mpz_ptr);
void __gmpz_set_ui(mpz_ptr, unsigned long);
void __gmpz_add_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_sub_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_mul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_powm_ui(mpz_ptr, mpz_srcptr, unsigned long, mpz_srcptr);
void __gmpz_tdiv_q_2exp(mpz_ptr, mpz_srcptr, unsigned long);
unsigned long __gmpz_scan1(mpz_srcptr, unsigned long);
void __gmpz_divexact_ui(mpz_ptr, mpz_srcptr, unsigned long);
int  __gmpz_divisible_ui_p(mpz_srcptr, unsigned long);
int  __gmpz_cmp(mpz_srcptr, mpz_srcptr);
int  __gmpz_cmp_ui(mpz_srcptr, unsigned long);
char* __gmpz_get_str(char*, int, mpz_srcptr);
}

static std::vector<uint32_t> PRIMES;
static void sieve(uint32_t lim) {
    std::vector<uint8_t> comp(lim + 1, 0);
    for (uint64_t i = 2; i * i <= lim; ++i)
        if (!comp[i]) for (uint64_t j = i * i; j <= lim; j += i) comp[j] = 1;
    for (uint32_t i = 2; i <= lim; ++i) if (!comp[i]) PRIMES.push_back(i);
}

static bool smooth_in(uint32_t n, const std::vector<uint32_t>& ps) {
    for (uint32_t p : ps) while (n % p == 0) n /= p;
    return n == 1;
}

static std::string to_dec(mpz_srcptr v) {
    char* s = __gmpz_get_str(nullptr, 10, v);
    std::string r(s); std::free(s); return r;
}

static bool base3_fermat(mpz_srcptr M, const std::vector<uint32_t>& ps, const std::vector<int>& es) {
    if (__gmpz_cmp_ui(M, 1) == 0) return true;
    mpz_t x; __gmpz_init_set_ui(x, 3);
    for (size_t i = 0; i < ps.size(); ++i) {
        uint32_t p = ps[i];
        int e = es[i];
        if (e <= 0) continue;
        uint64_t lim = (1ULL << 61) / p;
        while (e > 0) {
            uint64_t pk = 1;
            while (e > 0 && pk <= lim) { pk *= p; e--; }
            __gmpz_powm_ui(x, x, pk, M);
            if (__gmpz_cmp_ui(x, 1) == 0) { __gmpz_clear(x); return true; }
        }
    }
    bool ok = (__gmpz_cmp_ui(x, 1) == 0);
    __gmpz_clear(x);
    return ok;
}

struct RadResult {
    uint64_t rad;
    std::vector<uint32_t> ps;
    int exp10;
    uint64_t cands;
    uint64_t fermat_calls;
    double sec;
    std::vector<std::pair<std::string, int>> hits;
};

static RadResult run_rad(std::vector<uint32_t> rad_ps, int exp10, int nthreads) {
    auto t0 = std::chrono::steady_clock::now();
    // Reverse order of primes relative to Solver A!
    std::sort(rad_ps.rbegin(), rad_ps.rend());
    uint64_t T = 1, phiT = 1;
    for (uint32_t p : rad_ps) { T *= p; phiT *= (p - 1); }

    std::vector<uint32_t> phi_ps = {2};
    for (uint32_t p : rad_ps) phi_ps.push_back(p);
    uint64_t tmp = phiT;
    for (uint32_t sp : PRIMES) {
        if ((uint64_t)sp * sp > tmp) break;
        if (tmp % sp == 0) {
            if (std::find(phi_ps.begin(), phi_ps.end(), sp) == phi_ps.end()) phi_ps.push_back(sp);
            while (tmp % sp == 0) tmp /= sp;
        }
    }
    if (tmp > 1 && std::find(phi_ps.begin(), phi_ps.end(), (uint32_t)tmp) == phi_ps.end())
        phi_ps.push_back((uint32_t)tmp);
    std::sort(phi_ps.begin(), phi_ps.end());

    std::vector<uint32_t> strip_ps;
    for (uint32_t p : phi_ps)
        if (std::find(rad_ps.begin(), rad_ps.end(), p) == rad_ps.end()) strip_ps.push_back(p);

    // Disjoint forbidden primes in (4000, 12000]
    std::vector<uint32_t> fq;
    for (uint32_t q : PRIMES) {
        if (q <= 4000) continue;
        if (q > 12000) break;
        if (!smooth_in(q - 1, phi_ps)) {
            fq.push_back(q);
            if (fq.size() >= 128) break;
        }
    }

    std::vector<int> base_pe(phi_ps.size(), 0);
    tmp = phiT;
    for (size_t i = 0; i < phi_ps.size(); ++i)
        while (tmp % phi_ps[i] == 0) { tmp /= phi_ps[i]; base_pe[i]++; }
    std::vector<int> r2p(rad_ps.size());
    for (size_t i = 0; i < rad_ps.size(); ++i)
        r2p[i] = (int)(std::find(phi_ps.begin(), phi_ps.end(), rad_ps[i]) - phi_ps.begin());

    mpz_t limit; __gmpz_init_set_ui(limit, 1);
    for (int i = 0; i < exp10; ++i) __gmpz_mul_ui(limit, limit, 10);

    int max_a0 = 0;
    {
        mpz_t cur; __gmpz_init_set_ui(cur, 1);
        for (size_t i = 1; i < rad_ps.size(); ++i) __gmpz_mul_ui(cur, cur, rad_ps[i]);
        while (true) {
            __gmpz_mul_ui(cur, cur, rad_ps[0]);
            if (__gmpz_cmp(cur, limit) > 0) break;
            max_a0++;
        }
        __gmpz_clear(cur);
    }

    std::atomic<int> next_a0{1};
    std::atomic<uint64_t> tot_cands{0}, tot_fc{0};
    std::mutex mtx;
    std::vector<std::pair<std::string, int>> hits;

    auto worker = [&]() {
        uint64_t lc = 0, lfc = 0;
        size_t k = rad_ps.size();
        std::vector<int> a(k, 1), pe(phi_ps.size(), 0);
        mpz_t M; __gmpz_init(M);
        size_t NF = fq.size();

        auto test_O = [&](mpz_srcptr O, const std::vector<uint32_t>& rem) {
            lc++;
            bool km = false, kp = false;
            for (size_t i = 0; i < NF; ++i) {
                uint32_t r = rem[i];
                if (r == 1) km = true;
                else if (r == fq[i] - 1) kp = true;
                if (km && kp) return;
            }
            for (size_t i = 0; i < phi_ps.size(); ++i) pe[i] = base_pe[i];
            for (size_t i = 0; i < k; ++i) pe[r2p[i]] += (a[i] - 1);
            for (int sgn : {-1, 1}) {
                if (sgn == -1 && km) continue;
                if (sgn == 1 && kp) continue;
                if (sgn == -1) __gmpz_sub_ui(M, O, 1);
                else __gmpz_add_ui(M, O, 1);
                unsigned long v2 = __gmpz_scan1(M, 0);
                __gmpz_tdiv_q_2exp(M, M, v2);
                for (uint32_t sp : strip_ps) {
                    if (sp == 2) continue;
                    while (__gmpz_divisible_ui_p(M, sp)) __gmpz_divexact_ui(M, M, sp);
                }
                lfc++;
                if (base3_fermat(M, phi_ps, pe)) {
                    std::lock_guard<std::mutex> lk(mtx);
                    hits.push_back({to_dec(O), sgn});
                }
            }
        };

        auto rec = [&](auto&& self, size_t idx, mpz_srcptr cur_O, const std::vector<uint32_t>& cur_rem) -> void {
            if (idx == k) { test_O(cur_O, cur_rem); return; }
            uint32_t p = rad_ps[idx];
            mpz_t val, chk; __gmpz_init_set(val, cur_O); __gmpz_init(chk);
            std::vector<uint32_t> rem = cur_rem;
            uint64_t rmin = 1;
            for (size_t j = idx + 1; j < k; ++j) rmin *= rad_ps[j];
            for (int e = 1; ; ++e) {
                __gmpz_mul_ui(val, val, p);
                __gmpz_mul_ui(chk, val, rmin);
                if (__gmpz_cmp(chk, limit) > 0) break;
                for (size_t i = 0; i < NF; ++i) rem[i] = (uint32_t)(((uint64_t)rem[i] * p) % fq[i]);
                a[idx] = e;
                self(self, idx + 1, val, rem);
            }
            __gmpz_clear(val); __gmpz_clear(chk);
        };

        while (true) {
            int a0 = next_a0.fetch_add(1);
            if (a0 > max_a0) break;
            a[0] = a0;
            mpz_t baseO; __gmpz_init_set_ui(baseO, 1);
            std::vector<uint32_t> brem(NF, 1);
            for (int i = 0; i < a0; ++i) {
                __gmpz_mul_ui(baseO, baseO, rad_ps[0]);
                for (size_t j = 0; j < NF; ++j) brem[j] = (uint32_t)(((uint64_t)brem[j] * rad_ps[0]) % fq[j]);
            }
            rec(rec, 1, baseO, brem);
            __gmpz_clear(baseO);
        }
        __gmpz_clear(M);
        tot_cands += lc; tot_fc += lfc;
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();
    __gmpz_clear(limit);
    auto t1 = std::chrono::steady_clock::now();
    std::sort(hits.begin(), hits.end(), [](const auto& a, const auto& b){
        if (a.first.size() != b.first.size()) return a.first.size() < b.first.size();
        if (a.first != b.first) return a.first < b.first;
        return a.second < b.second;
    });
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("SOLVER_B RAD=%llu limit=10^%d cands=%llu fc=%llu hits=%zu time=%.2fs\n",
                (unsigned long long)T, exp10, (unsigned long long)tot_cands.load(),
                (unsigned long long)tot_fc.load(), hits.size(), sec);
    std::fflush(stdout);
    std::sort(rad_ps.begin(), rad_ps.end());
    return {T, rad_ps, exp10, tot_cands.load(), tot_fc.load(), sec, std::move(hits)};
}

int main(int argc, char** argv) {
    sieve(15000);
    int exp3 = (argc > 1) ? std::atoi(argv[1]) : 200;
    int exp4 = (argc > 2) ? std::atoi(argv[2]) : 80;
    int nthreads = (argc > 3) ? std::atoi(argv[3]) : 4;
    const char* out_json = (argc > 4) ? argv[4] : "out_b.json";

    std::vector<RadResult> all;
    for (auto rad : std::vector<std::vector<uint32_t>>{{3,5,7},{3,5,11},{3,5,13},{3,5,17}})
        all.push_back(run_rad(rad, exp3, nthreads));
    for (auto rad : std::vector<std::vector<uint32_t>>{
        {3,7,11,13},{3,7,11,17},{3,7,11,19},{3,7,11,23},{3,7,13,17},{3,7,13,19}
    }) all.push_back(run_rad(rad, exp4, nthreads));

    std::ofstream f(out_json);
    f << "{\n  \"solver\": \"solver_b_base3_reverse_forb4k_12k\",\n  \"results\": [\n";
    for (size_t i = 0; i < all.size(); ++i) {
        const auto& r = all[i];
        f << "    {\"rad\": " << r.rad << ", \"exp10\": " << r.exp10
          << ", \"candidates\": " << r.cands << ", \"fermat_calls\": " << r.fermat_calls
          << ", \"elapsed_sec\": " << r.sec << ", \"hits\": [";
        for (size_t j = 0; j < r.hits.size(); ++j) {
            if (j) f << ", ";
            f << "[\"" << r.hits[j].first << "\", " << r.hits[j].second << "]";
        }
        f << "]}" << (i + 1 < all.size() ? ",\n" : "\n");
    }
    f << "  ]\n}\n";
    return 0;
}
