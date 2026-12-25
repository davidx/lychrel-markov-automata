#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <queue>
#include <string>
#include <thread>
#include <vector>

// Analyzes the exact outer-shell automaton G_k(b) for the reverse-and-add map T(n) = n + R(n).
//
// State space V: pairs (A, B) where
//   A in [b^(k-1), b^k - 1]  (leftmost k digits, no leading zero; size (b-1)*b^(k-1))
//   B in [0, b^k - 1]        (rightmost k digits; size b^k)
// Total states: N = (b - 1) * b^(2k - 1).
//
// For any integer n with length L >= 2k + 1 and outer k-digit blocks (A, B):
//   B' = (B + rev_k(A)) mod b^k
//   For middle carry c in {0, 1}:
//     S = A + rev_k(B) + c
//     A'(c) = (S < b^k) ? S : (S / b)
//
// Palindromic outer shells P_k: states with B == rev_k(A).
// A "universal outer-shell trap" is a subset of V disjoint from P_k from which NEITHER c=0 NOR c=1
// can ever reach P_k. Equivalently, states NOT backward-reachable from P_k under existential c in {0,1}.

struct Result {
    int base;
    int k;
    uint64_t total_states;
    uint64_t pal_states;
    uint64_t deterministic_states; // states where A'(0) == A'(1)
    uint64_t reachable_states;     // states that CAN reach P_k for some sequence of c in {0,1}
    uint64_t trap_states;          // total_states - reachable_states (universal Lychrel traps!)
    int max_dist;                  // longest shortest-path to P_k among reachable states
    double elapsed_ms;
    std::string example_trap;
};

static uint64_t ipow(uint64_t b, int e) {
    uint64_t r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

static std::string format_digits(uint64_t val, int b, int k) {
    const char* digits = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    std::string s(k, '0');
    for (int i = k - 1; i >= 0; --i) {
        s[i] = digits[val % b];
        val /= b;
    }
    return s;
}

// Memory-efficient iterative fixed-point reachability using 2 bits/state (visited + frontier)
// when N is large, avoiding storing reverse edges (~16 bytes/state) so b=10, k=5 (9e9 states) fits in ~2.2 GB!
Result analyze_outer_shell(int b, int k) {
    auto t0 = std::chrono::steady_clock::now();
    uint64_t bk1 = ipow(b, k - 1);
    uint64_t bk = bk1 * b;
    uint64_t num_A = (b - 1) * bk1;
    uint64_t total = num_A * bk;

    // Precompute rev_k(x) for x in [0, b^k - 1]
    std::vector<uint32_t> rev(bk);
    for (uint64_t x = 0; x < bk; ++x) {
        uint64_t v = x, r = 0;
        for (int i = 0; i < k; ++i) {
            r = r * b + (v % b);
            v /= b;
        }
        rev[x] = static_cast<uint32_t>(r);
    }

    // Bitset of states known to be able to reach P_k: 1 bit per state
    uint64_t words = (total + 63) / 64;
    std::vector<uint64_t> can_reach(words, 0ULL);

    auto set_bit = [&](uint64_t idx) {
        can_reach[idx >> 6] |= (1ULL << (idx & 63));
    };
    auto get_bit = [&](uint64_t idx) -> bool {
        return (can_reach[idx >> 6] >> (idx & 63)) & 1ULL;
    };

    uint64_t pal_count = 0;
    for (uint64_t a_off = 0; a_off < num_A; ++a_off) {
        uint64_t A = bk1 + a_off;
        uint64_t B = rev[A];
        uint64_t idx = a_off * bk + B;
        set_bit(idx);
        ++pal_count;
    }

    uint64_t reachable = pal_count;
    uint64_t det_count = 0;

    // If total <= 200,000,000, build explicit reverse CSR graph for exact O(N) BFS;
    // otherwise use streaming forward relaxation passes (tiny memory footprint, cache-friendly!).
    int max_dist = 0;
    if (total <= 150000000ULL) {
        // Count in-degrees in reverse graph (= out-edges in forward graph, 1 or 2 per state)
        std::vector<uint32_t> head(total + 1, 0);
        for (uint64_t a_off = 0; a_off < num_A; ++a_off) {
            uint64_t A = bk1 + a_off;
            uint64_t revA = rev[A];
            for (uint64_t B = 0; B < bk; ++B) {
                uint64_t Bp = B + revA;
                if (Bp >= bk) Bp -= bk;
                uint64_t S0 = A + rev[B];
                uint64_t A0 = (S0 < bk) ? S0 : (S0 / b);
                uint64_t S1 = S0 + 1;
                uint64_t A1 = (S1 < bk) ? S1 : (S1 / b);
                uint64_t v0 = (A0 - bk1) * bk + Bp;
                head[v0 + 1]++;
                if (A1 != A0) {
                    uint64_t v1 = (A1 - bk1) * bk + Bp;
                    head[v1 + 1]++;
                } else {
                    det_count++;
                }
            }
        }
        for (uint64_t i = 0; i < total; ++i) head[i + 1] += head[i];
        std::vector<uint32_t> cursor = head;
        std::vector<uint32_t> rev_edges(head[total]);

        for (uint64_t a_off = 0; a_off < num_A; ++a_off) {
            uint64_t A = bk1 + a_off;
            uint64_t revA = rev[A];
            for (uint64_t B = 0; B < bk; ++B) {
                uint32_t u = static_cast<uint32_t>(a_off * bk + B);
                uint64_t Bp = B + revA;
                if (Bp >= bk) Bp -= bk;
                uint64_t S0 = A + rev[B];
                uint64_t A0 = (S0 < bk) ? S0 : (S0 / b);
                uint64_t S1 = S0 + 1;
                uint64_t A1 = (S1 < bk) ? S1 : (S1 / b);
                uint64_t v0 = (A0 - bk1) * bk + Bp;
                rev_edges[cursor[v0]++] = u;
                if (A1 != A0) {
                    uint64_t v1 = (A1 - bk1) * bk + Bp;
                    rev_edges[cursor[v1]++] = u;
                }
            }
        }

        std::vector<uint32_t> q;
        q.reserve(total);
        for (uint64_t a_off = 0; a_off < num_A; ++a_off) {
            uint64_t A = bk1 + a_off;
            uint64_t B = rev[A];
            q.push_back(static_cast<uint32_t>(a_off * bk + B));
        }

        size_t q_head = 0;
        int dist = 0;
        while (q_head < q.size()) {
            size_t level_end = q.size();
            bool added_any = false;
            while (q_head < level_end) {
                uint32_t v = q[q_head++];
                for (uint32_t e = head[v]; e < head[v + 1]; ++e) {
                    uint32_t u = rev_edges[e];
                    if (!get_bit(u)) {
                        set_bit(u);
                        q.push_back(u);
                        reachable++;
                        added_any = true;
                    }
                }
            }
            if (added_any) dist++;
        }
        max_dist = dist;
    } else {
        // Exact multi-threaded synchronous BFS via double-buffered bitsets (2 bits/state = 2.25 GB for b=10, k=5).
        // Partitioning a_off in multiples of 64 guarantees disjoint 64-bit words per thread (zero locks/atomics)
        // AND computes the exact worst-case shortest-path distance max_dist!
        std::vector<uint64_t> next_reach = can_reach;
        unsigned nth = std::max(1u, std::thread::hardware_concurrency());
        uint64_t total_blocks = (num_A + 63) / 64;

        auto get_cur = [&](uint64_t idx) -> bool {
            return (can_reach[idx >> 6] >> (idx & 63)) & 1ULL;
        };

        int dist = 0;
        while (true) {
            std::vector<uint64_t> thr_marked(nth, 0), thr_det(nth, 0);
            std::vector<std::thread> pool;
            pool.reserve(nth);
            for (unsigned tid = 0; tid < nth; ++tid) {
                uint64_t b_lo = (total_blocks * tid) / nth;
                uint64_t b_hi = (total_blocks * (tid + 1)) / nth;
                uint64_t a_lo = b_lo * 64;
                uint64_t a_hi = std::min(num_A, b_hi * 64);
                pool.emplace_back([&, tid, a_lo, a_hi]() {
                    uint64_t local_marked = 0, local_det = 0;
                    for (uint64_t a_off = a_lo; a_off < a_hi; ++a_off) {
                        uint64_t A = bk1 + a_off;
                        uint64_t revA = rev[A];
                        uint64_t row_offset = a_off * bk;
                        for (uint64_t B = 0; B < bk; ++B) {
                            uint64_t u = row_offset + B;
                            uint64_t S0 = A + rev[B];
                            uint64_t A0 = (S0 < bk) ? S0 : (S0 / b);
                            uint64_t S1 = S0 + 1;
                            uint64_t A1 = (S1 < bk) ? S1 : (S1 / b);
                            if (dist == 0 && A0 == A1) local_det++;
                            if (get_cur(u)) continue;
                            uint64_t Bp = B + revA;
                            if (Bp >= bk) Bp -= bk;
                            uint64_t v0 = (A0 - bk1) * bk + Bp;
                            bool hit = get_cur(v0);
                            if (!hit && A1 != A0) {
                                uint64_t v1 = (A1 - bk1) * bk + Bp;
                                hit = get_cur(v1);
                            }
                            if (hit) {
                                next_reach[u >> 6] |= (1ULL << (u & 63));
                                local_marked++;
                            }
                        }
                    }
                    thr_marked[tid] = local_marked;
                    thr_det[tid] = local_det;
                });
            }
            for (auto& th : pool) th.join();

            uint64_t newly_marked = 0;
            if (dist == 0) {
                uint64_t dc = 0;
                for (unsigned tid = 0; tid < nth; ++tid) dc += thr_det[tid];
                det_count = dc;
            }
            for (unsigned tid = 0; tid < nth; ++tid) newly_marked += thr_marked[tid];
            if (newly_marked == 0) break;
            reachable += newly_marked;
            dist++;
            // Parallel copy next_reach -> can_reach for next BFS layer
            std::vector<std::thread> cpool;
            cpool.reserve(nth);
            for (unsigned tid = 0; tid < nth; ++tid) {
                uint64_t w_lo = (words * tid) / nth;
                uint64_t w_hi = (words * (tid + 1)) / nth;
                cpool.emplace_back([&, w_lo, w_hi]() {
                    for (uint64_t w = w_lo; w < w_hi; ++w) can_reach[w] = next_reach[w];
                });
            }
            for (auto& th : cpool) th.join();
        }
        max_dist = dist;
    }

    std::string example_trap = "-";
    if (reachable < total) {
        for (uint64_t u = 0; u < total; ++u) {
            if (!get_bit(u)) {
                uint64_t a_off = u / bk;
                uint64_t B = u % bk;
                uint64_t A = bk1 + a_off;
                example_trap = format_digits(A, b, k) + "..." + format_digits(B, b, k);
                break;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return {b, k, total, pal_count, det_count, reachable, total - reachable, max_dist, ms, example_trap};
}

int main(int argc, char** argv) {
    bool run_big_b10_k5 = (argc > 1 && std::string(argv[1]) == "--b10-k5");

    std::cout << std::left
              << std::setw(6) << "Base"
              << std::setw(4) << "k"
              << std::setw(14) << "States"
              << std::setw(10) << "Det(%)"
              << std::setw(14) << "Reachable"
              << std::setw(12) << "Traps"
              << std::setw(10) << "MaxSteps"
              << std::setw(10) << "Time(ms)"
              << "Example Trap\n";
    std::cout << std::string(92, '-') << "\n";

    auto print_row = [](const Result& r) {
        double det_pct = 100.0 * static_cast<double>(r.deterministic_states) / static_cast<double>(r.total_states);
        std::cout << std::left
                  << std::setw(6) << r.base
                  << std::setw(4) << r.k
                  << std::setw(14) << r.total_states
                  << std::setw(10) << std::fixed << std::setprecision(2) << det_pct
                  << std::setw(14) << r.reachable_states
                  << std::setw(12) << r.trap_states
                  << std::setw(10) << r.max_dist
                  << std::setw(10) << std::fixed << std::setprecision(1) << r.elapsed_ms
                  << r.example_trap << "\n";
    };

    bool only_b10_k5 = (argc > 1 && std::string(argv[1]) == "--only-b10-k5");
    int single_b = 0, single_k = 0;
    if (argc > 3 && std::string(argv[1]) == "--only-b-k") {
        single_b = std::atoi(argv[2]);
        single_k = std::atoi(argv[3]);
    }
    if (single_b >= 2 && single_k >= 1) {
        Result r = analyze_outer_shell(single_b, single_k);
        print_row(r);
        return 0;
    }
    if (!only_b10_k5) {
        for (int b = 2; b <= 16; ++b) {
            for (int k = 1; k <= 8; ++k) {
                uint64_t bk1 = ipow(b, k - 1);
                // Stop before exceeding ~120M states in the quick multi-base sweep
                if (static_cast<uint64_t>(b - 1) > 120000000ULL / (bk1 * bk1 * b)) break;
                Result r = analyze_outer_shell(b, k);
                print_row(r);
            }
        }
    }

    if (run_big_b10_k5 || only_b10_k5) {
        std::cout << "\nRunning exact b=10, k=5 (9,000,000,000 states, multi-threaded exact BFS)...\n" << std::flush;
        Result r = analyze_outer_shell(10, 5);
        print_row(r);
    }

    return 0;
}
