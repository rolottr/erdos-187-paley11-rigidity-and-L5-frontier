// Independent portable C++17 verifier for Erdos Problem #187:
// Verifies Paley-11 44-block 10-bit overlap uniqueness, all periodic & finite witnesses,
// and replays all 11 saved RUP/DRAT proof certificates from scratch.

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

int max_mono_ap_periodic(const string& bits, int d) {
    int P = (int)bits.size();
    vector<bool> vis(P, false);
    int best = 0;
    for (int st = 0; st < P; ++st) {
        if (vis[st]) continue;
        string cyc;
        int x = st;
        while (!vis[x]) {
            vis[x] = true;
            cyc.push_back(bits[x]);
            x = (x + d) % P;
        }
        bool all_same = true;
        for (char c : cyc) if (c != cyc[0]) { all_same = false; break; }
        if (all_same) return -1; // infinite
        string dbl = cyc + cyc;
        int cur = 1;
        for (size_t i = 1; i < dbl.size(); ++i) {
            if (dbl[i] == dbl[i - 1]) {
                cur++;
                if (cur > best) best = cur;
            } else {
                cur = 1;
            }
        }
        if (best == 0) best = 1;
    }
    return best;
}

void check_periodic(const string& label, const string& bits, const vector<pair<int, int>>& bounds) {
    for (auto [d, Lmax] : bounds) {
        int got = max_mono_ap_periodic(bits, d);
        if (got < 0 || got > Lmax) {
            cerr << "FAIL periodic " << label << " at d=" << d << " got=" << got << " > " << Lmax << endl;
            exit(1);
        }
    }
}

void check_finite(const string& label, const string& bits, const vector<pair<int, int>>& bounds) {
    int N = (int)bits.size();
    for (auto [d, Lmax] : bounds) {
        int k = Lmax + 1;
        for (int st = 0; st + (k - 1) * d < N; ++st) {
            char c0 = bits[st];
            bool mono = true;
            for (int i = 1; i < k; ++i)
                if (bits[st + i * d] != c0) { mono = false; break; }
            if (mono) {
                cerr << "FAIL finite " << label << " mono " << k << "-AP diff " << d << " at " << st + 1 << endl;
                exit(1);
            }
        }
    }
}

vector<pair<int, int>> make_L_bounds(int a, int b, int e) {
    vector<pair<int, int>> out;
    for (int d = 1; d <= e; ++d) {
        int lm = (d <= a) ? 2 : ((d <= b) ? 3 : 5);
        out.push_back({d, lm});
    }
    return out;
}

vector<vector<int>> build_cnf(int N, const vector<pair<int, int>>& bounds, bool sym_break) {
    vector<vector<int>> cls;
    if (sym_break) cls.push_back({1});
    for (auto [d, L] : bounds) {
        int k = L + 1;
        for (int st = 1; st <= N - (k - 1) * d; ++st) {
            vector<int> pos, neg;
            for (int i = 0; i < k; ++i) {
                pos.push_back(st + i * d);
                neg.push_back(-(st + i * d));
            }
            cls.push_back(pos);
            cls.push_back(neg);
        }
    }
    return cls;
}

bool verify_rup_file(const vector<vector<int>>& base_cls, const string& path, int max_var, int& add_steps) {
    vector<vector<int>> clauses;
    vector<bool> alive;
    map<vector<int>, vector<int>> id_map;
    // literal index: lit -> (lit > 0 ? 2*lit : 2*(-lit)+1)
    auto lidx = [](int lit) { return lit > 0 ? 2 * lit : 2 * (-lit) + 1; };
    vector<vector<int>> occ(2 * max_var + 4);
    vector<int> unit_cids;

    auto add_cl = [&](vector<int> cl) {
        sort(cl.begin(), cl.end());
        cl.erase(unique(cl.begin(), cl.end()), cl.end());
        int cid = (int)clauses.size();
        clauses.push_back(cl);
        alive.push_back(true);
        id_map[cl].push_back(cid);
        for (int lit : cl) occ[lidx(lit)].push_back(cid);
        if (cl.size() == 1) unit_cids.push_back(cid);
        return cid;
    };

    for (const auto& c : base_cls) add_cl(c);

    vector<int> val(max_var + 2, 0); // 0=unassigned, 1=true, -1=false
    vector<int> false_cnt;
    vector<int> touched_cids;
    vector<int> trail;

    auto is_rup = [&](const vector<int>& cl) -> bool {
        trail.clear();
        touched_cids.clear();
        bool conflict = false;

        auto assign_lit = [&](int lit) -> bool {
            int v = abs(lit);
            int s = lit > 0 ? 1 : -1;
            if (val[v] != 0) return val[v] == s;
            val[v] = s;
            trail.push_back(lit);
            return true;
        };

        for (int lit : cl) {
            if (!assign_lit(-lit)) { conflict = true; break; }
        }
        if (!conflict) {
            for (int cid : unit_cids) {
                if (!alive[cid]) continue;
                if (!assign_lit(clauses[cid][0])) { conflict = true; break; }
            }
        }
        if (false_cnt.size() < clauses.size()) false_cnt.resize(clauses.size(), 0);

        size_t head = 0;
        while (!conflict && head < trail.size()) {
            int lit = trail[head++];
            int neg_idx = lidx(-lit);
            for (int cid : occ[neg_idx]) {
                if (!alive[cid]) continue;
                if (false_cnt[cid] == 0) touched_cids.push_back(cid);
                false_cnt[cid]++;
                int sz = (int)clauses[cid].size();
                if (false_cnt[cid] == sz) {
                    conflict = true;
                    break;
                } else if (false_cnt[cid] == sz - 1) {
                    bool sat = false;
                    int ulit = 0;
                    for (int x : clauses[cid]) {
                        int v = abs(x), s = x > 0 ? 1 : -1;
                        if (val[v] == s) { sat = true; break; }
                        if (val[v] == 0) ulit = x;
                    }
                    if (!sat) {
                        if (ulit == 0 || !assign_lit(ulit)) { conflict = true; break; }
                    }
                }
            }
        }

        for (int lit : trail) val[abs(lit)] = 0;
        for (int cid : touched_cids) false_cnt[cid] = 0;
        return conflict;
    };

    ifstream fin(path);
    if (!fin) {
        cerr << "Cannot open proof file: " << path << endl;
        return false;
    }
    string line;
    add_steps = 0;
    bool derived_empty = false;
    while (getline(fin, line)) {
        istringstream iss(line);
        string tok;
        if (!(iss >> tok)) continue;
        if (tok == "d") {
            vector<int> cl;
            int x;
            while (iss >> x && x != 0) cl.push_back(x);
            sort(cl.begin(), cl.end());
            cl.erase(unique(cl.begin(), cl.end()), cl.end());
            auto it = id_map.find(cl);
            if (it != id_map.end() && !it->second.empty()) {
                int cid = it->second.back();
                it->second.pop_back();
                alive[cid] = false;
            }
        } else {
            vector<int> cl;
            int x = stoi(tok);
            while (x != 0) {
                cl.push_back(x);
                if (!(iss >> x)) break;
            }
            add_steps++;
            if (!is_rup(cl)) {
                cerr << "RUP FAIL in " << path << " at step " << add_steps << endl;
                return false;
            }
            if (cl.empty()) {
                derived_empty = true;
                break;
            }
            add_cl(cl);
        }
    }
    return derived_empty;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // 1. Verify Paley-11 44-block set and 10-bit overlap uniqueness
    set<int> qr11 = {1, 3, 4, 5, 9};
    map<array<int, 11>, pair<int, int>> P11;
    for (int s = 0; s < 11; ++s) {
        for (int sig = 0; sig < 2; ++sig) {
            for (int star = 0; star < 2; ++star) {
                array<int, 11> blk;
                for (int x = 0; x < 11; ++x) {
                    int r = ((x - s) % 11 + 11) % 11;
                    blk[x] = (r == 0) ? star : (sig ^ (qr11.count(r) ? 1 : 0));
                }
                assert(!P11.count(blk));
                P11[blk] = {s, sig};
            }
        }
    }
    assert(P11.size() == 44);
    int overlaps = 0;
    for (const auto& [A, mA] : P11) {
        for (const auto& [B, mB] : P11) {
            bool match = true;
            for (int i = 0; i < 10; ++i) if (A[i + 1] != B[i]) { match = false; break; }
            if (match) {
                assert(mB.first == (mA.first + 10) % 11 && mB.second == mA.second);
                overlaps++;
            }
        }
    }
    cout << "PASS Paley-11: 44 blocks, all " << overlaps << " 10-bit overlaps preserve (shift, sign) uniquely." << endl;

    // 2. Verify sharpness witnesses
    check_periodic("b=6 Paley-7", "1110100", {{1,3},{2,3},{3,3},{4,3},{5,3},{6,3},{10,3},{11,3}});
    assert(max_mono_ap_periodic("1110100", 7) == -1);
    check_periodic("a=1,b=4 min L(5)=6", "101010010101", {{1,2},{2,3},{3,3},{4,3},{5,6}});
    assert(max_mono_ap_periodic("101010010101", 5) == 6);
    check_periodic("b=5 P=6", "100011", {{1,3},{2,3},{3,3},{4,3},{5,3},{11,3}});
    cout << "PASS Sharpness witnesses: b=6 Paley-7 (P=7), a=1,b=4 min L(5)=6 (P=12), b=5 (P=6)." << endl;

    // 3. Replay all 11 RUP proof certificates
    int steps = 0;
    // 3a. Paley-11 exhaustion on [1..31]
    {
        auto cls = build_cnf(31, {{1,3},{2,3},{3,3},{4,3},{5,3},{6,3},{7,3}}, false);
        for (const auto& [blk, _] : P11) {
            vector<int> c;
            for (int i = 0; i < 11; ++i) c.push_back(blk[i] == 1 ? -(11 + i) : (11 + i));
            cls.push_back(c);
        }
        assert(verify_rup_file(cls, "proofs/rigidity_b7_paley11_N31.drat", 31, steps));
        cout << "PASS RUP rigidity_b7_paley11_N31.drat (" << steps << " steps)" << endl;
    }
    // 3b. a=3 mod-4 rigidity on [1..20]
    {
        auto cls = build_cnf(20, {{1,2},{2,2},{3,2}}, false);
        cls.push_back({9, 13});
        cls.push_back({-9, -13});
        assert(verify_rup_file(cls, "proofs/rigidity_a3_mod4_N20.drat", 20, steps));
        cout << "PASS RUP rigidity_a3_mod4_N20.drat (" << steps << " steps)" << endl;
    }
    // 3c. Four automatic upgrades
    struct Up { int b, d, R, N; };
    for (auto u : vector<Up>{{7,8,5,35}, {7,9,5,38}, {7,10,0,31}, {6,10,4,39}}) {
        vector<pair<int,int>> bnd;
        for (int d = 1; d <= u.b; ++d) bnd.push_back({d, 3});
        auto cls = build_cnf(u.N, bnd, false);
        for (int i = 0; i < 4; ++i) cls.push_back({u.R + 1 + i * u.d});
        string fn = "proofs/upgrade_b" + to_string(u.b) + "_d" + to_string(u.d) + "_N" + to_string(u.N) + ".drat";
        assert(verify_rup_file(cls, fn, u.N, steps));
        cout << "PASS RUP " << fn << " (" << steps << " steps)" << endl;
    }
    // 3d. Five compact frontier UNSATs
    struct Fr { int a, b, e, N; };
    for (auto f : vector<Fr>{{3,3,4,21}, {2,3,7,42}, {1,4,5,34}, {1,3,11,83}, {0,5,11,90}}) {
        auto cls = build_cnf(f.N, make_L_bounds(f.a, f.b, f.e), true);
        string fn = "proofs/unsat_" + to_string(f.a) + "_" + to_string(f.b) + "_" + to_string(f.e) + "_N" + to_string(f.N) + ".drat";
        assert(verify_rup_file(cls, fn, f.N, steps));
        cout << "PASS RUP " << fn << " (" << steps << " steps)" << endl;
    }

    double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
    cout << "\nALL C++17 INDEPENDENT CHECKS & 11 RUP PROOFS PASSED in " << ms << " ms" << endl;
    return 0;
}
