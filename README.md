# Erdős Problem #187: Sharp Paley-11 Rigidity from $b = 7$, Automatic Difference Upgrades, and Exact $L(d) \le 5$ Joint Length Profiles

**Claim scope:** `PARTIAL` — Erdős Problem #187 remains **open** (determining the asymptotic growth of the best function $f(d)$). This repository establishes two finite-threshold structural results with explicit periodic witnesses, exact minimal UNSAT lengths $N^*$, dual SAT solver verification (`CaDiCaL 1.9.5` and `Glucose4`), and **11 saved pure-RUP/DRAT proof certificates** independently verified by both a zero-dependency Python stdlib checker and a portable C++17 checker.

---

## 1. Context & Prior Work

For a 2-colouring $c : \mathbb{Z} \to \{0, 1\}$, let $L(d) \in \mathbb{Z}_{\ge 1} \cup \{\infty\}$ denote the maximum length of a monochromatic arithmetic progression of common difference $d$.
- **EPAD Working Report (July 2026):** Established the sharp single-length constants $\Delta_2, \dots, \Delta_6 = 2, 4, 11, 44, 226$ (i.e., maximum $d_0$ with $L(d) \le k$ for all $d \le d_0$ is $3, 10, 43, 225$ for $k = 2, 3, 4, 5$).
- **`backlands420/erdos-187-length-profiles` (EPAD `b7ns9r`, VERIFIED Dec 2026):** Determined the exact Pareto frontier of triples $(a, b, c)$ such that $L(d) \le 2$ ($d \le a$), $L(d) \le 3$ ($d \le b$), $L(d) \le 4$ ($d \le c$), and proved that $L(d) \le 3$ for all $d \le 10$ forces at least 10 residue classes mod 11 to be constant.

---

## 2. Main Results

### Result 1: Exact Sharp Threshold $b = 7$ for Global Paley-11 Rigidity & Automatic Upgrades

**Theorem 1 (Global Paley-11 Rigidity from $b = 7$).** Let $c : \mathbb{Z} \to \{0, 1\}$ be **any** 2-colouring satisfying $L(d) \le 3$ for $1 \le d \le 7$. Then:
1. **Unique Paley-11 Classification:** There exist a unique residue $s \in \mathbb{Z}/11\mathbb{Z}$ and a unique sign $\sigma \in \{0, 1\}$ such that for every $n \in \mathbb{Z}$ with $n \not\equiv s \pmod{11}$,
   $$c(n) = \sigma \oplus \mathbf{1}\!\left[\left(\frac{n - s}{11}\right) = +1\right],$$
   where $\mathrm{QR}(11) = \{1, 3, 4, 5, 9\}$. Only the single residue class $n \equiv s \pmod{11}$ is free to vary.
2. **Automatic Upgrade ($b = 7 \implies b = 10$) and $L(11) = \infty$:** Consequently, $c$ automatically satisfies $L(8) \le 3$, $L(9) \le 3$, $L(10) \le 3$ (also proved directly by standalone RUP certificates on windows of length $35, 38, 31$), and $L(11) = \infty$. This strictly strengthens the $b = 10$ rigidity theorem of `b7ns9r` down to the **exact sharp threshold $b = 7$**.
3. **Proof Structure (100% RUP-certified):**
   - **Step A (`proofs/rigidity_b7_paley11_N31.drat`, 452 RUP steps on $N = 31$ variables):** On any interval of length 31 avoiding monochromatic 4-APs of differences $1, \dots, 7$, the middle 11-bit block $c[11..21]$ must lie in the 44-element set $\mathcal{P}_{11}$ of all shifts and colour flips of the Paley-11 template `(*, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0)` (with `* in {0, 1}`).
   - **Step B (Exact 10-bit overlap uniqueness, verified exhaustively):** Across all $44 \times 44$ ordered pairs $(A, B) \in \mathcal{P}_{11}^2$, exactly 48 pairs satisfy the 10-bit overlap $A[1..10] = B[0..9]$, and **all 48 preserve the global shift $s \pmod{11}$ and colour sign $\sigma$ uniquely**. By induction on $x \in \mathbb{Z}$, $(s, \sigma)$ is globally fixed on all of $\mathbb{Z}$.
4. **Sharpness at $b = 6$ (and Bonus Automatic Upgrade $L(10) \le 3$):**
   - The 7-periodic Paley-7 colouring `1110100` satisfies $L(1..6) \le 3$ and $L(11) = 3 < \infty$ (with $L(7) = \infty$), proving $b = 7$ is exact and sharp for mod-11 rigidity and for forcing $L(11) = \infty$.
   - Even at $b = 6$, every 2-colouring of $\mathbb{Z}$ with $L(1..6) \le 3$ still **automatically** satisfies $L(10) \le 3$ (`proofs/upgrade_b6_d10_N39.drat`, 165 RUP steps on $N = 39$).
5. **Mod-4 Rigidity at $a = 3$:** Every 2-colouring of $\mathbb{Z}$ with $L(1..3) \le 2$ satisfies $c(x) = c(x+4)$ everywhere (`proofs/rigidity_a3_mod4_N20.drat`, 16 RUP steps on $N = 20$), uniquely forcing the 4-periodic pattern `0011` and $L(4) = \infty$.

---

### Result 2: Exact $L(d) \le 5$ Joint Length-Profile Frontier for $(a, b, e)$

Consider 2-colourings of $\mathbb{Z}$ satisfying $L(d) \le 2$ for $d \le a$, $L(d) \le 3$ for $d \le b$, and $L(d) \le 5$ for $d \le e$. For all seven constrained regimes $(a, b)$ with $a \ge 2$, $b \ge 4$, or $(a, b) = (1, 3)$, we determine the **exact** maximal $e$, together with explicit periodic witnesses, exact minimal UNSAT window lengths $N^*$, and explicit $(N^* - 1)$ finite SAT witnesses:

| Regime $(a, b)$ | Exact $\max e$ ($L(d) \le 5$) | Periodic Witness Period $P$ | Refuted Triple $(a, b, e+1)$ | Exact Min UNSAT $N^*$ | Max SAT $N^*-1$ | RUP Proof Certificate |
|---|---:|---:|---|---:|---:|---|
| $(3, 3)$ | **3** | 4 (`0011`) | $(3, 3, 4)$ | **21** | 20 | `proofs/unsat_3_3_4_N21.drat` (20 steps) |
| $(2, 3)$ | **6** | 18 | $(2, 3, 7)$ | **42** | 41 | `proofs/unsat_2_3_7_N42.drat` (128 steps) |
| $(2, 2)$ | **17** | 40 | $(2, 2, 18)$ | **143** | 142 | Dual SAT (`CaDiCaL` 0.32s / `Glucose4` 0.30s) |
| $(1, 4)$ | **4** | 5 (sharp $\min L(5) = 6$, $P=12$) | $(1, 4, 5)$ | **34** | 33 | `proofs/unsat_1_4_5_N34.drat` (228 steps) |
| $(1, 3)$ | **10** | 56 | $(1, 3, 11)$ | **83** | 82 | `proofs/unsat_1_3_11_N83.drat` (1146 steps) |
| $(0, 5..10)$ | **10** | 11 (Paley-11) | $(0, 5, 11)$ | **90** | 89 | `proofs/unsat_0_5_11_N90.drat` (3397 steps) |
| $(0, 4)$ | **17** | 54 | $(0, 4, 18)$ | **125** | 124 | Dual SAT (`CaDiCaL` 4.54s / `Glucose4` 5.13s) |

Notable sharp corollaries:
- **Plateau across $b \in \{5, 6, 7, 8, 9, 10\}$:** Requiring $L(1..5) \le 3$ already caps the $L(d) \le 5$ horizon at $e = 10$ (`(0, 5, 11)` is UNSAT at $N^* = 90$), even though mod-11 rigidity itself does not trigger until $b = 7$.
- **Exact minimum $L(5)$ under $(a=1, b=4)$:** Since `(1, 4, 5)` is UNSAT at $N^* = 34$, every 2-colouring with $L(1) \le 2$ and $L(2..4) \le 3$ has $L(5) \ge 6$, and the 12-periodic colouring `101010010101` achieves $L(5) = 6$ exactly.

---

## 3. Reproduction & Verification

```sh
# 1. Zero-dependency Python stdlib verifier (~1.6s):
#    Verifies Paley-11 44-block overlap uniqueness, all 7 periodic + 7 finite (N*-1) witnesses,
#    all 3 sharpness witnesses, and replays all 11 saved RUP/DRAT proof certificates!
python3 verify.py

# 2. Planted-fault negative control (exits 10 with VIOLATION:) & valid control (exits 0 with CONTROL_OK)
python3 verify.py --self-test
python3 verify.py --self-test-control

# 3. Independent portable C++17 verifier (<0.1s):
#    Independently verifies Paley-11 overlap uniqueness, sharpness witnesses, and replays all 11 RUP proofs.
g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent

# 4. Dual independent SAT solver verification of all 13 UNSAT results (~10s, requires python-sat):
python3 solve_dual.py

# 5. Integrity check
shasum -a 256 -c SHA256SUMS
```
