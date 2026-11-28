# gemini (450 s)

### Summary Verdicts

| Part | Verdict |
|---|---|
| **(f-math) Theorem 3 & parametrisation to (H1)–(H4)** | **CORRECT** |
| **(c) Mean-value / forward-mode AD bounds (`code/odd_certify.c`)** | **CORRECT** |
| **(a) Box/interval coverage** | **FIXABLE** (C bisection coverage of $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ is sound and supports Corollary 3.1's stated uniform range, but `NOTE.md`'s summary table and `README.md:3` round lower endpoints in the wrong direction) |
| **(b) Enclosure soundness (`code/odd_certify.c`)** | **FIXABLE** (core Arb logic is sound; `main()` lacks defensive checks against `alo >= ahi` and indeterminate endpoint balls `e1, e2`) |
| **(d) Endpoint handling & degenerate cases** | **FIXABLE** (`main()` input/endpoint guards and outward-rounded endpoint printing) |
| **(e) Output log (`code/odd_certify.out`) vs `NOTE.md`, exit codes** | **FIXABLE** (table rounding errors; `odd_certify.out` is from a pre-edit build; `main()` can exit `0` if endpoint certification fails) |
| **(f-docs) Scoping & consistency (`NOTE.md`, `README.md`, `CITATION.cff`)** | **FIXABLE** (stale v0.2.0 header/Scope in `NOTE.md`; false `q ≤ 13` scan claim in `README.md` & `CITATION.cff`; imprecise wording in `README.md` & `CITATION.cff`) |
| **Numerics (`code/odd_scan.c`, `code/odd_hypotheses.py`)** | **FIXABLE** (minor: `odd_scan.c` header does not label itself non-rigorous) |

Overall: **The mathematics of Theorem 3, the reduction to the 1-D KKT family, and the core FLINT/Arb enclosure and mean-value machinery in `code/odd_certify.c` are sound.** The claimed uniform result of Corollary 3.1 ($q \in \{7, 9, 11, 13, 15, 21, 31, 41, 61, 101\}$ and $1.00000004\cdot 10^{-8} \le q\varepsilon \le 0.9999$) is backed by the algorithm and logged runs. However, there are concrete defects in summary-table rounding, endpoint/argument checks in `odd_certify.c`, log provenance, and cross-file scoping that must be fixed before publication.

---

### Detailed Audit

#### (f-math) Theorem 3 & Reduction to (H1)–(H4) (`NOTE.md`) — **CORRECT**
- **Theorem 3 proof:**
  - *Step 1:* $\sum_i G(p_i, r_i) = \sum_i G'(p_i, r_i) = F(p, r) - \alpha - \beta - \lambda\varepsilon$ is exact by symmetry of $\alpha + \beta + \lambda\varepsilon$.
  - *Step 2:* $G^*(b) = e^{-1-\alpha-\lambda b} + \phi(b) - \beta b$, $G^{*\prime\prime}(b) = \lambda^2 e^{-1-\alpha-\lambda b} - 1/b$. For $\lambda > 0$, unimodality of $b e^{-\lambda b}$ forces $G^{*\prime}$ to be decreasing, then possibly increasing, then decreasing on $(0, \infty)$ with limits $+\infty$ at $0^+$ and $-\infty$ at $+\infty$. From (K) and (H1), $a^*(b)$ decreasing forces $y_1 < y_3$; (H2) gives $G^{*\prime\prime}(y_k) = (\lambda^2 x_k y_k - 1)/y_k < 0$, forcing $y_1$ into the first decreasing piece, $y_3$ into the last, and a unique interior local minimum $y_2 \in (y_1, y_3)$ in the strictly increasing piece. Consequences (a) and (b) follow cleanly.
  - *Step 3:* Coercivity $G(a,b) \le \phi(a) - \alpha a + \phi(b) - \beta b \to -\infty$ on $D = \{0 \le a \le b\}$ uses $\lambda > 0$; boundary cases $a_0 = 0 < b_0$ and $a_0 = b_0 = 0$ are ruled out by $+\infty$ directional derivatives; interior local maxima are $T_1, T_3$ with $T_1 \notin D$ and $T_3 \in D$ by (H1); diagonal $a_0 = b_0 > 0$ is ruled out by (H4). Symmetry gives the exact mirror bound for $G'$ on $D' = \{0 \le b \le a\}$ (minor nit: `NOTE.md` writes `D' = {(a, b) : a ≥ b}`, omitting `b ≥ 0`).
  - *Step 4 & equality:* $k + j \le 2m + 1 \implies \min(k, j) \le m$; strict inequality $G_1 > G_3$ (H3) forces $k = m$ (or $j = m$) at equality, yielding $Z$ or $Z'$ up to a common permutation.
- **Remark 3 (normal form) & Parametrisation:**
  - At critical points, $\lambda G(a,b) = u + v + uv = (1+u)(1+v) - 1$; on the diagonal, strict concavity ($\lambda > 0$) gives a unique maximiser $s > 0$ with $w = \lambda s$ solving $w + \log w = \log\lambda - 1 - (\alpha+\beta)/2 = \frac{1}{2}(\log(u_3 v_3) + u_3 + v_3)$ and $\lambda G(s, s) = (1+w)^2 - 1$. All three inequalities (H2)–(H4) translate equivalently.
  - With $\theta = m/q$, $P_1 = 1+(1-\theta)a$, $P_3 = 1-\theta a$, $R_1 = 1-(1-\theta)b$, $R_3 = 1+\theta b$, the marginals sum to $1$, $q\langle p, r\rangle = 1 - \theta(1-\theta)ab$, (H1) is automatic on $0 < a < 1/\theta, 0 < b < 1/(1-\theta)$, and (K) holds iff $g_\theta(a) = g_{1-\theta}(b)$ with $L = \lambda/q = \log(P_1/P_3)/b > 0$. Since $g_t'(x) = \ell_t(x) + x(\frac{1-t}{1+(1-t)x} + \frac{t}{1-tx}) > 0$, $b(a)$ is $C^\infty$ strictly increasing and $q\varepsilon(a)$ is continuous and strictly decreasing, so IVT covers every $q\varepsilon \in [q\varepsilon(a_{\mathrm{hi}}), q\varepsilon(a_{\mathrm{lo}})]$ with a unique $a$. The Corollary 3.1 entropy formula $2\log q - \frac{1}{q}[m(P_1\log P_1 + R_1\log R_1) + (m+1)(P_3\log P_3 + R_3\log R_3)]$ is algebraically exact.

#### (a) Box/Interval Coverage — **FIXABLE**
- **Finite $q$-range & excluded endpoints:** The $q$-range is finite ($10$ odd values), with no analytic large-$q$ or endpoint ($\varepsilon \to 0, 1/q$) proof. `NOTE.md`'s Corollary 3.1 section honestly excludes other $q$, $q = 3, 5$, and the two endpoint tails.
- **Partition completeness in `code/odd_certify.c:103–109`:** The DFS stack initializes with `[alo, ahi]` and splits any failing box `[a0, a1]` at `mid = 0.5*(a0 + a1)` into `[a0, mid]` and `[mid, a1]`, sharing the exact IEEE-754 double `mid` and aborting (`return 1`) if `d >= 60 || mid <= a0 || mid >= a1 || top+2 >= cap`. Because `interval(A, a0, a1)` encloses the exact closed interval `[a0, a1]`, no real number in `[alo, ahi]` is skipped. In every row of `odd_certify.out`, `nbox == sum(nfail) + 1`, confirming exact binary-tree leaf/split conservation.
- **Singular boundary avoidance:** The domain $q\varepsilon \in [1.00000004\cdot 10^{-8}, 0.9999]$ stays strictly inside $(0, 1/\theta) \times (0, 1/(1-\theta))$, away from $t = 0$ where $t\log t$ is singular, and `margins()` (`odd_certify.c:65`) certifies `A > 0`, `B > 0`, `P3 > 0`, `R1 > 0` on every accepted box.
- **Coverage reporting bug (`NOTE.md` table & `README.md:3`):** In `NOTE.md`'s run-log table, **7 of 10 rows round the certified lower endpoint of $q\varepsilon$ DOWN (claiming a strictly wider interval than `odd_certify.out` certifies)**:
  - `q = 7`: `odd_certify.out` proves `<= 9.9999998122...e-9`; `NOTE.md` prints `9.99999981e-09` (must round up to `9.99999982e-09`).
  - `q = 9`: `odd_certify.out` proves `<= 1.0000000037...e-8`; `NOTE.md` prints `1e-08` (false: $10^{-8}$ is **not** certified for $q = 9$; must be `>= 1.00000001e-08`).
  - `q = 15`: `1.00000001118...e-8` rounded down to `1.00000001e-08`.
  - `q = 21`: `9.99999999235...e-9` rounded down to `9.99999999e-09`.
  - `q = 31`: `9.99999998023...e-9` rounded down to `9.99999998e-09`.
  - `q = 61`: `9.9999997349...e-9` rounded down to `9.99999973e-09`.
  - `q = 101`: `1.00000003241...e-8` rounded down to `1.00000003e-08` (contradicting the very next line of `NOTE.md`, which correctly gives `1.0000000325·10⁻⁸`).
  - Similarly, `README.md:3` says `10⁻⁸ ≤ qε ≤ 0.9999`, which is false for $q = 9, 13, 15, 41, 101$. (Corollary 3.1's uniform bound `1.00000004·10⁻⁸ ≤ qε ≤ 0.9999` **is** valid for all 10 runs.)

#### (b) Enclosure Soundness (`code/odd_certify.c`) — **FIXABLE**
- **Core ball arithmetic (sound):**
  - `THb` and `OMb` (`odd_certify.c:100`) are rigorous 192-bit Arb enclosures of $m/q$ and $(m+1)/q$.
  - `double` is used only for exact binary-rational search endpoints (`a0, a1, mid`, `broot`/`wbounds` bisection iterates, and the unverified initializers `alo, ahi`). Every certified bound is checked via `arb_is_positive` / `arb_is_negative` (certain sign predicates, never midpoints).
  - `gfun` (`odd_certify.c:28–34`): computes $g_t(x)$ and $g_t'(x)$ directly in `arb_t`. If `d = 1 - t*x` contains $0$ or $n/d$ contains $\le 0$, `arb_div`/`arb_log` yields an indeterminate ball (`NaN ± inf`), which propagates through arithmetic and causes `arb_is_positive` / `arb_is_negative` to return `0` (treated as failure).
  - `broot` (`odd_certify.c:35–41`): `lo` starts at `0` (valid lower bound since $b(a) > 0$, and rejected by `arb_is_positive(B)` at line 65 if never improved) and is updated only on `arb_is_negative(h)`; `hi` is only accepted when `hiok == 1` (at least one `arb_is_positive(h)` evaluation, which also forces `1 - (1-\theta)mid > 0` since `arb_log` would otherwise be indeterminate), otherwise returns `NAN`, causing `interval` to produce indeterminate `B` and `margins` to fail.
  - `wbounds` (`odd_certify.c:42–51`): uses outward-rounded `arb_get_lbound_arf` / `arb_get_ubound_arf` for `c`, and requires both `cert[0]` (a certified `f < 0` at `cl`) and `cert[1]` (a certified `f > 0` at `ch`) before returning `ok = 1`. Monotonicity of $w + \log w$ guarantees every root for $c \in \texttt{c.v}$ lies in `[res[0], res[1]]`.
  - `margins` (`odd_certify.c:54–75`): line 65 certifies `A > 0`, `B > 0`, `P3 > 0`, `R1 > 0`, which guarantees $P_1 > 1 > P_3 > 0$, $L > 0$, $u_k, v_k > 0$, and $w > 0$ (so `w + 1 > 1` on line 72). Dual-number aliasing in `dadd`, `dsub`, `dmul`, `ddiv`, `dlog`, `daddsi` (`odd_certify.c:15–23`) is safe at all call sites (notably `dlog` computes `r->d = x->d / x->v` *before* overwriting `r->v = log(x->v)`, making `dlog(&L, &L)` and `dlog(&c, &c)` valid).
  - `PREC = 192` bits (~58 decimal digits) provides >130 bits of margin beyond the 53-bit `double` box/root brackets.
- **Defects in `main()`:**
  1. `odd_certify.c:99–101`: `eh` and `el` are never validated (`0 < el < eh < 1`), nor is `0 < alo < ahi` checked. Passing arguments in ascending order (`el eh`) makes `alo > ahi`, which passes `lo > hi` to `arb_set_interval_arf` (`odd_certify.c:26`), triggering `flint_abort()`. Passing `eh == el` makes `alo == ahi`, certifies a single point, prints `CERTIFIED: 1 boxes`, and exits `0` with `e1 < e2`.
  2. `odd_certify.c:111–118`: if `broot(alo, +1)` fails and returns `NAN`, `e1` becomes indeterminate (`[+/- inf]`), yet `main()` prints `CERTIFIED` and returns `0`! `main()` must verify `arb_is_finite(e1) && arb_is_finite(e2) && arb_gt(e1, e2)` (and ideally `hiok` / finite `broot` results) and return non-zero on failure.

#### (c) Mean-Value / Taylor Bounds (`code/odd_certify.c:77–92`) — **CORRECT**
- On each box `[a0, a1]`, `A` encloses `[a0, a1]` and `B` encloses $b([a_0, a_1])$ (by strict monotonicity of $b(a)$). Smoothness of $M_0, \dots, M_3$ on `[a0, a1]` is certified by `margins(Mb, A, B)` returning `1`.
- `Mb[k].d` is a rigorous Arb forward-mode AD enclosure of $M_k'(\xi)$ for all $\xi \in [a_0, a_1]$, using the exact implicit derivatives $b'(a) = g_\theta'(a)/g_{1-\theta}'(b(a))$ (`odd_certify.c:59`) and $w'(a) = c'(a) w/(w+1)$ (`odd_certify.c:72`).
- `Mm[k].v` rigorously encloses $M_k(\text{mid})$ at the exact double `mid = 0.5*(a0 + a1) ∈ [a0, a1]`.
- `D = arb_union(a0 - mid, a1 - mid)` (`odd_certify.c:83–84`) rigorously encloses $[a_0 - \text{mid}, a_1 - \text{mid}]$, handling any rounding asymmetry in `mid`.
- Thus `e = Mm[k].v + Mb[k].d * D` encloses $M_k(a)$ for all $a \in [a_0, a_1]$ by the Mean Value Theorem, and `arb_is_positive(e)` (or `arb_is_positive(Mb[k].v)`) rigorously certifies $M_k > 0$ on the box.

#### (d) Endpoint Handling & Degenerate Cases — **FIXABLE**
- The monotonicity directions at `odd_certify.c:111–113` are correct: `broot(alo, +1) > b(alo)` yields a rigorous lower bound `e1` on $q\varepsilon(a_{\mathrm{lo}})$, and `broot(ahi, -1) < b(ahi)` yields a rigorous upper bound `e2` on $q\varepsilon(a_{\mathrm{hi}})$.
- Printing `>= [mid +/- rad]` and `<= [mid +/- rad]` (`odd_certify.c:116–117`) requires the reader to mentally subtract `rad` for `e1` and add `rad` for `e2`, and directly contributed to the wrong-direction rounding in `NOTE.md`'s table. The program should also print explicit outward-rounded scalar bounds (via `arb_get_lbound_arf` for `e1` and `arb_get_ubound_arf` for `e2`, or check against target bounds if desired).
- `malloc` return values at `odd_certify.c:102` are unchecked (`s0, s1, dp`, ~80 MB total).

#### (e) Output Log (`code/odd_certify.out`) vs `NOTE.md`, Exit Codes — **FIXABLE**
- All 10 runs in `odd_certify.out` report `CERTIFIED`, with every `a_lo` ball strictly above `0.9999` (`0.999900000000000065... ± 5e-26`) and every `a_hi` ball strictly below `1.0000000325e-8 < 1.00000004e-8` (worst case `q = 101`: `1.000000032417...e-8 ± 4.75e-33`).
- However:
  1. `odd_certify.out` concludes: `(Logged runs used the build before the argument check was added; the certification code is unchanged.)` For a computer-assisted proof, the committed log should be generated by the exact committed `odd_certify.c` (especially after applying the fixes below).
  2. `NOTE.md`'s table mis-rounds 7 of the 10 lower endpoints (see (a)).
  3. `odd_certify.c` exits non-zero on bisection/depth/stack failure (`return 1`) and bad `argc`/`Q` (`return 2`), but fails to exit non-zero if `e1` or `e2` is indeterminate or inverted (see (b)).

#### (f-docs) Scoping & Cross-File Consistency (`NOTE.md`, `README.md`, `CITATION.cff`) — **FIXABLE**
1. **`NOTE.md` lines 4–9 (major stale header):** Still says `Preliminary version 0.2.0` and `**Scope.** ... Odd q with 0 < ε < 1/q is OPEN (bounds only).` This directly contradicts the v0.4.0 Theorem 3 and Corollary 3.1 sections below and fails to disclose the computer-assisted status of Corollary 3.1 in the opening Scope block. Also `NOTE.md` Remarks after Theorem 1 (`ε < 1/q: see Theorem 2 (even q, complete) and the remarks after it (odd q)`) is stale.
2. **`README.md` line 16 (table, odd-$q$ row) & `CITATION.cff` line 23:** Claim `Exhaustive layout scans for q = 3, …, 13` / `exhaustive layout scans (q <= 13)`, whereas `NOTE.md` ("Exhaustive layout scans (q = 3, 5, 7, 9)") only documents scans for $q \in \{3, 5, 7, 9\}$ (106 rows in `code/odd_scan.out`). Either those scans for $q = 11, 13$ do not exist in the package or `NOTE.md` is out of sync; `README.md` and `CITATION.cff` must match the actual evidence.
3. **`README.md` line 3:** Claims `10⁻⁸ ≤ qε ≤ 0.9999` instead of `1.00000004·10⁻⁸ ≤ qε ≤ 0.9999`.
4. **`README.md` Section 4 (last paragraph, line ~66):** `"Unlike the other scripts, odd_certify.c is part of a proof (Corollary 3.1). They are numerical illustrations, not part of the proofs."` — ambiguous/broken pronoun `"They"` immediately following `odd_certify.c`.
5. **`CITATION.cff` lines 24–26:**
   - States `"so the balanced layout is the unique maximiser, for q in ..."` without `"up to mirror and permutation"` and without labelling Corollary 3.1 as `"computer-assisted"`.
   - Keeps the stale v0.2.0 sentence `"Three AI referees (Fable; Astra 6.2; Gemini 4 Neon) found both theorems correct."` (there are now three theorems plus Corollary 3.1, and Astra 6.2 / Gemini 4 Neon only reviewed v0.1.1).

#### Numerics (`code/odd_scan.c`, `code/odd_hypotheses.py`) — **FIXABLE** (minor)
- `code/odd_hypotheses.py` is explicitly labelled `# ... (mpmath, 40 digits; NOT interval-certified)` on line 1 and in `NOTE.md`; its output `odd_hypotheses.out` matches the values cited in `NOTE.md`.
- `code/odd_scan.c` is labelled as not a proof in `NOTE.md`, **but its own file header (`odd_scan.c:1–3`) has no disclaimer** marking it as a finite-grid numerical scan (not a proof). While skimming, also note non-proof code fragility: unchecked `argc` (`odd_scan.c:25`), fixed `tw[64]` (`odd_scan.c:27`, overflows if `q >= 64`), and unverified `log(lam)` bracket `[-30, 25]` (`odd_scan.c:12`).

---

### Numbered Required Fixes

1. **`NOTE.md:4–9` (and Remarks after Theorem 1):** Update the version line from `0.2.0` to `0.4.0` and rewrite `**Scope.**` to reflect Theorem 3 (paper proof) and Corollary 3.1 (computer-assisted, FLINT/Arb, for the 10 listed odd $q$ and $1.00000004\cdot 10^{-8} \le q\varepsilon \le 0.9999$), stating explicitly what remains open.
2. **`NOTE.md` (Certified ranges table):** Round every per-$q$ certified lower endpoint **up** (inward into the certified interval) so every listed interval is a true subset of the certified range in `odd_certify.out` (e.g., `q = 7`: `9.99999982e-09`; `q = 9`: `1.00000001e-08`; `q = 15`: `1.00000002e-08`; `q = 21`: `1.00000000e-08`; `q = 31`: `9.99999999e-09`; `q = 61`: `9.99999974e-09`; `q = 101`: `1.00000004e-08`, or print more digits consistently).
3. **`code/odd_certify.c:98–118`:**
   - Validate `el > 0 && eh < 1 && el < eh` and `isfinite(alo) && isfinite(ahi) && alo > 0 && alo < ahi` (exiting non-zero otherwise), and check `s0 && s1 && dp` after `malloc`.
   - Before printing `CERTIFIED` and returning `0`, assert `arb_is_finite(e1) && arb_is_finite(e2) && arb_gt(e1, e2)` (exiting non-zero if violated).
   - Print explicit outward-rounded scalar bounds (lower bound of `e1`, upper bound of `e2`) alongside or instead of bare `>= [mid +/- rad]` balls so downstream transcription cannot round in the wrong direction.
4. **`code/odd_certify.out`:** Re-run the exact committed `code/odd_certify.c` for all 10 values of $q$ and replace `odd_certify.out` so the log matches the committed source (removing the `"before the argument check was added"` caveat).
5. **`README.md:3, 16, ~66`:**
   - Change `10⁻⁸ ≤ qε ≤ 0.9999` on line 3 to `1.00000004·10⁻⁸ ≤ qε ≤ 0.9999`.
   - Reconcile `q = 3, …, 13` in the line 16 table with `NOTE.md` (`q = 3, 5, 7, 9`).
   - Fix the broken pronoun in Section 4 (`"All other scripts (*.py and odd_scan.c) are numerical illustrations, not part of the proofs; odd_certify.c is part of the computer-assisted proof of Corollary 3.1."`).
6. **`CITATION.cff:23–26`:** Reconcile `q <= 13` with `NOTE.md` (`q = 3, 5, 7, 9`), add `"computer-assisted"` and `"up to mirror and permutation"` to the Corollary 3.1 description, and update `"found both theorems correct"` so it accurately scopes which referees reviewed which theorems/versions.
7. **`code/odd_scan.c:1–3`:** Add an explicit `(numerical grid scan; NOT a proof)` note to the header comment (and optionally guard `argc < 5` and `q >= 64`).
8. **`NOTE.md` (Theorem 3, minor consistency nits):** Add `0 ≤ b ≤ a` to the definition of $D'$ in Step 3 (`D' = {(a, b) : 0 ≤ b ≤ a}`), and unify $A = \{0, \dots, q-1\}$ vs $A = \{1, \dots, q\}$ between the introduction and Theorem 3.

