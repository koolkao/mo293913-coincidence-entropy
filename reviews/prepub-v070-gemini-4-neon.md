### Summary Verdicts

- **Part (A) — v0.6.0 end ranges for odd $q \ge 7$ (Lemma C, `odd_cusp.c`, `cusp_symbolic.py`, Lemma T, `tail_check.py`, full-range Corollary 3.1):** **CORRECT** (no soundness defects found; minor defensive hardening items noted below).
- **Part (B) — v0.5.0 $q = 3$ (Theorem 4, Corollary 4.1, `q3_certify.c`, `q3_certify.out`):** **FIXABLE** — one genuine directed-rounding enclosure bug in `code/q3_certify.c:229` (`ARF_RND_UP` applied to a negative upper bound of $\psi_\lambda''$, rounding *toward* $-\infty$ instead of $+\infty$), which invalidates the rigor of `KAPA`/`KAPB` used by `stripc` by up to 1 ulp and requires fixing and re-running `q3_certify.out`.
- **Part (C) — v0.7.0 $q = 5$ (Theorem 5, Lemma 5.1, Corollary 5.1, `q5_certify.c`, `q5_certify.out`):** **CORRECT** (no soundness defects found; one minor non-soundness short-circuit bug in `code/q5_certify.c:211` and minor wording/hygiene items noted below).

*(Log-completeness caveat: `code/odd_cusp.out` and `code/q5_certify.out` were supplied as head/tail excerpts, so the intermediate runs—$q \in \{11, 13, 15, 21, 31, 41, 61\}$ in `odd_cusp.out` and $[5.03, 5.1]$, $[5.1, 5.5]$ in `q5_certify.out`—were not directly visible in this review.)*

---

### Detailed Review

#### Part (A): End ranges for odd $q \ge 7$ (v0.6.0)

1. **Mathematics & coverage (Lemma C, Lemma T, Corollary 3.1):**
   - **Removable singularity (`NOTE.md:378-382`):** $\log\frac{1+(1-\theta)x}{1-\theta x} = x\kappa(x)$ with $\ell_n = (\theta^n - (\theta-1)^n)/n$ and radius $1/(1-\theta)$ is exact; $g_{1-\theta}(x) = g_\theta(-x)$ gives $B^2\kappa(-aB) = \kappa(a)$ and $L = \kappa(a)/B$.
   - **Lemma T (`NOTE.md:420-449`):** Every algebraic identity and inequality checks out:
     - $P_3 < e^{-\theta y}/\theta \le (7/3)e^{-3y/7}$, $R_1 < e^{-(1-\theta)y}/(1-\theta) < 2e^{-y/2}$, $L = \theta(1-\theta)y/D$.
     - (H2): $u_1v_1, u_3v_3 < y^2 e^{-3y/7}/(4D^2)$, decreasing for $y > 14/3$.
     - (H4): $v_3 - v_1 = Lb = \log(u_1/u_3)$ gives $s_0 = (u_3 + v_1 + \log(u_1v_3))/2$ and $v_3 = \theta y(1-\theta R_1)/D \in (\theta y, \theta y/D)$. For $W^* = \sqrt{1+3y/7}-1$, $\frac{d}{dy}(W^* + \log W^* - \log(y/2)) = \frac{3}{14W^*} - \frac{1}{y} > 0$ holds identically for all $y > 0$ since $(1 + 3y/14)^2 = 1 + 3y/7 + 9y^2/196 > 1 + 3y/7$.
     - (H3): $\theta(1-\theta)M_2/L = \delta - (1-\theta)P_3 + \theta R_1 + L(-\theta P_3 + (1-\theta)R_1 - \delta P_3 R_1)$ is exact; dropping the positive $R_1$ terms and bounding $\delta/\theta = 1/m \le 1/3$ yields the stated $y$-decreasing bound $< 0.00825 < 1/121$.
     - Link (`NOTE.md:448-449`): $q\varepsilon = 1 - (1-P_3)(1-R_1) = P_3 + R_1(1-P_3) > P_3$, so $q\varepsilon \le c \implies y > 2(1-c)\log(1/c) > 36 \ge 15$.
   - **Full-range gluing (`NOTE.md:451-459`):** $a \mapsto q\varepsilon(a) = 1 - \theta(1-\theta)ab(a)$ is a continuous strictly decreasing bijection $(0, 1/\theta) \to (0, 1)$. Lemma C covers $[0.9999, 1)$, v0.4.1 covers $[1.00000004\cdot 10^{-8}, 0.9999]$, and Lemma T covers $(0, 1.00000004\cdot 10^{-8}]$ for $q \le 121$. No gaps.
2. **Code (`code/odd_cusp.c`, `code/cusp_symbolic.py`, `code/tail_check.py`):**
   - `margins_q` (`odd_cusp.c:47-85`): 8 Newton iterations give accuracy mod $a^{256}$ for $N \le 40$; computing $K = \kappa(X) \pmod{t^{n+1}}$ before differentiating gives $\kappa'(X) = K'/X' \pmod{t^n}$ accurately.
   - `kappa_ball` (`odd_cusp.c:95-109`): Since $|\ell_{k+1}| \le 2\rho^{k+1}$ ($\rho = 1-\theta$), coefficient $j < n$ of the tail $T(X(t))$ depends only on $X \bmod t^n$ and is bounded by $\widehat{T}(\widehat{X}(\tau))/\tau^j$ with $\tau = 1/2$ once $\rho\widehat{X}(\tau) < 1$ is certified via `arb_lt(t, one)`. `abs_ub` (`odd_cusp.c:88-89`) uses `arb_get_ubound_arf` conservatively, and `arb_get_mag` upper-bounds the positive majorant value.
   - `margins_ball` (`odd_cusp.c:144-194`): `Fb` ($\partial_B F(\xi, B_0)$) is checked to exclude 0 (`odd_cusp.c:162`), certifying analyticity of $B$ on $[0, a_1]$ and soundness of the linear recursion `B_k = -F[k]/Fb`. `u3*v3` constant term is checked positive (`odd_cusp.c:182`), `wbracket` certifies $w \in [\text{res}[0], \text{res}[1]] \subset (0, \infty)$ by sign checks at `sl` and `sh` (`odd_cusp.c:139-140`), and all output coefficients are checked finite (`odd_cusp.c:192`).
   - Lagrange remainder and positivity (`odd_cusp.c:237-255`): Exact `a1` is shared across `A = [0, a1]`, `pos_box`, and `q*eps(a1) <= claim`; `CERTIFIED` / exit 0 only when all checks pass.
   - `cusp_symbolic.py`: Exact mod $a^6$ verification of the vanishing orders and closed forms; substitutions at $\theta = m/(2m+1)$ match `NOTE.md:393`.
   - `tail_check.py`: All Arb comparisons in `python-flint` are certified (`arb_lt`/`arb_gt`), and reusing `D = arb("0.9951")` and `arb("0.00111")` rounds conservatively in every inequality.
   - **Minor defensive items (non-blocking for published runs):**
     - `code/odd_cusp.c:125-126`: `Bbracket` relies on monotonicity of $B \mapsto B^2\kappa(-aB)$ for $B > 0$, but does not explicitly guard `if (lo <= 0) break;` before calling `Gsign(lo, A)`. (For the published runs `guess ≈ 1` and `lo > 0.99`, so this did not trigger.)
     - `code/odd_cusp.c:167,182,189`: `arb_poly_get_coeff_ptr` can return `NULL` if a polynomial normalizes to shorter length (impossible here since radii/constant terms are nonzero, but `arb_poly_get_coeff_arb` is safer).
     - `code/odd_cusp.c:219`: `(fmpz[]){k+1}` assumes immediate small-`fmpz` encoding (valid in FLINT for $k+1 \le 161$, though `fmpz_init_set_ui` is cleaner).

---

#### Part (B): $q = 3$ (v0.5.0)

1. **Mathematics (`NOTE.md:471-546`):**
   - Lemmas 4.1–4.3 and Theorem 4 are sound. In step (ii) (`NOTE.md:504-508`), $\Psi$ is finite and convex on all of $\mathbb{R}$, and Danskin's theorem gives $\Psi'_+(\lambda) = \Psi'_-(\lambda) = -\varepsilon(\lambda)$ at every $\lambda \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$ (including endpoints), so $\varepsilon = -\Psi'$ is non-increasing and continuous on the closed interval $[\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$; IVT and weak duality then yield the exact maximisers $(p^*, r^*)$ and $(r^*, p^*)$.
   - The fiber identity $\Phi_\lambda(t, s) - \Phi_\lambda(t, 0) = -t K(s/t) + \log(1 + \omega(\cosh \lambda s - 1))$ with $\omega = 2/(2 + e^{-\lambda(1-3t)})$ and the geometric tail bound for $k > K_M = 8$ are exact and apply identically in the B-chart by permutation invariance.
2. **Code (`code/q3_certify.c`) — Soundness Bug Found:**
   - **REQUIRED FIX — Wrong rounding mode in `concave` (`code/q3_certify.c:229`):**
     ```c
     if(ok){ arf_t u; arf_init(u); arb_get_ubound_arf(u,h,PREC); double ud=arf_get_d(u,ARF_RND_UP); if(ud>CMAX) CMAX=ud; arf_clear(u);}
     ```
     Because `ok = arb_is_negative(h)` (`q3_certify.c:228`), `u` is **strictly negative**. In FLINT/Arb, `ARF_RND_UP` rounds *away from zero* (toward $-\infty$ for negative values), whereas an upper bound on $u$ requires rounding toward $+\infty$, i.e., `ARF_RND_CEIL` (compare `q3_certify.c:175` and `q5_certify.c:224`, which correctly use `ARF_RND_CEIL`). Consequently, `ud` can be up to 1 ulp *smaller* than `u`, making `CMAX` up to 1 ulp too negative and `KAPA = -CMAX`, `KAPB = -CMAX` (`q3_certify.c:296`) up to 1 ulp *larger* than $\inf |\psi_\lambda''|$. Since `stripc` (`q3_certify.c:166-170`) relies on `kap` being a rigorous lower bound on $|\psi_\lambda''|$ to certify $\frac{\kappa}{2} d^2 > \text{bound}$, this breaks strict enclosure soundness for every box accepted via `stripcA`/`stripcB`. Even though a 1-ulp perturbation is very unlikely to flip any box in practice, this must be fixed to `ARF_RND_CEIL` and the runs in `code/q3_certify.out` regenerated.
   - **Other checks in `code/q3_certify.c`:**
     - **Coverage:** Chamber $\{p_1 \ge p_2 \ge p_3 \ge 0\}$ lies inside $[0, 0.375] \times [0, 0.25]$ (`q3_certify.c:186`); culling (`q3_certify.c:192-193`) is exact; B-chart bounds `ta0, ta1, sg0, sg1` (`q3_certify.c:172-175, 202`) round outward via `ARF_RND_FLOOR`/`ARF_RND_CEIL`; `sg1 <= 0` (`q3_certify.c:204`) validly defers chamber points with $\sigma = 0$ to `cert_line(0, 0.5, 0)`.
     - **Singularities & `clip0`:** `phi_iv` (`q3_certify.c:42-54`) properly handles $t = 0$ and the maximum $1/e$; `far_ts` (`q3_certify.c:98`) enters the mean-value form only when `allpos(p)` holds (never after `clip0` clips a negative bound to 0); `concave` (`q3_certify.c:224-226`) bounds $-4/p_1 - 2/t \le -4/\sup p_1 - 2/\sup t$, validly permitting $I_A$ to start at $0$ and $I_B$ to end at $0.5$.
     - **`fiber` quadratic upper bound (`q3_certify.c:148-159`):** Lower bounds `g1, g2` are rounded down, the concave vertex `xs = -a1/(2a2)` clipping (`q3_certify.c:155`) is sound (if `arb_contains(X, xs)`, evaluating at the unconstrained global maximiser `xs` is $\ge$ the constrained max), and clamping `ub` up to 0 (`q3_certify.c:158`) is conservative and handles $s = 0$.
     - **End enclosures & gluing (`q3_certify.c:263-270, 307-315`):** `eps_at` certifies $\psi_\lambda'(lo) > 0 > \psi_\lambda'(hi)$ inside the certified concave intervals `[FA0, FA1]` / `[LA0, LA1]` and encloses $3\langle p, w \rangle$ over `[lo, hi]`.
     - **Minor check (`code/q3_certify.c:294`):** `IA1 < 1.0/3 && IB0 > 1.0/3` happens to be sound in IEEE 754 `double` because `(double)(1.0/3) < 1/3` and the next representable `double` is $> 1/3$, so no `double` falls in $((double)(1.0/3), 1/3]$. Checking `3*IA1 < 1` and `3*IB0 > 1` in Arb (as `q5_certify.c:208-209` does for `1/5`) is cleaner and avoids depending on binary representation.
   - **Documentation precision (`NOTE.md:550-552`):** `NOTE.md` writes that the runs "cover `[3.2, 30]`" and quotes "`q·ε(3.2)`", whereas `code/q3_certify.out:4` actually certifies `[3.2000000000000002, 3.25]` (`3.2d`, the `double` nearest `3.2`). Corollary 4.1's claimed $\varepsilon$-interval $9.18\cdot 10^{-7} \le 3\varepsilon \le 0.8416$ is unaffected because $3\varepsilon(3.2d) > 0.841604 > 0.8416$, but `NOTE.md:550-552` should state `3.2d` just as `NOTE.md:649` states `5.01d`.

---

#### Part (C): $q = 5$ (v0.7.0)

1. **Mathematics (`NOTE.md:566-615`):**
   - **Lemma 5.1 (`NOTE.md:573-599`):** (a) interiority via $\varphi'(0^+) = +\infty$ vs smooth $\log Z$; (b) KKT equation $h(x) = \log x + (\lambda/Z)e^{-\lambda x} - c = 0$; (c) $h'(x) = (1 - f(x))/x$ with unimodal $f(x) = \lambda^2 x e^{-\lambda x}/Z$, giving at most 3 roots; (d) if 3 distinct roots $x_a < x_b < x_c$, then $x_b \in (z_1, z_2)$ so $f(x_b) > 1$, and moving along $e_i - e_j$ for two equal coordinates at $x_b$ gives second derivative $(2/x_b)(f(x_b) - 1) > 0$ (since $r_i = r_j$ kills the $(r_i - r_j)^2$ variance term), forcing multiplicity 1 for $x_b$; (e) Rolle on $h$ gives $f(\xi) = 1$ in $(x, x')$.
   - The classification into $L_1$, $L_2$, and $F(n_1, 1, n_3)$ for $(n_1, n_3) \in \{(1, 3), (2, 2), (3, 1)\}$ with $(s_1, s_3) \in (1/5, 1/n_1) \times (0, 1/5)$ is exhaustive up to permutation.
   - **Theorem 5 (`NOTE.md:601-615`):** Same argument as Theorem 4; permutation uniqueness holds on $L_2 \setminus \{1/5\}$ because multiplicities $(2, 3)$ distinguish $s$ from $t$. Minor wording nitpick at `NOTE.md:615`: "The hypothesis $\lambda_{\mathrm{lo}} > 5$ is not used in the proof" — strictly speaking, $\lambda > 0$ *is* used in steps (i) and (iv) (so $s > t \implies w_1 < w_2$); only the stronger threshold $\lambda_{\mathrm{lo}} > 5$ is certificate-only.
2. **Code (`code/q5_certify.c`) & Outputs (`code/q5_certify.out`):**
   - **Layouts, `far`, `concave_box` (`q5_certify.c:60-118, 157-172`):** Exact integer affine parameterizations for `LINE1`, `LINE2`, and `FAM[0..2]`; `far` checks `clip0` before `Phi_naive` and `allpos` before the mean-value form; `concave_box` uses `-n_k c_k^2 / sup(v_k)` soundly up to the endpoints $0$ and $1/2$.
   - **Exact $1/5$ separation (`q5_certify.c:208-209`):** `5*IB1 - 1 < 0` and `5*IA0 - 1 > 0` are certified in Arb, guaranteeing $I_B \subset [0, 1/5)$ and $I_A \subset (1/5, 1/2]$.
   - **Family coverage & `rolle` (`q5_certify.c:120-150, 215-220`):**
     - The $8 \times 8$ grid over $[0.2 - 10^{-9}, 1/n_1 + 10^{-9}] \times [-10^{-9}, 0.2 + 10^{-9}]$ strictly contains $[1/5, 1/n_1] \times [0, 1/5]$ with identical shared cell boundaries; `fam_out` (`q5_certify.c:135-140`) accurately culls $\{s_1 < s_2\}$ and $\{s_2 < s_3\}$.
     - In `rolle` (`q5_certify.c:128-133`), `far` has already run on the box (so no `v[k]` is certainly negative), `Z` encloses $Z(p, \lambda)$ over the box and `LAM`, and `fsub1(v[1], v[0], Z) || fsub1(v[2], v[1], Z)` certifies $\sup f < 1$ on $[\inf s_2, \sup s_1]$ or $[\inf s_3, \sup s_2]$, excluding all interior three-valued maximisers by Lemma 5.1(e) while boundary points ($s_1 = s_2$ or $s_2 = s_3$) lie on $L_1 \cup L_2$.
     - **Rounding check at `code/q5_certify.c:122`:** `A = arf_get_d(al, ARF_RND_DOWN)` and `B = arf_get_d(bh, ARF_RND_UP)`. Unlike `q3_certify.c:229`, this is *sound* here because `al >= 0` is enforced on line 121 (so `ARF_RND_DOWN` rounds toward $-\infty$), and if `bh < 0` then `B <= bh < 0 <= A` triggers `if (!(A <= B))` on line 123 and fails safely. Still, changing to `ARF_RND_FLOOR` / `ARF_RND_CEIL` removes an obvious footgun.
     - **Subdivision in `fsub1` (`q5_certify.c:124`):** Adjacent pieces share the exact same floating-point expression `A + (B-A)*(i+1)/8`, starting at `A` and ending at `B`, covering $[A, B]$ without gaps.
   - **Non-soundness bug — short-circuit order (`code/q5_certify.c:211`):**
     ```c
     if(!line_far(&LINE2,0,IB0,0) && IB0>0) return 0;
     ```
     Unlike line 213 (`if (IA1 < 0.5 && !line_far(...))`), line 211 calls `line_far(&LINE2, 0, 0, 0)` *before* checking `IB0 > 0`. This does not affect soundness (if `IB0 > 0` it returns 0 on failure; if `IB0 == 0` the point $0$ is already in $I_B$), but it wastes work and could exhaust `budget` if `far(0, 0)` ever failed to certify. Should be `if (IB0 > 0 && !line_far(&LINE2, 0, IB0, 0)) return 0;`.
   - **End enclosures and outputs (`q5_certify.c:184-193, 223-224, 243-245`; `NOTE.md:650-655`):** `end_eps` brackets $s_A$ strictly inside `[FIA0, FIA1]` / `[LIA0, LIA1]` with certified opposite signs of $\psi'$ and concavity; `pr_bounds` rounds outward with `ARF_RND_FLOOR`/`ARF_RND_CEIL`. The numbers in `NOTE.md:651` (`[6.5468e-12, 6.8137e-12]` and `[0.994258727, 0.994262709]`) are properly outward-rounded from `code/q5_certify.out` and strictly enclose Corollary 5.1's claimed range $6.82\cdot 10^{-12} \le 5\varepsilon \le 0.9942$.
   - **Honest scoping:** `NOTE.md` clearly flags the preliminary status, computer-assisted nature, and remaining open problems ($q = 3, 5$ end ranges and general odd $q \ge 7$).

---

### Numbered Required Fixes

1. **`code/q3_certify.c:229` (Soundness bug — Part B):** Change `arf_get_d(u, ARF_RND_UP)` to `arf_get_d(u, ARF_RND_CEIL)` so that the negative upper bound `u` of $\psi_\lambda''$ is rounded toward $+\infty$ (preserving `CMAX >= sup psi''` and `KAPA/KAPB <= inf |psi''|`), and regenerate `code/q3_certify.out` (and `code/q3_slabs.log.xz`) using the rebuilt binary.
2. **`NOTE.md:550-552` (Precision — Part B):** Clarify that the left endpoint of the first $q = 3$ run is `3.2d = 3.2000000000000002` (not exact `3.2`), matching `code/q3_certify.out:4` and the convention used for `5.01d` in `NOTE.md:649`.

### Optional Hygiene / Defensive Cleanups (Not Blocking Soundness)

3. **`code/q5_certify.c:211`:** Reorder to `if (IB0 > 0 && !line_far(&LINE2, 0, IB0, 0)) return 0;` so `line_far` is not called on `[0, 0]` when `IB0 == 0`.
4. **`code/q5_certify.c:122`:** Replace `ARF_RND_DOWN` / `ARF_RND_UP` with `ARF_RND_FLOOR` / `ARF_RND_CEIL` for clarity and consistency.
5. **`code/q3_certify.c:294`:** Certify `IA1 < 1/3` and `IB0 > 1/3` in Arb (`3*IA1 - 1 < 0`, `3*IB0 - 1 > 0`) as done in `code/q5_certify.c:208-209`, instead of relying on IEEE 754 `double` spacing around `1.0/3`.
6. **`code/odd_cusp.c:125-126`:** Add `if (lo <= 0) break;` in `Bbracket` so the $B > 0$ monotonicity hypothesis of $B^2\kappa(-aB)$ is enforced explicitly; consider `arb_poly_get_coeff_arb` at `odd_cusp.c:167,182,189`.
7. **`NOTE.md:615`:** Amend "The hypothesis $\lambda_{\mathrm{lo}} > 5$ is not used in the proof" to note that $\lambda_{\mathrm{lo}} > 0$ is used in steps (i) and (iv), while $\lambda_{\mathrm{lo}} > 5$ is needed only by the certificate.
