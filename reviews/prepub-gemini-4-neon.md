# gemini (365 s)

## Verdicts

- **Theorem 1 ($\varepsilon \ge 1/q$, all $q \ge 2$):** **CORRECT** (proof is sound; minor statement/convention fixes needed in `NOTE.md` and a missing "up to permutation" uniqueness fix in `CITATION.cff`).
- **Theorem 2 ($\varepsilon < 1/q$, $q$ even):** **CORRECT** (duality certificate and uniqueness proof are sound; minor wording fix in `README.md` and script-verification mismatch).
- **Odd-$q$ section ($0 \le \varepsilon < 1/q$, $q$ odd):** **FIXABLE** (mathematical claims and honesty about `OPEN` status are sound, but there is a dangling reference to an unstated second-order argument, an unstated algebraic evaluation of $qG(h,\ell)$ when $(p^*, r^*)$ does not exist, and misplaced even-$q$ numerical checks).

---

## Line-by-Line Review

### 1. Theorem 1 ($\varepsilon \ge 1/q$, all $q \ge 2$) — `NOTE.md:17-72`

- **Statement (`NOTE.md:17-29`):**
  - Algebraic check: with $\delta = \sqrt{(q-1)(q\varepsilon-1)}/q \in [0, (q-1)/q]$, $\alpha = 1/q + \delta \in [1/q, 1]$, $\beta = 1/q - \delta/(q-1) \in [0, 1/q]$, so $\alpha \ge \beta \ge 0$, $\alpha + (q-1)\beta = 1$, $\alpha^2 + (q-1)\beta^2 = 1/q + \delta^2 q/(q-1) = \varepsilon$, and $H(D_\varepsilon) = -\alpha \log \alpha - (1-\alpha)\log\beta$. Correct.
  - **Defect in parenthetical (`NOTE.md:28-29`):** "the other root, admissible when $\varepsilon \le 1/(q-1)$, gives a critical point that is not the maximum for $q \ge 3$" is false at both endpoints: at $\varepsilon = 1/q$ the two roots coincide ($\alpha_- = \alpha_+ = 1/q$, which *is* the maximum), and at $\varepsilon = 1/(q-1)$ we have $\alpha_- = 0$, which lies on the simplex boundary and is not an interior critical point of the Lagrangian. Restrict the non-maximality claim to $1/q < \varepsilon \le 1/(q-1)$ (and "interior critical point" to $1/q < \varepsilon < 1/(q-1)$).
  - **Missing convention (`NOTE.md:14` vs `NOTE.md:96`):** The proof differentiates $\varphi(t) = -t \log t$ as $-\log t - 1$ (`NOTE.md:58`) and $-1/t$ (`NOTE.md:65`), requiring natural logarithms, but "Logarithms are natural" is not stated until the proof of Theorem 2 (`NOTE.md:96`). Also the heading `## Theorem` (`NOTE.md:17`) should be `## Theorem 1` to match `NOTE.md:6`, `NOTE.md:84`, `README.md`, and `CITATION.cff`.
- **Step 1 (`NOTE.md:33-34`):** $\varphi''(t) = -1/t < 0$ on $(0, \infty)$ plus continuity on $[0, 1]$ gives strict concavity of $H$, so $H(p)+H(r) \le 2H(m)$ with equality iff $p = r$. Identity $\sum m_i^2 - \langle p,r\rangle = \sum (p_i - r_i)^2/4 = |p-r|^2/4 \ge 0$ is exact.
- **Step 2 (`NOTE.md:36-40`):** $m_t = (1-t)m + tu$ has $\sum m_t^2$ continuous from $\sum m^2 \ge \varepsilon$ to $1/q \le \varepsilon$, so some $t \in [0, 1]$ achieves $\sum m_t^2 = \varepsilon$; compactness of $\{n \in \Delta_q : \sum n_i^2 = \varepsilon\}$ (nonempty since $D_\varepsilon$ lies in it) gives existence of $f(\varepsilon)$. For the strictness claim when $\sum m^2 > \varepsilon$: $t > 0$ (possibly $t = 1$ if $\varepsilon = 1/q$); because $H(u) > H(m)$ for $m \neq u$, the second inequality $(1-t)H(m) + tH(u) \ge H(m)$ is already strict for every $t \in (0, 1]$, so $H(m_t) > H(m)$ holds even when $t = 1$. (Explicitly noting "$H(u) > H(m)$ for $m \neq u$" makes the $t = 1$ edge case transparent.)
- **Step 3 (`NOTE.md:42-68`):**
  - Boundary cases (`NOTE.md:42`): $c = 1/q \iff n = u = D_{1/q}$ (Cauchy–Schwarz); $c = 1 \iff n_i \in \{0, 1\}$ (point mass $= D_1$ up to permutation). Correct.
  - **Step 3(a), excluding zeros (`NOTE.md:45-55`):** For $1/q < c < 1$, if $n_j = 0$, the support $S$ has $2 \le |S| < q$ (for $q = 2$, no such $n$ exists, so Case 1 and Case 2 are vacuously empty). Cases 1 and 2 are exhaustive.
    - *Case 1:* $v_j = t$, $v_1 = \frac{b}{a-b} t$, $v_2 = \frac{-a}{a-b} t$, other $v_i = 0$ satisfy $\sum v = 0$, $\langle n, v \rangle = 0$. With $d = e_1 - e_2$, $\|n + v + sd\|^2 - c = 2s(a-b) + 2s\langle v,d\rangle + 2s^2 + |v|^2 = 0$ has discriminant $4((a-b) + O(t))^2 - 8|v|^2 > 0$ for small $t$ and root $s = -|v|^2/(2(a-b)) + O(t^3) = O(t^2)$. Feasibility $n + v + sd \ge 0$ holds for small $t$ since $a, b > 0$, $\sum (v + sd) = 0$, and $\Delta H = \varphi(t) + O(t) = t\log(1/t) + O(t) > 0$. Exact.
    - *Case 2:* $n_i = 1/k$ on $S$ ($2 \le k < q$), $c = 1/k$, $v_j = t$, $v_1 = -t+s$, $v_2 = -s$, other $v_i = 0$. Then $\sum v = 0$ and $\sum(n+v)^2 - c = -2t/k + t^2 + (s-t)^2 + s^2 = 2s^2 - 2ts + 2t^2 - 2t/k = 0$ has positive root $s = \frac{t + \sqrt{4t/k - 3t^2}}{2} = \sqrt{t/k}(1 + O(\sqrt{t}))$. Feasibility $t > 0$, $1/k - t + s > 0$, $1/k - s > 0$ holds for small $t$. Taylor expansion around $1/k$ gives $\varphi'(1/k)(-t + s - s) + \frac{1}{2}(-k)((s-t)^2 + s^2) + O(|s-t|^3 + s^3) = O(t) - (k/2)(2s^2)(1+o(1)) + O(s^3) = O(t)$, so $\Delta H = t\log(1/t) + O(t) > 0$. Exact.
  - **Step 3(b), Lagrange (`NOTE.md:57-60`):** $n \in (0, \infty)^q$; constraint gradients $\mathbf{1}$ and $2n$ are linearly independent since $n \neq u$ ($c > 1/q$). Thus $g(n_i) := -\log n_i - 2\nu n_i = \mu + 1$. Since $g''(t) = 1/t^2 > 0$, $g$ is strictly convex, hence $n$ takes at most two values, and cannot take only one ($n \neq u$), so exactly two values $a > b > 0$. By Rolle on $[b, a]$ and strict monotonicity of $g'$, $g'(a) = -1/a - 2\nu > 0$. Exact.
  - **Step 3(c), second order (`NOTE.md:62-68`):** With LICQ at an interior constrained maximiser, $\nabla^2 L(n)$ is negative semidefinite on $T = \{v : \sum v = 0, \sum n_i v_i = 0\}$, and $\nabla^2 L(n) = \operatorname{diag}(-1/n_i - 2\nu)$. If $n_i = n_j = a$ ($i \neq j$), then $v = e_i - e_j \in T$ gives $v^T \nabla^2 L(n) v = 2(-1/a - 2\nu) > 0$, contradiction. Thus $a$ occurs once and $b$ occurs $q - 1 \ge 1$ times, uniquely determining $a = (1+\sqrt{(q-1)(qc-1)})/q$ from $a > b$. Exact.
- **Step 4 (`NOTE.md:70-72`):** Uniqueness follows cleanly: equality forces $p = r$ (Step 1), hence $m = p = r$ (which also forces $\sum m^2 = \varepsilon$ independently of Step 2) and $m = D_\varepsilon$ up to permutation (Step 3), so $p = r = D_\varepsilon$ up to one and the same permutation of $A$. Converse holds directly.

---

### 2. Theorem 2 ($\varepsilon < 1/q$, $q$ even) — `NOTE.md:84-118`

- **Statement and $\varepsilon = 0$ case (`NOTE.md:86-96`):** For $q \ge 2$ even and $0 \le \varepsilon < 1/q$, $h, \ell = (1 \pm \sqrt{1-q\varepsilon})/q$ satisfy $h > 1/q > \ell \ge 0$, $h + \ell = 2/q$, $q h \ell = \varepsilon$, and $(p^*, r^*)$ is feasible with $H(p^*) + H(r^*) = -q(h\log h + \ell \log \ell)$. The $\varepsilon = 0$ disjoint-support argument ($\log|S| + \log(q - |S|) \le 2\log(q/2)$ with equality iff $|S| = q/2$ and uniform on $S, A \setminus S$) is complete and exact.
- **Multipliers $\lambda, \kappa$ (`NOTE.md:96-99`):** For $0 < \varepsilon < 1/q$, $h > \ell > 0$, so $\lambda = \log(h/\ell)/(h-\ell) > 0$ and $\kappa = -\log h - 1 - \lambda\ell = -\log\ell - 1 - \lambda h$ (verified by subtracting: $\log(h/\ell) - \lambda(h-\ell) = 0$).
- **Global certificate $G(a, b) \le G(h, \ell)$ for all $a, b \ge 0$ (`NOTE.md:101-113`):**
  - For fixed $b \ge 0$ (including $b = 0$), $a \mapsto G(a, b) = -a\log a - (\kappa + \lambda b)a + \varphi(b) - \kappa b$ is continuous on $[0, \infty)$ and strictly concave ($\partial_{aa} G = -1/a < 0$), with unique global maximiser $a^*(b) = e^{-1-\kappa-\lambda b} > 0$ (so $a = 0$ is strictly suboptimal for every $b \ge 0$).
  - Substituting gives $G^*(b) = a^*(b) + \varphi(b) - \kappa b = e^{-1-\kappa-\lambda b} + \varphi(b) - \kappa b$, continuous on $[0, \infty)$.
  - On $(0, \infty)$, $G^{*\prime}(b) = -\lambda e^{-1-\kappa-\lambda b} - \log b - 1 - \kappa$ and $G^{*\prime\prime}(b) = \lambda^2 e^{-1-\kappa-\lambda b} - 1/b = b^{-1}(\lambda^2 e^{-1-\kappa} b e^{-\lambda b} - 1)$. Since $b e^{-\lambda b}$ strictly increases on $(0, 1/\lambda)$ and strictly decreases on $(1/\lambda, \infty)$ with limits $0$ at $0^+$ and $\infty$, $G^{*\prime\prime}$ has sign pattern $(-)$ or $(-, +, -)$ with at most two zeros $r_1 < r_2$.
  - $G^{*\prime}(0^+) = +\infty$ and $G^{*\prime}(+\infty) = -\infty$. If $G^{*\prime}(r_1) = 0$ or $G^{*\prime}(r_2) = 0$, the zero is shared by two adjacent strictly monotone pieces and leaves at most two distinct zeros total. Thus three distinct zeros necessarily satisfy $z_1 \in (0, r_1)$, $z_2 \in (r_1, r_2)$, $z_3 \in (r_2, \infty)$, where $G^{*\prime}$ crosses $+ \to -$, $- \to +$, $+ \to -$ respectively.
  - By definition of $\kappa, \lambda$: $a^*(\ell) = h$, $a^*(h) = \ell$, $G^{*\prime}(\ell) = -\lambda h - \log\ell - 1 - \kappa = 0$, $G^{*\prime}(h) = -\lambda \ell - \log h - 1 - \kappa = 0$, and $G^*(\ell) = G(h, \ell) = G(\ell, h) = G^*(h)$.
  - Rolle's theorem on $[\ell, h]$ gives a third distinct zero $z_2 \in (\ell, h)$, forcing $\ell = z_1 < z_2 < z_3 = h$ to be all the zeros of $G^{*\prime}$.
  - Hence $G^*$ strictly increases on $[0, \ell]$ (using continuity of $G^*$ at $b = 0$, so $G^*(0) < G^*(\ell)$ — boundary $b = 0$ is excluded), strictly decreases on $[\ell, z_2]$, strictly increases on $[z_2, h]$, and strictly decreases on $[h, \infty)$. Thus $\max_{b \ge 0} G^*(b) = G^*(\ell) = G^*(h)$, attained uniquely at $b \in \{\ell, h\}$, and hence $G(a, b) \le G(h, \ell)$ for all $a, b \ge 0$ with equality iff $(a, b) \in \{(h, \ell), (\ell, h)\}$. Completely rigorous.
- **Conclusion and uniqueness (`NOTE.md:115-118`):** For feasible $p, r$, $\sum_i G(p_i, r_i) = H(p) + H(r) - 2\kappa - \lambda \varepsilon \le q G(h, \ell) = H(p^*) + H(r^*) - 2\kappa - \lambda \varepsilon$. Equality forces every $(p_i, r_i) \in \{(h, \ell), (\ell, h)\}$; if $n$ coordinates equal $(h, \ell)$, then $\sum p_i = nh + (q-n)\ell = 1 = (q/2)(h+\ell)$ gives $(n - q/2)(h - \ell) = 0 \implies n = q/2$, so $(p, r) = (p^*, r^*)$ up to a permutation of $A$. Exact.

---

### 3. Odd-$q$ Section (`NOTE.md:120-131`)

- **$\varepsilon = 0$ exact value (`NOTE.md:122`):** For odd $q \ge 3$, disjoint nonempty supports $S, T$ satisfy $|S||T| \le |S|(q - |S|) \le (q-1)(q+1)/4$, with equality iff $|S| = (q \mp 1)/2$, $T = A \setminus S$, and $p, r$ uniform on $S, T$. Exact value $\log((q-1)/2) + \log((q+1)/2)$ is correct.
- **Strict upper bound (`NOTE.md:123-125`):** Mathematically valid: the Claim in Theorem 2 does not use parity of $q$, and algebraically $q G(h, \ell) = q(\varphi(h) + \varphi(\ell) - \kappa(h+\ell) - \lambda h\ell) = -q(h\log h + \ell\log\ell) - 2\kappa - \lambda\varepsilon$ uses only $q(h+\ell) = 2$ and $qh\ell = \varepsilon$. Equality would require $n = q/2 \notin \mathbb{Z}$, so $H(p)+H(r) < -q(h\log h + \ell\log\ell)$ strictly, and by compactness of the feasible set the maximum is strictly smaller ("not tight"). However, `NOTE.md:115-116` only evaluated $q G(h, \ell)$ via $(p^*, r^*)$, which does not exist for odd $q$; the direct algebraic evaluation of $q G(h, \ell)$ should be stated explicitly so the odd-$q$ bound does not lean on $(p^*, r^*)$.
- **Honesty about two-block numerics & dangling reference (`NOTE.md:126-129`):** The text honestly states that two-block optimality is numerics only, NOT proved, and OPEN, and correctly notes that stationary points can have three pair types (indeed the third zero $z_2 \in (\ell, h)$ of $G^{*\prime}$ is the diagonal fixed point $a^*(z_2) = z_2$). **Defect (`NOTE.md:129`):** "which **the** second-order argument does not exclude" is a dangling reference — Theorem 2 uses a duality certificate, not a second-order argument, and no second-order argument for $\varepsilon < 1/q$ appears in `NOTE.md`.
- **Misplaced bullet (`NOTE.md:130-131`):** The numerical checks for Theorem 2 ($q = 2, 4, 6, 8$, all even) are placed under `## Odd q, ε < 1/q (partial)` rather than in a Remarks section after Theorem 2, and `code/check_certificate.py` is not named on line 131.

---

### 4. Cross-File Consistency, Scope, Conventions, and Credit

- **False uniqueness omission in `CITATION.cff:12`:** States Theorem 1's maximum is `attained only at p = r = that law`, omitting **"up to permutation"** (which is false for all $\varepsilon > 1/q$, where $q$ permutations attain the maximum). Also `CITATION.cff:12,16-17` uses `p` and `r` without ever defining them as the laws of $X, Y$.
- **Imprecise attainment wording in `README.md:15`:** "and $Y$ is $X$ with the halves swapped" conflates independent random variables with their laws (should be "and $P(Y = i)$ swaps the two halves" or "$r$ is $p$ with the halves swapped").
- **Missing $q \ge 2$ condition in `README.md` and `CITATION.cff`:** `README.md:8,14-16` and `CITATION.cff:10-18` omit $q \ge 2$ (and $1/q \le \varepsilon \le 1$, $0 \le \varepsilon < 1/q$). At $q = 1$, $\beta = (1-\alpha)/(q-1)$ divides by zero and $\log((q-1)/2)$ is undefined.
- **Natural logarithm and $0 \log 0 = 0$ conventions:** `README.md:18` states natural logarithms; `NOTE.md` delays "Logarithms are natural" until line 96 (after Theorem 1's proof already uses it) and notes $0 \log 0 = 0$ only for Theorem 1 at $\varepsilon = 1$ (`NOTE.md:27`), even though Theorem 2 also needs it at $\varepsilon = 0$ (`NOTE.md:90`).
- **Novelty / credit / AI disclosure:**
  - Attribution to Nikita (MO 293913, CC BY-SA 3.0) and disclaimer of priority for Step 3 with pointer to Harremoës–Topsøe (2001, not yet checked) are consistent and honest across all three files.
  - **Ambiguous referee disclosure (`NOTE.md:6-7`, `README.md:14-15,49,56-57`, `CITATION.cff:18-19`):** "one independent referee (Fable)" / "Fable refereed both theorems" does not state whether Fable is a human referee or an AI agent/model. Placing it inside §5 ("Authorship, AI disclosure, license") without clarifying this is misleading to external readers.

---

### 5. Scripts Audit (`code/*.py`, `code/check_certificate.out`)

- **`code/check_certificate.py` and `code/check_certificate.out`:** Correctly computes $h, \ell, \lambda, \kappa$ (named `al`), $G(a, b)$, and $G(h, \ell)$ on $[0, 3]^2$ plus a log-spaced grid near $0$ for $q \in \{2, 4, 6, 8\}$, asserts `G.max() <= g0 + 1e-12`, and matches `README.md:47`. The printed values for $(q=4, \varepsilon=0.15)$ (`2.340425`) and $(q=6, \varepsilon=0.1)$ (`3.151356`) match `NOTE.md:131`.
- **`code/search_eps_ge_1_over_q.py`:**
  - **Range mismatch with docs:** `NOTE.md:82` and `README.md:45` say `q ≤ 6`, but lines 12 and 20 run `q in [3,4,5,6,8,10]` (two-level) and `q in [3,4,5,6]` (SLSQP) — **$q = 2$ is never tested**.
  - **One-sided check / no failure detection (`line 31`):** `"DIFF" if best>hyp+1e-7 else ""` only flags if numerics exceeds `hyp`; if SLSQP fails on all 60 starts (`best == -1`) or stalls below `hyp`, nothing is flagged, and there is no `assert`.
  - **Unstabilized softmax (`line 26`):** `np.exp(z[:q])` does not subtract `z[:q].max()` (unlike `search_eps_lt_1_over_q.py:11`), risking overflow during unconstrained SLSQP line searches.
- **`code/search_eps_lt_1_over_q.py`:**
  - **Does not actually check Theorem 2 automatically:** `NOTE.md:130` says it "matches Theorem 2 for $q = 2, 4, 6$ at all tested $\varepsilon$", but the script never computes, prints, or asserts the Theorem 2 value $-q(h\log h + \ell\log\ell)$ for even $q$ (and its grid $\{0.2, 0.4, 0.6, 0.8\}/q$ only overlaps `check_certificate.py`'s grid $\{10^{-3}, 0.3/q, 0.6/q, 0.95/q\}$ at $0.6/q$, so a reader cannot even verify the other $\varepsilon$ values by comparing `.out` files).

---

## Required Fixes

1. **`CITATION.cff:12`:** Change `attained only at p = r = that law.` to `attained only at p = r = that law up to permutation.` (and define `p, r` as the laws of `X, Y`, plus state `q >= 2`, in `CITATION.cff:10-12`).
2. **`NOTE.md:14-15` & `NOTE.md:96`:** Move `Logarithms are natural` (and the convention `0 log 0 = 0`, needed at $\varepsilon = 1$ in Theorem 1 and $\varepsilon = 0$ in Theorem 2) up to the Notation block at `NOTE.md:14-15`, before Theorem 1's proof uses $\varphi'(t) = -\log t - 1$.
3. **`NOTE.md:28-29`:** Fix the boundary inaccuracies in `(the other root, admissible when ε ≤ 1/(q−1), gives a critical point that is not the maximum for q ≥ 3)`: specify $1/q < \varepsilon \le 1/(q-1)$ for non-maximality (at $\varepsilon = 1/q$ the two roots coincide and attain the maximum) and $1/q < \varepsilon < 1/(q-1)$ for being an interior critical point (at $\varepsilon = 1/(q-1)$ it is on the boundary, $\alpha_- = 0$).
4. **`NOTE.md:17`:** Rename `## Theorem` to `## Theorem 1 (ε ≥ 1/q)` to match `NOTE.md:6`, `NOTE.md:84`, `README.md`, and `CITATION.cff`.
5. **`NOTE.md:39-40`:** Briefly state that $H(u) > H(m)$ for $m \neq u$ so the strict inequality $H(m_t) > H(m)$ clearly covers $t = 1$ (when $\varepsilon = 1/q$).
6. **`NOTE.md:115-116` & `NOTE.md:123-124`:** Write the direct algebraic identity $q G(h, \ell) = -q(h\log h + \ell\log\ell) - 2\kappa - \lambda\varepsilon$ (from $q(h+\ell)=2$ and $qh\ell=\varepsilon$) so the odd-$q$ strict upper bound does not rely on the nonexistent $(p^*, r^*)$.
7. **`NOTE.md:129`:** Remove the dangling reference in `which the second-order argument does not exclude` (e.g., replace with `which a pairwise second-order check does not exclude` or `which we have not excluded`).
8. **`NOTE.md:130-131`:** Move the even-$q$ numerical checks for Theorem 2 out of `## Odd q, ε < 1/q (partial)` into a Remarks subsection after Theorem 2, and explicitly cite `code/check_certificate.py`.
9. **`README.md:8,14-16`:** Add $q \ge 2$ (and $1/q \le \varepsilon \le 1$, $0 \le \varepsilon < 1/q$) to the problem statement/table, and at `README.md:15` change `and Y is X with the halves swapped` to `and the law of Y swaps the two halves` (or `and P(Y = i) = ℓ on the first half and h on the second`).
10. **`NOTE.md:6-7`, `README.md:14-15,56-57`, `CITATION.cff:18-19`:** Explicitly disclose what "Fable" is (AI model/agent vs human reviewer) wherever it is cited as an independent referee.
11. **`NOTE.md:82`, `README.md:45`, `code/search_eps_ge_1_over_q.py:12,20,26,31`:** Either include $q = 2$ in `search_eps_ge_1_over_q.py` or update `NOTE.md:82` and `README.md:45` from `q ≤ 6` to `q = 3, …, 6`; stabilize `unpack(z)` at line 26 by subtracting `.max()`; check both directions `abs(best - hyp)` (and assert agreement) at line 31.
12. **`code/search_eps_lt_1_over_q.py:16-17`:** For even `q`, compute and print (and assert within tolerance) the Theorem 2 closed form `-q * (h * log(h) + l * log(l))` alongside `best[0]` so the script actually verifies the claim in `NOTE.md:130`.

