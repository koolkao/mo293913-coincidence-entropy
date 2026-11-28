# MathOverflow 293913: maximal H(X,Y) for independent X, Y with P(X = Y) = ε

Ming-Chih Kao (Stanford University), 28 November 2026. Written with Claude Code agents (see README §5).
Preliminary version 0.2.0 (v0.1.1: Harremoës–Topsøe read and credited; v0.2.0: Lean proof of Theorem 2, fixes
from the Astra 6.2 and Gemini 4 Neon pre-publication reviews).

**Scope.** Theorem 1 (ε ≥ 1/q, all q ≥ 2) and Theorem 2 (ε < 1/q, q even) are paper proofs. Three AI referees
(Fable, an Anthropic model; Astra 6.2; Gemini 4 Neon), run separately, found both CORRECT (reviews/). Odd q with
0 < ε < 1/q is OPEN (bounds only). Theorem 2 is checked in Lean 4 / Mathlib (Lean v4.33.1,
Mathlib 0df444a; axioms propext, Classical.choice, Quot.sound only; see §Lean); Theorem 1 is not in Lean.

Question (Nikita, MO 293913, 2018; CC BY-SA 3.0). X, Y independent with values in A = {0, …, q−1}, and
P(X = Y) = ε. What is the maximal entropy H(X, Y), and where is it attained? Hypothesis: the optimum is
P(X=0) = P(Y=0) = α, P(X=k) = P(Y=k) = (1−α)/(q−1) (k ≥ 1), with α² + (1−α)²/(q−1) = ε.
A comment notes the hypothesis cannot apply for ε < 1/q (identically distributed X, Y have P(X=Y) ≥ 1/q).

Notation: p = law of X, r = law of Y, ⟨p,r⟩ = Σ p_i r_i = P(X=Y), φ(t) = −t log t, H(p) = Σ φ(p_i).
By independence H(X,Y) = H(p) + H(r). q ≥ 2. Logarithms are natural, and 0 log 0 = 0.

## Theorem 1 (ε ≥ 1/q)

Let 1/q ≤ ε ≤ 1 and set

  α = (1 + √((q−1)(qε−1)))/q,  β = (1−α)/(q−1),  D_ε = (α, β, …, β).

Then α ≥ β, α² + (q−1)β² = ε, and for all laws p, r on A with ⟨p,r⟩ = ε,

  H(p) + H(r) ≤ 2 H(D_ε) = 2[−α log α − (1−α) log β],

with equality iff p = r = D_ε up to one and the same permutation of A.
So the asker's hypothesis is TRUE for every ε ≥ 1/q, with α the larger root (α ≥ 1/q) of the asker's equation.

## Proof

**Step 1 (symmetrisation).** Let m = (p+r)/2. By concavity of H, H(p) + H(r) ≤ 2H(m), with equality iff p = r
(φ is strictly concave). And Σ m_i² − ⟨p,r⟩ = |p − r|²/4 ≥ 0, so Σ m_i² ≥ ε.

**Step 2 (it suffices to treat Σ m² = ε exactly).** Let u be the uniform law (Σu² = 1/q ≤ ε) and
m_t = (1−t) m + t u. By concavity H(m_t) ≥ (1−t)H(m) + tH(u) ≥ H(m), and t ↦ Σ (m_t)_i² is continuous from
Σm² ≥ ε to 1/q ≤ ε, so some t has Σ(m_t)² = ε. Hence H(m) ≤ f(ε) := max{H(n) : n a law on A, Σ n_i² = ε}.
(The maximum exists: compact set, continuous H.) If Σm² > ε then t > 0 and m ≠ u, so H(u) > H(m) and
(1−t)H(m) + tH(u) > H(m) for every t ∈ (0, 1] (including t = 1, needed when ε = 1/q); hence H(m_t) > H(m), and
equality H(m) = f(ε) forces Σ m² = ε.

**Step 3 (the maximisers of f(c), 1/q < c < 1).** (c = 1/q: only u; c = 1: only point masses; both are D_c.)
Let n be a maximiser.

(a) *n has no zero coordinate.* Suppose n_j = 0. Case 1: n takes two distinct positive values a ≠ b at
coordinates 1, 2. For small t > 0 put v_j = t and choose v_1, v_2 = O(t) with v_1 + v_2 = −t and
a v_1 + b v_2 = 0 (solvable since a ≠ b). Then Σ v = 0, Σ n v = 0, so Σ(n+v)² = c + O(t²); restore the constraint
exactly by a move s·d with d = e_1 − e_2 (⟨n,d⟩ = a − b ≠ 0): the defect 2s(a−b) + 2s⟨v,d⟩ + 2s² + |v|² = 0 has a
root s = O(t²), and n + v + s d ≥ 0 for small t. The entropy changes by φ(t) + O(t) + O(t²) = t log(1/t) + O(t) > 0,
contradicting maximality. Case 2: n is uniform on its support S, |S| = k < q (c = 1/k). Put v_j = t,
v_1 = −t + s, v_2 = −s (1, 2 ∈ S; k ≥ 2 since c < 1). Then Σ v = 0 and
Σ(n+v)² − c = −2t/k + t² + (s−t)² + s², which vanishes for some s = √(t/k)(1 + o(1)). The entropy changes by
φ(t) + [φ(1/k − t + s) − φ(1/k)] + [φ(1/k − s) − φ(1/k)] = t log(1/t) + O(t) − (k/2)(2s²)(1 + o(1))
+ O(s³) = t log(1/t) + O(t) > 0 for small t (first-order terms: φ'(1/k)(−t + s − s) = O(t); Taylor remainder
O(s³) = O(t^{3/2}); feasibility 1/k − s > 0). Contradiction.

(b) *Lagrange.* So n lies in the open simplex; the constraint gradients 1 and 2n are independent (n ≠ u since
c > 1/q). Hence there are μ, ν with φ'(n_i) = −log n_i − 1 = μ + 2ν n_i for all i, i.e. g(n_i) = μ + 1 with
g(t) = −log t − 2ν t, a strictly convex function. So n takes at most two values, a > b (one value would mean
n = u). Since g(a) = g(b) and g is strictly convex, g'(a) > 0, i.e. −1/a − 2ν > 0.

(c) *Second order.* At an interior constrained maximum with linearly independent constraint gradients, the
Hessian of the Lagrangian L = H − μ Σ n − ν Σ n² is negative semidefinite on the tangent space
T = {v : Σ v = 0, Σ n_i v_i = 0} (standard second-order necessary condition). The Hessian is diagonal with
entries φ''(n_i) − 2ν = −1/n_i − 2ν. If two coordinates i ≠ j have n_i = n_j = a, then v = e_i − e_j ∈ T and
v^T ∇²L v = 2(−1/a − 2ν) > 0 by (b). Contradiction. So the larger value a is taken exactly once (and b occurs q − 1 ≥ 1 times):
n = (a, b, …, b) up to permutation, and a + (q−1)b = 1, a² + (q−1)b² = c, a > b give
a = (1 + √((q−1)(qc−1)))/q. A maximiser exists (Step 2), so f(c) = H(D_c), and D_c is the unique maximiser up to permutation.

**Step 4 (conclusion).** H(p) + H(r) ≤ 2H(m) ≤ 2f(ε) = 2H(D_ε). Equality forces p = r (Step 1), Σ m² = ε and
m a maximiser (Step 2), i.e. p = r = m = D_ε up to permutation (Step 3). Conversely p = r = D_ε gives
⟨p,r⟩ = Σ D_ε² = ε and equality. ∎

## Remarks

- The value: max H(X,Y) = −2[α log α + (1−α) log((1−α)/(q−1))], α as above.
- Step 3 (maximum entropy at fixed index of coincidence Σn²) is a known result: it is the upper arc in
  Theorem II.1 of P. Harremoës and F. Topsøe, Inequalities between entropy and index of coincidence derived from
  information diagrams, IEEE Trans. Inform. Theory 47(7) (2001) 2944–2960, doi:10.1109/18.959272 (we read it). For
  n ≥ 3 points, the boundary of the region {(IC(P), H(P))} consists of a lower cascade and an upper arc, and the
  upper arc is traced by the mixtures (1−s)U_n + sU_1 of the uniform law and a point mass, which are exactly the
  laws (α, β, …, β), α ≥ β. Their proof is topological (Section V), with an analytic route through a "lemma of
  replacement" (Sections III–IV). Our Step 3 is a short self-contained proof of this upper-arc statement (with
  uniqueness of the maximiser); we claim no priority for it. Harremoës–Topsøe do not treat pairs of independent
  variables with a constraint on P(X = Y), so Steps 1–2, Theorem 1 as a statement about H(X,Y), and Theorem 2 are
  not in their paper.
- ε < 1/q: see Theorem 2 (even q, complete) and the remarks after it (odd q).
- Numerical comparison for Theorem 1: code/search_eps_ge_1_over_q.py compares the formula with the best two-level
  laws (q = 2, …, 6, 8, 10) and with SLSQP over all (p, r) (60 starts; q = 2, …, 6), at interior ε, and asserts
  agreement to 1e-6 (finite numerical runs, not part of the proof).

## Theorem 2 (ε < 1/q, q even)

Let q be even, 0 ≤ ε < 1/q, and h, ℓ = (1 ± √(1 − qε))/q (so h + ℓ = 2/q, q h ℓ = ε, h > ℓ ≥ 0). Split A into
halves B₁, B₂ (|B₁| = |B₂| = q/2) and let p* = h on B₁, ℓ on B₂, and r* = ℓ on B₁, h on B₂. Then for all laws
p, r with ⟨p,r⟩ = ε,

  H(p) + H(r) ≤ H(p*) + H(r*) = −q (h log h + ℓ log ℓ),

with equality iff (p, r) = (p*, r*) up to a permutation of A. (ε = 0: ℓ = 0, value 2 log(q/2).)

**Proof (a duality certificate).** Let ε > 0 (ε = 0 is the disjoint-support case: H(p)+H(r) ≤ log|S|+log(q−|S|)
≤ 2 log(q/2) for S = supp p, since supp r ⊆ A∖S; equality iff |S| = q/2 and p, r are uniform on S and A∖S,
which is (p*, r*) with ℓ = 0). Put λ = log(h/ℓ)/(h − ℓ) > 0 and κ = −log h − 1 − λℓ;
then also κ = −log ℓ − 1 − λh (subtract: log(h/ℓ) = λ(h−ℓ)). Let

  G(a, b) = φ(a) + φ(b) − κ(a + b) − λ a b   (a, b ≥ 0).

*Claim: G(a,b) ≤ G(h,ℓ) = G(ℓ,h) for all a, b ≥ 0, with equality only at (h,ℓ) and (ℓ,h).* For fixed b, a ↦ G is
strictly concave, maximised at a*(b) = e^{−1−κ−λb} > 0 with value
G*(b) := max_a G(a,b) = e^{−1−κ−λb} + φ(b) − κb. Now G*'(b) = −λe^{−1−κ−λb} − log b − 1 − κ and
G*''(b) = λ² e^{−1−κ−λb} − 1/b, whose sign is that of λ² e^{−1−κ} b e^{−λb} − 1; since b e^{−λb} is unimodal,
G*'' is −, then possibly +, then − on (0,∞). So G*' is decreasing / increasing / decreasing, with
G*'(0+) = +∞ and G*'(∞) = −∞; hence G*' has at most three zeros z₁ ≤ z₂ ≤ z₃ and, if three distinct, z₁, z₃ are
local maxima and z₂ a local minimum of G* (a zero at a turning point of G*' does not change sign and leaves
at most two zeros in total, so three distinct zeros all lie inside different monotone pieces and are crossings). By the choice of κ, λ: a*(ℓ) = h and a*(h) = ℓ (that is the definition
of κ), and G*'(ℓ) = ∂_b G(h,ℓ) = φ'(ℓ) − κ − λh = 0, G*'(h) = 0. Also G*(ℓ) = G(h,ℓ) = G(ℓ,h) = G*(h) by the
symmetry of G. By Rolle, two distinct critical points with equal values force a third one strictly between them, so G*' has exactly the three zeros ℓ < z₂ < h, ℓ = z₁, h = z₃, which are the two local maxima;
G* increases on (0,ℓ), decreases on (ℓ,z₂), increases on (z₂,h) and decreases on (h,∞). So
max_{b ≥ 0} G*(b) = G*(ℓ) = G*(h), attained only at b ∈ {ℓ, h} (b = 0 is not a maximiser since G*' > 0 near 0),
and then only at a = a*(b). This proves the claim.

*Conclusion.* For feasible p, r: Σ_i G(p_i, r_i) = H(p) + H(r) − 2κ − λε, and Σ_i G(p_i,r_i) ≤ q G(h,ℓ). Directly,
q G(h,ℓ) = −q(h log h + ℓ log ℓ) − κ q(h+ℓ) − λ q h ℓ = −q(h log h + ℓ log ℓ) − 2κ − λε (using q(h+ℓ) = 2 and
qhℓ = ε only; parity is not used). So H(p) + H(r) ≤ −q(h log h + ℓ log ℓ), which p*, r* attain (they are feasible:
Σ p* = (q/2)(h+ℓ) = 1, ⟨p*,r*⟩ = q h ℓ = ε). Equality forces every
pair (p_i, r_i) ∈ {(h,ℓ), (ℓ,h)}; if n of them equal (h,ℓ), Σ p = n h + (q−n) ℓ = 1 = (q/2)(h+ℓ) gives
(n − q/2)(h − ℓ) = 0, so n = q/2. ∎

*Checks.* code/check_certificate.py checks G ≤ G(h,ℓ) on a finite grid of [0, 3]² (plus a log-spaced grid near 0)
for q = 2, 4, 6, 8, and code/search_eps_lt_1_over_q.py asserts, for even q = 2, 4, 6, that the best SLSQP value over
all (p, r) (80 starts) agrees with −q(h log h + ℓ log ℓ) to 1e-6 (finite numerical runs, not part of the proof).

## Odd q, ε < 1/q (partial)

- ε = 0: max = log((q−1)/2) + log((q+1)/2) (disjoint supports of sizes (q∓1)/2).
- Upper bound (0 < ε < 1/q): the certificate and the direct evaluation of q G(h,ℓ) above do not use parity (the
  pair (p*, r*) does not exist for odd q): H(p) + H(r) < −q(h log h + ℓ log ℓ) (strict: equality would need n = q/2). By compactness the maximum is strictly below this bound.
  (At ε = 0 directly: log((q²−1)/4) < 2 log(q/2).)
- Lower bound: any two-block configuration (sizes l, q − l; p and r constant on each block). The best candidates
  found by code/search_eps_lt_1_over_q.py (SLSQP over all (p, r), 80 random starts, four interior ε) for q = 3, 5
  appeared two-block at the printed precision; the script does not test this. NOT proved: stationary points can
  have three pair types (e.g. a single diagonal pair (z, z) next to (q−1)/2 pairs of each swapped type), which we
  have not excluded. OPEN.

## Lean

`MO293913Statement.lean` states Theorem 2 as `OMA.S_mo_293913.main`: for every even q > 0 and 0 ≤ ε < 1/q,
q·(η(h) + η(ℓ)) is the greatest element (`IsGreatest`) of the set of joint entropies
Σ_i Σ_j η(p_i r_j) (η = `Real.negMulLog`) over all laws p, r on `Fin q` with Σ p_i r_i = ε. `MO293913.lean`
proves it (`OMA.solution`) along the lines above: the joint entropy splits as H(p) + H(r); the case ε = 0 by the
tangent-line bound at 2/q; for ε > 0 the certificate G ≤ G(h,ℓ), with the one-variable step done by the mean
value theorem and the fact that {b : G*''(b) > 0} is an interval; and the explicit maximiser for attainment.
`Check.lean` restates the bound and its attainment without the statement file's set (`MO293913Check.theorem2`).
The same statement and proof were also prepared in the Left to Solve house format (problem mo-293913). The uniqueness of the
maximiser is not in Lean.

