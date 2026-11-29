# MathOverflow 293913: maximal H(X,Y) for independent X, Y with P(X = Y) = ε

Ming-Chih Kao, 28 November 2026. Written with Claude Code agents (see README §5).
Preliminary version 0.8.1 (v0.8.1: Corollary 3.2, every odd q with 7 ≤ q ≤ 121; v0.8.0: Theorem 6, (H2) and (H4) for every odd q ≥ 7, computer-assisted; v0.7.1: fixes from the Astra 6.2 and Gemini 4 Neon reviews of v0.5.0–v0.7.0, see below; v0.7.0: Theorem 5 and Corollary 5.1, q = 5 computer-assisted; v0.6.0: the end ranges, Corollary 3.1 for every 0 < ε < 1/q; v0.5.0: Theorem 4 and Corollary 4.1, q = 3 computer-assisted; v0.1.1: Harremoës–Topsøe read and credited; v0.2.0: Lean proof of Theorem 2, fixes
from the Astra 6.2 and Gemini 4 Neon pre-publication reviews; v0.3.0: Theorem 3; v0.4.0: Corollary 3.1; v0.4.1:
fixes from the Astra 6.2 and Gemini 4 Neon reviews of v0.4.0).

**Scope.** Theorem 1 (ε ≥ 1/q, all q ≥ 2) and Theorem 2 (ε < 1/q, q even) are paper proofs. Three AI referees
(Fable, an Anthropic model; Astra 6.2; Gemini 4 Neon), run separately, found both CORRECT (reviews/). Theorem 3
(odd q, 0 < ε < 1/q, conditional on four inequalities (H1)–(H4)) is a paper proof; Corollary 3.1 is
computer-assisted (FLINT/Arb ball arithmetic): for q ∈ {7, 9, 11, 13, 15, 21, 31, 41, 61, 101} and
every 0 < ε < 1/q (v0.6.0; v0.4.0 had 1.00000004·10⁻⁸ ≤ qε ≤ 0.9999) the maximisers are exactly the balanced two-block
layout and its mirror, up to a common permutation. So for these ten q MO 293913 is answered for every ε (end ranges, v0.6.0: Lemma C computer-assisted, Lemma T a paper proof; Fable: CORRECT WITH MINOR FIXES, applied, reviews/fable-end-ranges.md). Fable refereed both (CORRECT WITH MINOR FIXES, applied); Astra 6.2 and Gemini 4 Neon reviewed the v0.4.0
package and found both CORRECT (their fixes are applied in v0.4.1). Theorem 4 (q = 3) reduces the problem to a
priced problem and a certified statement (C); Corollary 4.1 (computer-assisted, FLINT/Arb) settles q = 3 for
9.18·10⁻⁷ ≤ 3ε ≤ 0.8416 (Fable: CORRECT WITH MINOR FIXES, applied). Theorem 5 (q = 5, v0.7.0) is the same priced-problem method with a structure lemma (at most three values, Rolle test);
Corollary 5.1 (computer-assisted) settles q = 5 for 6.82·10⁻¹² ≤ 5ε ≤ 0.9942 (Fable: CORRECT WITH MINOR FIXES, applied, reviews/fable-theorem5.md). Astra 6.2 and Gemini 4 Neon reviewed the v0.5.0–v0.7.0 additions (reviews/prepub-v070-*.md); both found one rounding-direction defect in the q = 3 certifier (fixed in v0.7.1, runs redone with the same results) and otherwise only wording and reporting issues (fixed). Theorem 6 (v0.8.0, computer-assisted; Fable: CORRECT WITH MINOR FIXES, applied) proves (H2) and (H4) for every
odd q ≥ 7 and every 0 < ε < 1/q, so for any other odd q only (H3) remains. Corollary 3.2 (v0.8.1, computer-assisted) settles every odd q with
7 ≤ q ≤ 121 and every 0 < ε < 1/q (per-q runs of the same programs). OPEN: odd q ≥ 123 ((H3) only), and the q = 3 and q = 5 end ranges. Theorem 2 is checked in Lean 4 / Mathlib
(Lean v4.33.1, Mathlib 0df444a; axioms propext, Classical.choice, Quot.sound only; see §Lean); Theorems 1 and 3 are
not in Lean.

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
- ε < 1/q: see Theorem 2 (even q, complete), Theorem 3 and Corollary 3.1 (odd q, partial).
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
  (Superseded in v0.3.0 by Theorem 3 below, which excludes three-type layouts whenever its hypotheses hold.)

## Theorem 3 (ε < 1/q, q odd): a counting certificate

Notation as before: φ(t) = −t log t (φ(0) = 0), F(p, r) = H(p) + H(r), feasible means p, r are laws on
A = {0, …, q−1} with ⟨p, r⟩ = ε. Let q = 2m + 1 ≥ 3 and 0 < ε < 1/q.

**Balanced layout.** A *balanced two-block layout* is a feasible pair Z = (p, r) in which m coordinates carry
the pair T₁ = (x₁, y₁) and the other m + 1 coordinates carry T₃ = (x₃, y₃), all four numbers positive. It is a
*KKT layout* if there are reals α, β, λ with

  φ'(x_k) = α + λ y_k,  φ'(y_k) = β + λ x_k   (k = 1, 3),  φ'(t) = −log t − 1.        (K)

Put G(a, b) = φ(a) + φ(b) − αa − βb − λab for a, b ≥ 0, and G₁ = G(T₁), G₃ = G(T₃).

**Theorem 3.** Let Z be a balanced KKT layout such that

- (H1) λ > 0, x₁ > y₁ and x₃ < y₃;
- (H2) λ² x_k y_k < 1 for k = 1, 3;
- (H3) G₁ > G₃;
- (H4) G(s, s) < G₃ for every s ≥ 0.

(The hypothesis ε < 1/q is not used in the proof; it is where balanced KKT layouts satisfying (H1)–(H4) occur.)
Then for every feasible (p, r), F(p, r) ≤ F(Z) = m[φ(x₁) + φ(y₁)] + (m + 1)[φ(x₃) + φ(y₃)], with equality iff
(p, r) is Z or its mirror Z' = (r_Z, p_Z) (m coordinates (y₁, x₁), m + 1 coordinates (y₃, x₃)), up to one and the
same permutation of A applied to p and r.

**Proof.** *Step 1 (the identity).* For every feasible (p, r),
Σ_i G(p_i, r_i) = F(p, r) − α − β − λε, since Σp_i = Σr_i = 1 and Σp_i r_i = ε. The same holds for the mirrored
function G'(a, b) := G(b, a) (it has α, β swapped, and the constant α + β + λε is symmetric). For Z itself,
Σ G = mG₁ + (m + 1)G₃.

*Step 2 (the profile G\*).* For fixed b ≥ 0, a ↦ G(a, b) is strictly concave on [0, ∞) with φ'(0+) = +∞ and
G → −∞ as a → ∞, so it has the unique maximiser a\*(b) = e^{−1−α−λb} > 0. Put
G\*(b) = max_a G(a, b) = G(a\*(b), b) = e^{−1−α−λb} + φ(b) − βb (using φ(a\*) = a\*(1 + α + λb)). Then
G\*'(b) = −λ e^{−1−α−λb} − log b − 1 − β and G\*''(b) = λ² e^{−1−α−λb} − 1/b. Since λ > 0, the sign of G\*'' is that of λ² e^{−1−α} b e^{−λb} − 1, and b e^{−λb} is unimodal, so G\*' is decreasing,
then possibly increasing, then decreasing, with G\*'(0+) = +∞ and G\*'(∞) = −∞; hence G\*' has at most three zeros.
The critical points of G in (0, ∞)² are exactly the points (a\*(b), b) with G\*'(b) = 0 (∂_a G = 0 forces
a = a\*(b), and then ∂_b G(a\*(b), b) = G\*'(b) by the envelope identity).

By (K), x_k = a\*(y_k) and G\*'(y_k) = ∂_b G(x_k, y_k) = 0 (k = 1, 3). Also y₁ ≠ y₃: since a\* is decreasing,
y₁ ≥ y₃ would give x₁ ≤ x₃, and then (H1) gives x₁ > y₁ ≥ y₃ > x₃ ≥ x₁, a contradiction. In fact y₁ < y₃ (the
same argument). By (H2), G\*''(y_k) = λ² x_k − 1/y_k < 0, so y₁ and y₃ are strict local maxima of G\*. Between
two strict local maxima G\* has a local minimum, which is a third zero y₂ ∈ (y₁, y₃) of G\*'. So the zeros of G\*'
are exactly y₁ < y₂ < y₃. (G\*' is strictly monotone on each of its at most three pieces, so each piece holds at most
one zero; a zero at a junction of pieces would have G\*'' = 0, impossible at y₁, y₃ by (H2), and at y₂ it would leave
fewer than three zeros. So G\*' changes sign at each zero, starting from G\*'(0+) = +∞.) Hence G\* increases on (0, y₁), decreases on (y₁, y₂), increases on (y₂, y₃) and decreases on
(y₃, ∞). Consequences:

- (a) G\* is continuous on [0, ∞) (so G\*(0) < G₁ as G\* increases on (0, y₁)), hence
  sup_{a,b ≥ 0} G = max_{b ≥ 0} G\*(b) = max(G₁, G₃) = G₁ by (H3), and G(a, b) = G₁ only at (a, b) = T₁ (G\*(b) = G₁ only at b = y₁, then a = a\*(y₁) = x₁).
- (b) every local maximum of G on (0, ∞)² is T₁ or T₃. (A local maximum (a₀, b₀) of G has a₀ = a\*(b₀) and is
  a critical point; b₀ ∈ {y₁, y₂, y₃}; at b₀ = y₂ the values G\*(b) = G(a\*(b), b) are larger on both sides, so
  (a\*(y₂), y₂) is not a local maximum.)

*Step 3 (the half-plane bound).* Let D = {(a, b) : 0 ≤ a ≤ b}. Claim: G ≤ G₃ on D, with equality only at T₃.
G is continuous on D and G(a, b) ≤ φ(a) − αa + φ(b) − βb → −∞ as a + b → ∞ (λab ≥ 0), so max_D G is attained, at
(a₀, b₀) say. If a₀ = 0 < b₀, then ∂_a G(0+, b₀) = +∞ and (t, b₀) ∈ D for small t > 0, so (a₀, b₀) is not a
maximiser; if a₀ = b₀ = 0, the same holds along (t, t), since d/dt G(t, t) = 2φ'(t) − α − β − 2λt → +∞. If
0 < a₀ < b₀, (a₀, b₀) is an interior point of D, hence a local maximum of G, hence T₁ or T₃ by (b); T₁ ∉ D by (H1),
so it is T₃ (and T₃ ∈ D by (H1)). If a₀ = b₀ > 0, then G(a₀, b₀) < G₃ by (H4), and T₃ ∈ D gives a larger value,
so this case does not occur. Hence max_D G = G₃, attained only at T₃.

By symmetry, G' ≤ G₃ on D' = {(a, b) : 0 ≤ b ≤ a}, with equality only at (y₃, x₃), and G' ≤ G₁ everywhere, with
equality only at (y₁, x₁).

*Step 4 (counting).* Let (p, r) be feasible, k = #{i : p_i > r_i} and j = #{i : p_i < r_i}. Since k + j ≤ q = 2m + 1,
min(k, j) ≤ m. If k ≤ m: the q − k coordinates with p_i ≤ r_i lie in D, so by Step 3 and (a),
Σ_i G(p_i, r_i) ≤ kG₁ + (q − k)G₃ ≤ mG₁ + (m + 1)G₃ (using G₁ > G₃ and k ≤ m). If j ≤ m, the same bound holds for
Σ_i G'(p_i, r_i), using D'. In both cases Step 1 gives F(p, r) ≤ α + β + λε + mG₁ + (m + 1)G₃ = F(Z).

*Equality.* Suppose F(p, r) = F(Z) and k ≤ m. Then every inequality above is an equality: k = m (as G₁ > G₃), each of
the m coordinates with p_i > r_i has G(p_i, r_i) = G₁, i.e. (p_i, r_i) = T₁ by (a), and each of the other m + 1
coordinates lies in D with G = G₃, i.e. equals T₃ by Step 3. So (p, r) is Z up to a permutation. If j ≤ m, the same
argument with G' gives the mirror Z'. Conversely Z and Z' are feasible with value F(Z). ∎

**Remarks.**

1. Theorem 3 uses integrality (coordinates are counted as integers) through the count min(k, j) ≤ m; the separable
   certificate of Theorem 2 alone cannot (its measure relaxation is optimised by the unrealisable half/half split).
   It also excludes, in one stroke, three-type layouts and unbalanced block sizes. It does not use the
   structure results (at most three pair types, the middle one at most once).
2. (H4) is necessary for this proof scheme (not for the conclusion): a diagonal point (s, s) is its own mirror, so a superlevel
   set {G > G₃} containing it cannot be separated from its mirror.
3. Normal form. At a critical point of G, λG = u + v + uv with (u, v) = λ·(a, b) (substitute
   φ(a) = a(1 + α + λb), φ(b) = b(1 + β + λa)). For λ > 0 the diagonal function s ↦ G(s, s) is strictly concave, with
   d/ds G(s, s) → +∞ as s → 0+, and its maximum is at the unique s > 0 with −log s = 1 + (α + β)/2 + λs, where λG(s, s) = 2w + w², w = λs; equivalently
   w e^w = √(AB) with A = λe^{−1−α}, B = λe^{−1−β}. So (H4) reads (1 + w)² < (1 + u₃)(1 + v₃).

### Where the hypotheses of Theorem 3 hold (numerics, v0.3.0)

Z is taken to be the best balanced two-block layout (m copies of T₁, m + 1 of T₃), computed to 40 digits with
mpmath; α, β, λ come from (K) (`code/odd_hypotheses.py`). These are high-precision evaluations at grid points,
**not interval-certified**.

- q = 7, 9, 11, 13, 15, 21, 31, 41, 61, 101: (H1)–(H4) hold at all 105 grid points
  ε·q ∈ {0.001, 0.002, 0.005, 0.01, 0.02, …, 0.99, 1 − 10⁻³, 1 − 10⁻⁴, 1 − 10⁻⁵}. The smallest ratio
  [G₃ − max_s G(s,s)]/(G₁ − G₃) occurs as ε → 1/q: 0.026 (q = 7), 0.13 (q = 9), 0.24 (q = 11), 0.36 (q = 13),
  0.48 (q = 15), 5.8 (q = 101), growing with q; max_k λ²x_k y_k → 1 only as ε → 1/q (the three roots merge there).
- q = 3 and q = 5 (`code/odd_hypotheses_q35.out`, same grid): (H1)–(H3) hold at every grid point, and (H4) is
  violated at every grid point with ε·q ≥ 0.02 for q = 3 (101 of 105 points; the ratio is −0.1111 at
  ε·q = 1 − 10⁻⁵, near the limit −1/9) and with ε·q ≥ 0.1 for q = 5 (93 of 105; ratio −0.064 at 1 − 10⁻⁵). These are
  grid observations, not a proved failure range. Where (H4) fails, Theorem 3 says nothing, and by Remark 2 no
  argument of this form can work.

Consequence (conditional on the numerics): for the listed q (7 ≤ q ≤ 101) and every grid ε, the maximum
is the balanced two-block layout, attained only at Z and its mirror. Corollary 3.1 below proves this for every ε with
1.00000004·10⁻⁸ ≤ qε ≤ 0.9999, and (v0.6.0, Lemmas C and T) for the end ranges too, so for every 0 < ε < 1/q. To settle all odd q ≥ 7 one would have to prove (H2), (H3) and (H4) (Theorem 3 uses all of them;
(H1) is automatic, see below) for all ε and all m ≥ 3; near ε = 1/q a normal-form expansion reduces (H4) to
m² − 2m − 2 > 0 (Fable's and Gemini 4 Neon's brainstorms; confirmed by the exact coefficients in Lemma C below).

### Exhaustive layout scans (q = 3, 5, 7, 9)

`code/odd_scan.c` (C; `cc -O3 odd_scan.c -lm`) works in p-space: for fixed p the best r is the Gibbs law
r_i ∝ e^{−λp_i}, so V(ε) = max_p [H(p) + inf_λ (log Σ_i e^{−λ p_i} + λε)] (exact, by convex duality). If
min_i p_i < ε < max_i p_i the infimum is attained at a finite λ (the Gibbs law). If min_i p_i = ε it is the limit
λ → +∞, with r uniform on the coordinates attaining the minimum (H(r) = log #argmin p). The scan skips this boundary
case (it treats min_i p_i ≥ ε as infeasible), and it also uses a finite bracket for log λ and finite grids; it is
numerical evidence, not a proof. By the
structure results p has at most three distinct values. (Sketch, not refereed: at a maximiser all p_i, r_i > 0, and
Lagrange gives p_i = A e^{−λ r_i}, r_i = B e^{−λ p_i} with λ > 0 (Chebyshev's sum inequality), so the pairs are
intersections of two decreasing exponential curves, at most three; the second-order condition on e_i − e_j for two
equal pairs needs λ²p_i r_i ≤ 1, which fails at the middle intersection, so the middle pair occurs at most once.
These results are used only for q ≥ 5.) The scan evaluates every two-type layout (k, q − k) (1-D grid of 4·10⁵ points
plus golden-section refinement) and every three-type layout (n₁, 1, n₃) (2-D grid), at ε·q = j/12, j = 1, …, 11, for q = 3, 5, 7, 9
(grid 1500²; 44 rows, Python prototype), and at ε·q = j/24 for q = 3, 5 (all 23) and q = 7 (16 of 23)
(grid 2000²; 62 rows, OCaml port); the rows are in `code/odd_scan.out`. `code/odd_scan.c` is the C version of the
same scan (it reproduces the q = 5 rows to all printed digits). Result in all 106 rows: the best layout is always two-block with block sizes
(m, m + 1); unbalanced block sizes lose by clear margins (e.g. q = 5, ε·q = 1/12: 0.29 for sizes (1, 4)); no
three-type layout exceeds the best two-block value (the three-type supremum is approached only as the middle type
merges into an outer one). For q = 3 this is a scan of the whole 2-simplex of p, with no structure result needed.
Grid resolution limits these checks (they are not proofs), and near ε = 1/q the q = 3 landscape is extremely flat:
the gap to the best three-type layout is O((1/q − ε)³) there.

### Certified ranges (v0.4.0): Theorem 3 made unconditional for ten odd q

**Parametrisation.** Put θ = m/q and use scaled values P = qx, R = qy. A balanced layout with T₁ on m
coordinates and T₃ on m + 1 coordinates satisfies θP₁ + (1 − θ)P₃ = 1 = θR₁ + (1 − θ)R₃, so for a > 0, b > 0:

  P₁ = 1 + (1 − θ)a,  P₃ = 1 − θa,  R₁ = 1 − (1 − θ)b,  R₃ = 1 + θb,  with 0 < a < 1/θ, 0 < b < 1/(1 − θ).

Then q·⟨p, r⟩ = θP₁R₁ + (1 − θ)P₃R₃ = 1 − θ(1 − θ)ab, and x₁ > y₁, x₃ < y₃ hold automatically. Subtracting the
two k-equations in (K) shows that (K) has a solution (α, β, λ) iff log(x₁/x₃)/(y₃ − y₁) = log(y₃/y₁)/(x₁ − x₃),
i.e. iff

  g_θ(a) = g_{1−θ}(b),  where g_t(x) = x log[(1 + (1 − t)x)/(1 − tx)].

Then λ = q log(P₁/P₃)/b > 0, and α, β are fixed by the k = 1 equations. Both g's are strictly increasing from 0
to ∞ on their domains. So for each a ∈ (0, 1/θ) there is exactly one b = b(a), and b(a) is continuous and
increasing. With L = log(P₁/P₃)/b (= λ/q), u_k = λx_k = LP_k and v_k = LR_k, the hypotheses read:

- (H1) holds automatically;
- (H2) is u_k v_k < 1;
- (H3) is (1 + u₁)(1 + v₁) > (1 + u₃)(1 + v₃), since λG = u + v + uv at the roots;
- (H4) is (1 + w)² < (1 + u₃)(1 + v₃), where w + log w = (log(u₃v₃) + u₃ + v₃)/2 (Remark 3).

**Certificate.** `code/odd_certify.c` (C with FLINT/Arb ball arithmetic at 192 bits; build with
`cc -O2 odd_certify.c -lflint -lmpfr -lgmp -lm`) covers an a-range by boxes [a₀, a₁]:

- On each box, b is enclosed in [b_l, b_u], with b_l < b(a₀) and b_u > b(a₁), each certified by the sign of
  g_{1−θ}(b) − g_θ(a) evaluated in ball arithmetic.
- θ = m/q and 1 − θ enter as rigorous 192-bit ball enclosures.
- Each margin M(a) (1 − u_k v_k, the H3 difference, the H4 difference) is shown positive on the box, either by
  direct enclosure or by the mean-value form M(mid) + M'(box)·[a₀ − mid, a₁ − mid]. M' comes from forward-mode
  differentiation in ball arithmetic, using b'(a) = g_θ'(a)/g_{1−θ}'(b(a)) and w' = c'w/(w + 1).
- The root w is enclosed by certified sign evaluations.
- Boxes that fail are bisected.

The map a ↦ qε(a) = 1 − θ(1 − θ)a b(a) is continuous and strictly decreasing. So by the intermediate value theorem, every ε between the certified end values
is attained by some certified a. The program prints the end values as outward-rounded decimals and accepts
the run (exit 0, "CERTIFIED") only if certified Arb comparisons give qε(a_lo) ≥ 9999/10000 and
qε(a_hi) ≤ 100000004/10¹⁶, the exact rational claim targets passed on the command line. The choice of the end points
a_lo, a_hi uses unverified double arithmetic, but only these certified comparisons are claimed. This gives:

**Corollary 3.1 (computer-assisted).** For q ∈ {7, 9, 11, 13, 15, 21, 31, 41, 61, 101} and every ε with
1.00000004·10⁻⁸ ≤ qε ≤ 0.9999, H(X, Y) is maximised exactly at the balanced two-block layout Z(a) with qε(a) = qε and at its
mirror, up to permutation, and nowhere else. The maximum value is

  2 log q − (1/q)[m(P₁ log P₁ + R₁ log R₁) + (m + 1)(P₃ log P₃ + R₃ log R₃)].

(The solution a is unique, since a ↦ a·b(a) is strictly increasing.)

Run log (`code/odd_certify.out`, regenerated for v0.4.1 with the committed source; 14-core machine shared with other
jobs, nice 15). Each run is `./odd_certify q 0.9999 1e-8 9999/10000 100000004/10000000000000000` and exits 0 with
"CERTIFIED", i.e. the certified comparisons qε(a_lo) ≥ 9999/10000 and qε(a_hi) ≤ 100000004·10⁻¹⁶ both succeeded.
The printed end values are rounded outward (12 significant digits):

| q | boxes | certified: q·ε(a_hi) ≤ (outward-rounded) | q·ε(a_lo) ≥ | time (s) |
|---|---|---|---|---|
| 7 | 401156 | 9.99999981223e-9 | 0.9999 | 428 |
| 9 | 205290 | 1.00000000373e-8 | 0.9999 | 181 |
| 11 | 171879 | 9.99999989714e-9 | 0.9999 | 121 |
| 13 | 154616 | 1.00000001922e-8 | 0.9999 | 232 |
| 15 | 143790 | 1.00000001119e-8 | 0.9999 | 145 |
| 21 | 126456 | 9.99999999236e-9 | 0.9999 | 179 |
| 31 | 143252 | 9.99999998024e-9 | 0.9999 | 160 |
| 41 | 165996 | 1.00000000606e-8 | 0.9999 | 254 |
| 61 | 200535 | 9.99999973494e-9 | 0.9999 | 203 |
| 101 | 253755 | 1.00000003242e-8 | 0.9999 | 156 |

The largest lower end is ≤ 1.00000003242·10⁻⁸ (q = 101). So every listed q is covered for
1.00000004·10⁻⁸ ≤ qε ≤ 0.9999 (some q also slightly beyond, by the table).

Not covered:

- the two end ranges qε < 1.00000004·10⁻⁸ and qε > 0.9999 (relative to the common interval). The (H4) margin tends to 0 as ε → 1/q, where the three roots
  merge, and the box count grows about tenfold per decade of 1 − qε. (v0.6.0: both end ranges are now covered by
  Lemmas C and T below.)
- other odd q ≥ 7;
- q = 3, 5, where (H4) is false.

### The end ranges (v0.6.0): Corollary 3.1 for every 0 < ε < 1/q

Notation of the previous subsection (θ = m/q, δ = 1 − 2θ = 1/q, P_k, R_k, g_t, b(a), L, u_k, v_k). Write the four
margins as M₀ = 1 − u₁v₁, M₁ = 1 − u₃v₃ ((H2)), M₂ = (1 + u₁)(1 + v₁) − (1 + u₃)(1 + v₃) ((H3)) and
M₃ = (1 + u₃)(1 + v₃) − (1 + w)² ((H4)), with w + log w = (u₃ + v₃ + log(u₃v₃))/2. Also y := g_θ(a) = g_{1−θ}(b).
qε(a) = 1 − θ(1 − θ)a b(a) is continuous and strictly decreasing on (0, 1/θ), with limits 1 as a → 0 and 0 as
a → 1/θ (then y → ∞, so b → 1/(1 − θ) and P₃, R₁ → 0, and qε = P₃ + R₁ − P₃R₁).

**The cusp ε → 1/q (a → 0).** All four margins tend to 0 there (the three roots of G\*' merge), which is why the
box count of `odd_certify.c` grows tenfold per decade of 1 − qε. Remove the removable singularities first. Put
λ_θ(x) = log((1 + (1 − θ)x)/(1 − θx)) = x κ(x), κ(x) = Σ_{n≥0} ℓ_{n+1} xⁿ, ℓ_n = (θⁿ − (θ − 1)ⁿ)/n (radius 1/(1 − θ)).
Since g_{1−θ}(x) = g_θ(−x), b = aB with B = B(a) the positive root of B² κ(−aB) = κ(a) (B(0) = 1; the left side is
increasing in B), and L = κ(a)/B. In these variables every margin is a real-analytic function of a on a
neighbourhood of [0, a₁], with no division by a.

**Lemma C (computer-assisted).** For each q ∈ {7, 9, 11, 13, 15, 21, 31, 41, 61, 101}, the four margins are
positive for every 0 < a ≤ a₁, and qε(a₁) ≤ 0.9999. Here a₁ is the IEEE double nearest 0.0207
(a₁ = 0.020699999999999999650…; the program prints it to 25 significant digits, and its checks use the exact
binary value).

*Certificate* (`code/odd_cusp.c`, FLINT 3 + Arb, 256 bits; `./odd_cusp q 0.0207 10 9999/10000`):
1. The Taylor coefficients c₀, …, c₉ of each margin at a = 0 are computed exactly in ℚ (fmpq_poly power-series
   Newton iterations for B and w; inside them κ is truncated at degree 10, which is exact modulo a¹¹ because its
   argument has no constant term, and κ(a) itself is needed only modulo a¹⁰). The program checks c_k = 0 exactly
   for k < v, where v = 2 for M₀, M₁ and v = 4 for M₂, M₃, and checks c_v > 0. The exact values are
   c₂(M₀) = (m + 2)/(6q), c₂(M₁) = (m − 1)/(6q), c₄(M₂) = 1/(24q) and c₄(M₃) = m²(m² − 2m − 2)/(24q⁴) for all ten q
   (and for q = 5). These are the leading terms predicted by the normal-form expansions of the Fable and Gemini 4
   Neon brainstorms; since v0.7.0 they are proved for every θ (the coefficients of a⁰, …, a^{v−1} vanish identically and the leading
   ones have these closed forms, as polynomials in θ) by the exact symbolic computation `code/cusp_symbolic.py`
   (sympy); Lemma C does not use this; for M₃ the sign is that of m² − 2m − 2, positive for
   m ≥ 3 and negative for m = 2 (q = 5: c₄ = −1/1875, so the program reports NOT CERTIFIED, as it should).
2. Taylor's theorem: M(a) = Σ_{k<10} c_k a^k + (M⁽¹⁰⁾(ξ)/10!) a¹⁰ with ξ ∈ (0, a). An enclosure R of M⁽¹⁰⁾(ξ)/10! for
   all ξ ∈ [0, a₁] is the 10th Taylor coefficient computed in ball arithmetic at the ball point A = [0, a₁]. Every
   operation is a ball power-series operation (mullow, div_series, log_series). κ is evaluated by Horner on its
   first 161 coefficients, plus a per-coefficient tail bound from the majorant
   Σ_{k>160} 2ρ^{k+1}x^k (ρ = 1 − θ; |ℓ_{k+1}| ≤ 2ρ^{k+1}/(k+1) ≤ 2ρ^{k+1}, as 1 − θ ≥ θ): coefficient j of the tail composed with a series X is at most
   T̂(X̂(1/2))·2^j, where X̂ is the majorant of X. The value enclosures of B (sign checks of B²κ(−aB) − κ(a) on A) and of
   w (sign checks of w + log w − s) are certified. Their higher Taylor coefficients come from the exact linear
   recursion: coefficient k of the defining equation is F_B(ξ, B₀)·B_k + r_k, with r_k depending only on B₀, …,
   B_{k−1}; the program checks that the ball for F_B excludes 0.
   This avoids the width doubling of ball Newton steps.
3. p(a) = Σ_{k=v}^{9} c_k a^{k−v} + R a^{10−v} is positive on [0, a₁] by ball evaluation, so M(a) = a^v p(a) > 0 for
   0 < a ≤ a₁.
4. qε(a₁) = 1 − θ(1 − θ)a₁²B(a₁) ≤ 9999/10000 by a certified comparison. (That every ε with 0.9999 ≤ qε < 1 then
   comes from some a ∈ (0, a₁] uses the monotonicity and the limit of qε(a) stated above; the program does not
   check them.)

The program prints CERTIFIED and exits 0 only if 1–4 all succeed. Run log `code/odd_cusp.out`: all ten q are
CERTIFIED, with a single box for each margin, |R| < 0.02 for every margin and q (a run summary: the positivity test
uses the full remainder ball, not this bound), and qε(a₁) ≈ 0.99989 < 0.9999.
`code/odd_cusp_direct.py` (mpmath, not part of the proof) cross-checks the ball formulas against the direct
formulas at sample points (test mode `CUSP_EVAL=a`).

**Lemma T (ε → 0; paper proof).** Let m ≥ 3, q = 2m + 1, θ = m/q, and let a ∈ (0, 1/θ) satisfy y = g_θ(a) ≥ 15. Then
(H2) and (H4) hold at Z(a). If moreover q ≤ 121, (H3) holds too.

*Proof.* Throughout, θ ∈ [3/7, 1/2). The numerical constants are certified in ball arithmetic by `code/tail_check.py`
(python-flint), which evaluates each bound at y = 15. Each bound is decreasing in y on [15, ∞), as noted where it is
used.
- (a) From a < 1/θ and P₁ < 1/θ, y = a log(P₁/P₃) < (1/θ) log(1/(θP₃)), so P₃ < e^{−θy}/θ ≤ (7/3)e^{−3y/7} < 0.00377.
  The same argument with b < 1/(1 − θ) and R₃ < 1/(1 − θ) gives R₁ < e^{−(1−θ)y}/(1 − θ) < 2e^{−y/2} < 0.00111. Put
  D = (1 − P₃)(1 − R₁) > 0.9951. From a = (1 − P₃)/θ and b = (1 − R₁)/(1 − θ), L = y/(ab) = θ(1 − θ)y/D.
- (H2): u₁v₁ = L²P₁R₁ < θ(1 − θ)y²e^{−(1−θ)y}/D² and u₃v₃ = L²P₃R₃ < θ(1 − θ)y²e^{−θy}/D². Both are at most
  y²e^{−3y/7}/(4D²) < 0.0918 < 1, since y²e^{−3y/7} decreases for y > 14/3.
- (H4): v₃ − v₁ = Lb = log(P₁/P₃) = log(u₁/u₃) gives s₀ := w + log w = (u₃ + v₁ + log(u₁v₃))/2. Here
  u₁ < (1 − θ)y/D, v₃ = θy(1 − θR₁)/D < θy/D, u₃ = LP₃ < (1 − θ)ye^{−θy}/D ≤ (4/7)ye^{−3y/7}/D and
  v₁ = LR₁ < θye^{−(1−θ)y}/D ≤ (1/2)ye^{−y/2}/D. So s₀ < log(y/2) + c with c = −log D + (u₃ + v₁)/2 < 0.01396.
  Also v₃ > θy (as 1 − θR₁ > 1 − R₁ ≥ D), so (1 + u₃)(1 + v₃) > 1 + θy. Put W\* = √(1 + θy) − 1. Since w ↦ w + log w is
  increasing, (H4) ⇐ w < W\* ⇐ s₀ < W\* + log W\*. W\* is increasing in θ, so take θ = 3/7. The function
  y ↦ W\* + log W\* − log(y/2) has derivative 3/(14W\*) − 1/y > 0, since 3y/14 + 1 > √(1 + 3y/7). At y = 15 it equals
  0.256… > c.
- (H3): M₂ = L[(1 + L)(a − b) − δy] (from P₁ − P₃ = a, R₁ − R₃ = −b, P₁R₁ − P₃R₃ = (a − b) − δab and Lab = y). With
  θ(1 − θ)(a − b) = δ − (1 − θ)P₃ + θR₁ and θ(1 − θ)[(a − b) − δab] = −θP₃ + (1 − θ)R₁ − δP₃R₁, this gives
  θ(1 − θ)M₂/L = δ − (1 − θ)P₃ + θR₁ + L(−θP₃ + (1 − θ)R₁ − δP₃R₁). Drop the two positive R₁ terms. Then
  (1 − θ)P₃ < (4/3)e^{−3y/7}, LθP₃ < θ(1 − θ)ye^{−θy}/D ≤ ye^{−3y/7}/(4D) and LδP₃R₁ ≤ (1/3)·LθP₃·0.00111 (δ/θ = 1/m).
  So M₂ > 0 as soon as δ > (4/3)e^{−3y/7} + (1 + 0.00037)ye^{−3y/7}/(4D). The right side is < 0.00825 < 1/121 at
  y = 15, and it decreases in y. ∎

(For larger q, (H3) at y ≥ 15 needs the cancellation between −θP₃ and (1 − θ)R₁, which this bound gives away. That
cancellation is not needed here.)

*Link to the certified range.* If qε(a) ≤ c := 1.00000004·10⁻⁸, then P₃ ≤ qε ≤ c (qε = P₃ + R₁(1 − P₃)), so
a = (1 − P₃)/θ > 2(1 − c) and P₁/P₃ ≥ 1/c. Hence y ≥ 2(1 − c) log(1/c) > 36 ≥ 15 (the comparison with 36 is certified in `tail_check.py`).

**Corollary 3.1 (v0.6.0, full range).** For q ∈ {7, 9, 11, 13, 15, 21, 31, 41, 61, 101} and every ε with
0 < ε < 1/q, H(X, Y) is maximised exactly at the balanced two-block layout Z(a) with qε(a) = qε and at its mirror,
up to one common permutation of the values, and nowhere else. The maximum value is given by the formula in
Corollary 3.1 above.

*Proof.* qε(a) is a continuous decreasing bijection (0, 1/θ) → (0, 1), so ε determines a unique a. If qε ≥ 0.9999,
then a ≤ a₁ (since qε(a₁) ≤ 0.9999 and qε is decreasing), and Lemma C applies. If 1.00000004·10⁻⁸ ≤ qε ≤ 0.9999,
the v0.4.0 run applies. If qε < 1.00000004·10⁻⁸, then y ≥ 15 by the link above, and Lemma T applies (q ≤ 101 ≤ 121).
In each case (H1)–(H4) hold ((H1) automatically), and Theorem 3 gives the claim. ∎

Together with Theorem 1 (ε ≥ 1/q) and ε = 0 (disjoint supports of sizes m and m + 1), this answers MO 293913 for these
ten values of q and every ε. The (H2) and (H4) parts of Lemma T hold for every m ≥ 3. The closed forms of the cusp leading
coefficients in step 1 hold for every m (`code/cusp_symbolic.py`, v0.7.0), so near ε = 1/q (H2)–(H4) hold for every
m ≥ 3 at leading order; Lemma C itself is a per-q computation.

*Remark on `q3_certify.c` (v0.5.0), from Astra's review of the one change in v0.5.0 that Fable had not refereed.* A box
whose certified upper bound on σ is ≤ 0 is accepted, because all its chamber points lie on the B-line. Astra found
this SOUND, and the published runs are unaffected. Such accepts are counted in the `fibB` counter (cnt[4]) together
with genuine B-fiber accepts, so the per-test counts printed in `q3_certify.out` merge the two kinds.

## Theorem 6 (v0.8.0, computer-assisted): (H2) and (H4) for every odd q ≥ 7

Notation of "Certified ranges" and "The end ranges": θ ∈ (0, 1), a ∈ (0, 1/θ), b = b(a), P_k, R_k, L, u_k = LP_k,
v_k = LR_k, y = g_θ(a); the balanced layout Z(a) with weight θ has m coordinates T₁ and m + 1 coordinates T₃ when
θ = m/q. Lemmas C and T and `odd_certify.c` are per-q computations. Here θ is a free parameter in [3/7, 1/2], which
contains m/q for every m ≥ 3.

**Lemma 6.1 (the weight is a function of (u₃, v₃) and one root).** Let Z(a) be the layout of weight θ, and s = v₃ − v₁.
Then s > 0,

  φ_{u₃,v₃}(s) = 0, where φ_{u,v}(s) := v(1 − exp(−u(eˢ − 1))) − s,     and     θ = (v₃ − u₃)/(s + u₃(eˢ − 1)).

*Proof.* s = L(R₃ − R₁) = Lb > 0. By (K), −log x_k − 1 = α + λy_k, so u_k = λx_k = λe^{−1−α}e^{−v_k}; likewise
v_k = λe^{−1−β}e^{−u_k}. Hence u₁ = u₃e^{v₃−v₁} = u₃eˢ and v₁ = v₃e^{u₃−u₁} = v₃exp(−u₃(eˢ − 1)), and
s = v₃ − v₁ = v₃(1 − exp(−u₃(eˢ − 1))). The weights give θu₁ + (1 − θ)u₃ = L = θv₁ + (1 − θ)v₃ (from
θP₁ + (1 − θ)P₃ = 1 = θR₁ + (1 − θ)R₃), so θ[(u₁ − u₃) + (v₃ − v₁)] = v₃ − u₃, with u₁ − u₃ = u₃(eˢ − 1). ∎

*Mirror.* (v₁, u₁) is the (u₃, v₃) of a layout of weight 1 − θ: with s′ = u₁ − u₃ one has e^{s′} = v₃/v₁, so
v₁(e^{s′} − 1) = s and u₁(1 − e^{−s}) = u₁ − u₃ = s′, i.e. φ_{v₁,u₁}(s′) = 0, and
(u₁ − v₁)/(s′ + v₁(e^{s′} − 1)) = (u₁ − v₁)/((u₁ − u₃) + (v₃ − v₁)) = 1 − θ.

**Margins as functions of a point.** (H4) ⇔ Q(u₃, v₃) > 0, where Q(u, v) = log(1 + u) + log(1 + v) − 2 log(1 + w) and
w + log w = (u + v + log(uv))/2 (Remark 3). (H2) for k = 3 ⇔ 1 − u₃v₃ > 0, and for k = 1 ⇔ 1 − u₁v₁ > 0, i.e. the
(H2) quantity of the mirrored point (v₁, u₁). None of these depends on θ.

**Theorem 6 (computer-assisted).** For every θ ∈ [3/7, 1/2) and every a ∈ (0, 1/θ), Z(a) satisfies (H2) (both k) and
(H4). In particular this holds for θ = m/q, for every odd q = 2m + 1 ≥ 7 and every 0 < ε < 1/q.

*Proof.* Fix θ ∈ [3/7, 1/2). Write M(a) for one of the three margins along a ↦ Z(a) (continuous in a).
- y ≥ 15: Lemma T, (H2) and (H4) parts. Their proof uses θ only through θ ∈ [3/7, 1/2) (the bounds e^{−θy}/θ ≤ (7/3)e^{−3y/7},
  1 − θ > 1/2, θ(1 − θ) ≤ 1/4, and W\* increasing in θ; the integrality step δ/θ = 1/m enters only the (H3) part), so they
  hold for every real θ ∈ [3/7, 1/2).
- 0 < a ≤ A₁ (Part C; A₁ is the double nearest 0.3): as Lemma C, but with θ ranging over a ball: the Taylor coefficients of M at a = 0
  of orders v, …, N − 1 (N = 20; those of order < v vanish identically in θ by `code/cusp_symbolic.py`) and the
  Lagrange remainder at the ball [0, A₁], computed with θ in each of 2832 adaptive boxes covering [3/7d, 1/2]
  (3/7d < 3/7 is the double nearest 3/7); the reduced polynomial is certified positive on [0, A₁]. The κ tail bound uses
  ρ = an upper bound of max(θ, 1 − θ) over the θ-ball, since |ℓ_{k+1}| ≤ 2 max(θ, 1 − θ)^{k+1}/(k+1).
- A₁ ≤ a, y ≤ 15 (Parts P and G, crossing argument). Suppose M(a′) ≤ 0 for some a′ ≥ A₁ with y(a′) < 15. Since
  M(A₁) > 0, the point a\* = min{a ∈ [A₁, a′] : M(a) ≤ 0} has M(a\*) = 0, a\* > A₁ and y(a\*) < 15. Let X = (u₃, v₃) for
  (H4) and (H2, k = 3), and X = (v₁, u₁) for (H2, k = 1), at a\*. Part P certifies that X ∈ DOM and (X₂ − X₁)/2 ≥ ρ = 0.1
  for every layout with a ≥ A₁, y ≤ 15, θ ∈ [3/7d, 1/2]. Part G covers DOM by boxes, and certifies on each box
  that r < ρ on the whole box (then the box holds no such X, by Part P), or that the margin (as a function of the point)
  is > 0, or is < 0, or that φ_{u,v}(s) > 0 for every (u, v) in the box and
  every s > 0 with (v − u)/(s + u(eˢ − 1)) in the weight range ([3/7d, 1/2], resp. [1/2, 4/7⁺] for the mirror). X lies in
  some box; r(X) ≥ ρ and the margin vanishes at X, so the last alternative holds there; but by Lemma 6.1 (or its mirror) X has a root
  s of φ_X with weight θ (resp. 1 − θ) in that range. Contradiction. ∎

**The certificate (`code/h4_free.c`, FLINT 3 / Arb, 256 bits).**
- Part P: boxes in (P₃, θ) over [P_c, 1 − θ_lo A₁] × [3/7d, 1/2] in 256 θ-strips, a = (1 − P₃)/θ; b enclosed by
  certified signs of g_{1−θ}(b) − g_θ(a); u₃ = LP₃, v₃ = LR₃, r = Lθ(a + b)/2 (mirror: v₁ = LR₁, u₁ = LP₁,
  r = L(1 − θ)(a + b)/2). A box is accepted if y > 15 on it or the enclosures lie in DOM with r ≥ ρ. The upper P₃ limit is padded upward
  (v0.8.0, referee fix) so that every a ≥ A₁ is covered despite rounding of 1 − θ_lo A₁. Below P_c = 10⁻⁷
  y > 15 holds (certified at P₃ = P_c on each strip; y decreases in P₃ at fixed θ).
- Part G: a 64 × 64 grid on DOM, bisected adaptively. Margin sign by the mean-value form
  Q(m) + ∇Q(box)·(box − m), ∂_uQ = 1/(1 + u) − w(1 + u)/(u(1 + w)²) (and in v), w enclosed by certified signs; (H2)
  sign directly. φ-test: D(s) = s + u(eˢ − 1) increases in s and u, so weight ∈ [θ_lo, θ_hi] forces s ∈ [s_a, s_b] with
  D(s_a; u_hi) < 2r_lo/θ_hi and D(s_b; u_lo) > 2r_hi/θ_lo (certified); on [s_a, s_b] the monotone lower bound
  φ ≥ v_lo(1 − exp(−u_lo(e^{s₀} − 1))) − s₁ on s-pieces [s₀, s₁] is certified positive.
- Runs (`code/h4_free.out`): (H4) and (H2, k = 3) with DOM = [0.002, 1.15] × [0.9, 8]; (H2, k = 1) with
  DOM = [10⁻⁵, 1.2] × [0.9, 10]; all CERTIFIED, 1.5–2.6 min each (the printed u-, v-ranges are hulls of enclosures, not true ranges). Negative controls: lowering the weight bound to
  0.42 or 0.40 for (H4) (below θ_c = 1 − 1/√3 ≈ 0.42265, where the cusp coefficient −3θ² + 6θ − 2 of (H4) vanishes) and
  to 0.32 for (H2, k = 3) (below 1/3) makes Part G fail, as it must: q = 5 (θ = 0.4) violates (H4), q = 3 violates both.

*Why it works.* Along the zero set {Q = 0} of the θ-free function Q, the weight of the layout through the point is
nearly constant: it decreases from θ_c = 1 − 1/√3 ≈ 0.42265 at the cusp (u, v) = (1, 1) to about 0.41 at y ≈ 6 (mpmath
scan, not part of the proof), so it stays below 3/7 ≈ 0.42857 with a margin of about 0.006. In the (a, θ)
coordinates of `odd_certify.c` the same fact is hidden by cancellation (the (H4) margin is O(a⁴), but the ball enclosure of
its θ-derivative over a box is only O(a) wide), which is why 2-D mean-value boxes in (a, θ) failed.

**Corollary 6.1.** For every odd q ≥ 7 and 0 < ε < 1/q, the conclusion of Corollary 3.1 (the balanced two-block layout
and its mirror are the only maximisers) holds as soon as (H3) holds at Z(a(ε)) ((H1) is automatic). (H3) is certified for
the ten q of Corollary 3.1. For q ≤ 121 the (H3) part of Lemma T covers y ≥ 15 and Lemma C's computation covers the cusp,
so a per-q run of `odd_certify.c` would settle any further q ≤ 121. Still OPEN: (H3) uniformly in q. Its cusp coefficient
(1 − 2θ)/24 = 1/(24q) tends to 0, and the margin vanishes identically at θ = 1/2, so the θ-free method does not apply
directly.

Referee: Fable (fresh context), CORRECT WITH MINOR FIXES (`reviews/fable-theorem6.md`). The one proof-critical item, a
possible rounding sliver just above a = A₁ at the upper P₃ limit of Part P, is fixed (padded limit) and all runs are redone.

**Corollary 3.2 (v0.8.1, computer-assisted).** For every odd q with 7 ≤ q ≤ 121 and every 0 < ε < 1/q, H(X, Y) is maximised
exactly at the balanced two-block layout Z(a) with qε(a) = qε and at its mirror, up to one common permutation of the
values, and nowhere else (maximum value as in Corollary 3.1).

*Proof.* For the ten q of Corollary 3.1 this is Corollary 3.1. For each of the other 48 odd q in [17, 121] the two programs of Lemma C and of the v0.4.0 runs were run with the same
arguments (`code/allq.out`; the statement and certificate of Lemma C apply verbatim to any odd q for which `odd_cusp.c`
prints CERTIFIED: its exact checks c_k = 0 (k < v) and c_v > 0 are done in ℚ for the given q), together with Lemma T:
- `./odd_cusp q 0.0207 10 9999/10000`: Lemma C for this q (all four margins > 0 for 0 < a ≤ a₁, qε(a₁) ≤ 0.9999);
- `./odd_certify q 0.9999 1e-8 9999/10000 100000004/10000000000000000`: (H1)–(H4) for 1.00000004·10⁻⁸ ≤ qε ≤ 0.9999
  (for q = 69 the run with the default end point missed the lower claim, qε(a_hi) being just above the target; it was
  rerun with epsq_lo = 0.99·10⁻⁸ and the same claim targets);
- Lemma T (a paper proof; `tail_check.py` is q-independent and is not rerun) for y ≥ 15, whose (H3) part needs q ≤ 121; the link qε ≤ 1.00000004·10⁻⁸ ⇒ y ≥ 15 does not depend on q.
Every run printed CERTIFIED and exited 0, except the superseded first q = 69 run (kept in the log); `code/allq_check.py`
checks the exact command lines, the exact CERTIFIED lines, the absence of NOT CERTIFIED/FAILED, two exit 0 lines and that
all 48 q are present. Then Theorem 3 applies as in the proof of Corollary 3.1 (full range). ∎

(Theorem 6 makes the (H2) and (H4) parts of these runs redundant; they are kept as an independent check.)

Referee: Fable (fresh context), CORRECT WITH MINOR FIXES for the scope argument and CORRECT for the v0.8.0 post-review
change to the κ tail bound of `h4_free.c` (ρ = an upper bound of max(θ, 1 − θ)); fixes (wording, the strict log check)
applied (`reviews/fable-corollary-3-2.md`).

## Theorem 4 (q = 3, computer-assisted): the priced problem

Notation as before; q = 3, A = {0, 1, 2}, φ(t) = −t log t, F(p, r) = H(p) + H(r). For λ ∈ ℝ and a law p put

  Φ_λ(p) = H(p) + log Σ_i e^{−λ p_i},  Ψ(λ) = max_p Φ_λ(p),  G_λ(p) = (e^{−λ p_i}/Σ_j e^{−λ p_j})_i (the Gibbs law).

**Lemma 4.1 (Gibbs variational principle).** For every law p, max_r [H(r) − λ⟨p, r⟩] = log Σ_i e^{−λ p_i}, attained
only at r = G_λ(p). Hence Ψ(λ) = max_{p,r} J_λ(p, r) with J_λ(p, r) = H(p) + H(r) − λ⟨p, r⟩, and (p, r) maximises J_λ iff
p maximises Φ_λ and r = G_λ(p). (Standard: H(r) − λ⟨p,r⟩ − log Z = −KL(r ‖ G_λ(p)).)

**Lemma 4.2 (weak duality).** If ⟨p, r⟩ = ε then F(p, r) = J_λ(p, r) + λε ≤ Ψ(λ) + λε, for every λ.

**Lemma 4.3 (Gibbs closure).** If p maximises Φ_λ, so does G_λ(p), and G_λ(G_λ(p)) = p. (By Lemma 4.1, (p, G_λ(p))
maximises J_λ; J_λ is symmetric, so (G_λ(p), p) maximises it too, hence G_λ(p) maximises Φ_λ and p = G_λ(G_λ(p)).)

**Certified statement (C).** Let Λ = [λ_lo, λ_hi] with 3 < λ_lo. For every λ ∈ Λ there are closed intervals I_A(λ) and I_B(λ) (constant on each slab of the certificate) such that: every maximiser of Φ_λ is, up to permutation,
p_A(t) = (1 − 2t, t, t) with t ∈ I_A(λ) ⊂ [0, 1/3) or with t ∈ I_B(λ) ⊂ (1/3, 1/2], where the function
ψ_λ(t) = Φ_λ(p_A(t)) is strictly concave on I_A(λ) and on I_B(λ).

**Theorem 4.** Assume (C) on Λ. For λ ∈ Λ let t_A(λ) be the maximiser of ψ_λ on I_A(λ) (it exists and is unique by step (i)
of the proof), p* = p_A(t_A(λ)), r* = G_λ(p*), and ε(λ) = ⟨p*, r*⟩. Then ε is continuous and non-increasing on Λ, and for every ε with
ε(λ_hi) ≤ ε ≤ ε(λ_lo) there is λ ∈ Λ with ε(λ) = ε; for each such λ the maximum of H(X, Y) over independent X, Y
with P(X = Y) = ε equals F(p*, r*) = Ψ(λ) + λε, and it is attained exactly at (p, r) = (p*, r*) and (r*, p*), up to one
common permutation of A. Here p* = (x₁, x₃, x₃), r* = (y₁, y₃, y₃) with x₁ > y₁, x₃ < y₃: the balanced two-block layout
(m = 1) and its mirror.

*Proof.* (i) The maximiser set. Fix λ ∈ Λ. Φ_λ is continuous on the simplex, so Ψ(λ) is attained. By (C) every maximiser is
a permutation of p_A(t) with t ∈ I_A ∪ I_B, and it maximises ψ_λ over [0, 1/2] (the line points are feasible). By strict
concavity, ψ_λ has at most one maximiser in I_A and at most one in I_B. A maximiser exists; if it lies in I_A, call it
p*; by Lemma 4.3, G_λ(p*) is a maximiser, and G_λ(p*) = (w₁, w₂, w₂) with w₁ < w₂ (as p*₁ > p*₂, since t < 1/3, and λ > 0), which is
the permutation of p_A(w₂) with w₂ ∈ (1/3, 1/2), so w₂ ∈ I_B. If the maximiser lies in I_B, the same argument gives one in
I_A. So, up to permutation, the maximisers of Φ_λ are exactly p* and G_λ(p*), and t_A(λ) is well defined.

(ii) Differentiability. Ψ(λ) = max over the compact set of laws (p, r) of the affine functions λ ↦ H(p) + H(r) − λ⟨p,r⟩.
By Danskin's theorem Ψ is convex with one-sided derivatives Ψ'_±(λ) = max/min of −⟨p, r⟩ over maximisers (p, r) of J_λ.
By (i) and Lemma 4.1 these are (σp*, σr*) and (σr*, σp*) (σ a permutation), all with ⟨p, r⟩ = ε(λ). So Ψ is
differentiable on Λ with Ψ' = −ε. A convex function's derivative is non-decreasing and has no jumps where it exists,
so ε is non-increasing and continuous on Λ, and the intermediate value theorem gives the covering claim.

(iii) Value and maximisers. Let ε(λ) = ε. (p*, r*) is feasible and F(p*, r*) = J_λ(p*, r*) + λε = Ψ(λ) + λε, which is
an upper bound for every feasible pair (Lemma 4.2). If (p, r) is feasible with F(p, r) = Ψ(λ) + λε, then J_λ(p, r) = Ψ(λ),
so p maximises Φ_λ and r = G_λ(p) (Lemma 4.1): p = σp* or σG_λ(p*) = σr*, and r = σr* or σG_λ(r*) = σp* (Lemma 4.3).

(iv) The layout. p* = (1 − 2t, t, t) with t < 1/3 gives x₁ = 1 − 2t > 1/3 > x₃ = t, and r* = (w₁, w₂, w₂) with
w₁ < w₂ gives y₁ = w₁ < 1/3 < y₃ = w₂. So x₁ > y₁ and x₃ < y₃: (p*, r*) is the balanced two-block layout with m = 1
(one coordinate (x₁, y₁), two coordinates (x₃, y₃)), and (r*, p*) is its mirror. ∎

### The certificate for (C) (`code/q3_certify.c`, FLINT/Arb, 128-bit balls)

Chamber p₁ ≥ p₂ ≥ p₃ (every law is a permutation of one in it). A-chart: p = (1 − 2t, t + s, t − s) with
0 ≤ s ≤ min(t, 1 − 3t); s = 0 is the line p_A(t), t ≤ 1/3 (one large coordinate). B-chart: p = (τ + σ, τ − σ, 1 − 2τ),
σ ≥ 0, with σ = 0 the line of permutations of p_A(τ), τ ≥ 1/3 (one small coordinate); τ = (1 − t + s)/2, σ = (1 − 3t − s)/2.

Fiber identity. At fixed t (fixed p₁),
  Φ_λ(t, s) − Φ_λ(t, 0) = −t K(s/t) + log(1 + ω(cosh λs − 1)),  K(u) = (1+u)log(1+u) + (1−u)log(1−u) = Σ_{k≥1} u^{2k}/(k(2k−1)),
  ω = 2/(2 + e^{−λ(1−3t)}),
(from φ(t+s) + φ(t−s) − 2φ(t) = −tK(s/t) and Σ e^{−λp_i} = e^{−λ(1−2t)} + 2e^{−λt}cosh λs). With log(1 + x) ≤ x:
  Φ_λ(t, s) − Φ_λ(t, 0) ≤ −Σ_k C_k s^{2k},  C_k = t^{1−2k}/(k(2k−1)) − ωλ^{2k}/(2k)!   (0 < s ≤ t).
C₁ > 0 ⇔ λ² t ω/2 < 1 (the (H2) quantity). The same identity holds in the B-chart with (t, s) → (τ, σ).

For each λ-slab Λ' = [l₀, l₁] ⊂ Λ (and sub-slabs chosen adaptively), with a reference point p_ref on the line and
I_A, I_B as above:
1. (line) ψ_λ'' < 0 on I_A and I_B (ball evaluation of ψ'' = −4/p₁ − 2/t + λ²(4w₁ + 2w₂ − 4(w₂ − w₁)²), using −4/p₁ − 2/t ≤
   −4/sup p₁ − 2/sup t so that I_A may start at 0 and I_B may end at 1/2), and ψ_λ(t) < ψ_λ(t_ref) for t ∈ [0, 1/2] ∖ (I_A ∪ I_B).
2. (2-D) every box of the chamber passes one of:
   FAR: Φ_λ < Φ_λ(p_ref) on box × Λ' (naive ball enclosure, or the mean-value form in (λ, t, s));
   FIBER (A or B): G₁ > 0 and G₁ + G₂ s₁² > 0 with G₁ = C₁, G₂ = C₂ − Σ_{3≤k≤8} max(0, −C_k) s₁^{2k−4} − T(s₁)/s₁⁴ (T a geometric
   bound of the dropped cosh terms), so that each box point off the line is strictly below its line point;
   STRIP: Φ_λ ≤ ψ_λ(t) + B with B = sup(−G₁x − G₂x²) over x = s² ∈ [s₀², s₁²], and ψ_λ(t) + B < Φ_λ(p_ref);
   STRIPC: the same B, but compared with the line maximum: ψ_λ(t_A) − ψ_λ(t) ≥ (κ/2) dist(t, [τ₀, τ₁])², where κ ≤ |ψ''| on I_A
   and t_A(λ) ∈ (τ₀, τ₁) for all λ ∈ Λ' (certified signs of ψ_λ' at τ₀, τ₁; ψ_λ' is decreasing on I_A, so its unique zero
   t_A lies between). Proof: ψ_λ'(t_A) = 0 and ψ_λ'' ≤ −κ on I_A give, by Taylor's theorem with integral remainder,
   ψ_λ(t_A) − ψ_λ(t) ≥ (κ/2)(t − t_A)² for t ∈ I_A (at an end point t = 0 or 1/2 by continuity). The same on I_B with its own κ, τ₀, τ₁.
A point that is not on a line is then either below Φ_λ(p_ref) ≤ Ψ(λ) or strictly below a line point, so it is not a
maximiser; and the line maximisers lie in I_A ∪ I_B by 1. This is (C).

### The runs (v0.5.0)

`code/q3_certify.out` holds three runs of the committed source (`cc -O2 q3_certify.c -lflint -lmpfr -lgmp -lm`;
`./q3_certify lam_lo lam_hi 1e-3`), on λ ∈ [3.2, 3.25], [3.25, 3.3] and [3.3, 30] (the end points are the same
decimal strings, hence the same doubles, so the pieces cover [3.2d, 30], where 3.2d = 3.2000000000000002 is the double
nearest 3.2; only the ε-range below is claimed). Each run printed CERTIFIED and exited 0. Each run also certifies
q·ε at its two ends: q·ε(30) ∈ [9.177065404184551·10⁻⁷ ± 9.0·10⁻²³] and q·ε(3.2d) ∈ [0.841604122140540 ± 5.4·10⁻¹⁶].
(v0.7.1: the three runs were redone after the fix of a rounding direction in STRIPC found by the Astra 6.2 and
Gemini 4 Neon reviews: the negative upper bound of ψ″ was converted to a double with ARF_RND_UP, which rounds away from
0, instead of ARF_RND_CEIL. The fixed runs certify the same ranges with the same end enclosures.) The per-slab intervals I_A, I_B, κ and the t_A brackets are
logged in `code/q3_slabs.log.xz` (from the v0.5.0 runs; a diagnostic log, not part of the certificate; the v0.7.1
fix changes κ by at most one unit in the last place of a double, below the 6 printed digits).

**Corollary 4.1 (computer-assisted).** For q = 3 and every ε with 9.18·10⁻⁷ ≤ 3ε ≤ 0.8416, H(X, Y) is maximised exactly
at the balanced two-block layout (one coordinate (x₁, y₁), two coordinates (x₃, y₃), x₁ > y₁, x₃ < y₃) and at its
mirror, up to one common permutation of the values, and nowhere else.

Remarks. (1) This proof does not use Theorem 3. That matters, because (H4) fails for q = 3, so no argument of the
Theorem 3 form can work there (Remark 2). The priced problem is a 2-D problem for each λ. The counting step is replaced by
the symmetry of Φ_λ and the Gibbs closure (Lemma 4.3). (2) Not covered: 3ε > 0.8416 and 3ε < 9.18·10⁻⁷ (prices roughly below 3.2 and above 30).
As λ ↓ 3 the landscape of Φ_λ becomes very flat. A ridge leaves p* with Φ_λ − Ψ(λ) ≈ −7.6·10⁻⁸ at distance 10⁻³
(λ = 3.1), so the λ-slabs must shrink. For λ ≳ 32, (1 − 2t) at the B-point drops below double resolution. Both end
ranges need an asymptotic argument. (3) q = 5: see Theorem 5 (v0.7.0), which reduces the 4-dimensional chamber to lines and 2-D families.

## Theorem 5 (q = 5, computer-assisted): the priced problem again

Notation of Theorem 4 with q = 5: Φ_λ(p) = H(p) + log Σ_i e^{−λp_i} on laws p of A = {0, …, 4}, Ψ(λ) = max_p Φ_λ(p), and G_λ
the Gibbs map. Lemmas 4.1–4.3 hold for every q, with the same proofs. (H4) fails for q = 5 near ε = 1/5 (the cusp
coefficient c₄(M₃) = −1/1875 < 0), so Theorem 3 cannot be used; the 4-dimensional simplex is reduced to a few 1- and 2-
dimensional families instead.

**Lemma 5.1 (structure of maximisers).** Let λ > 0 and let p maximise Φ_λ. Put Z = Σ_j e^{−λp_j} and
f(x) = λ² x e^{−λx}/Z. Then:
- (a) every p_i > 0;
- (b) there is a constant c with log p_i + (λ/Z)e^{−λp_i} = c for all i, so every value of p is a root of
  h(x) = log x + (λ/Z)e^{−λx} − c;
- (c) h has at most three roots in (0, ∞), so p takes at most three distinct values;
- (d) if p takes three distinct values, exactly one coordinate carries the middle one;
- (e) (Rolle) if x < x′ are two values of p, then f(ξ) = 1 for some ξ ∈ (x, x′).

*Proof.* (a) If p_j = 0 < p_i, moving mass t from i to j increases H at rate +∞ as t → 0+ (φ′(0+) = +∞), while
log Z has bounded derivative, so p is not a maximiser. (b) p is an interior maximiser, and ∂Φ_λ/∂p_i = −log p_i − 1 −
λe^{−λp_i}/Z; Lagrange makes this independent of i. (c) h′(x) = 1/x − (λ²/Z)e^{−λx} = (1 − f(x))/x. Since x e^{−λx} is
increasing on (0, 1/λ] and decreasing on [1/λ, ∞), {f > 1} is an open interval (possibly empty), so h′ is > 0, then
< 0, then > 0 (some pieces possibly empty), and h has at most three roots. (d) Write h′ > 0 on (0, z₁), h′ < 0 on (z₁, z₂) and h′ > 0 on (z₂, ∞) (if f ≤ 1 everywhere, h is increasing and has
one root). Let x_a < x_b < x_c be three roots. If x_b ≥ z₂, then h is increasing on [x_b, ∞), so h > 0 after x_b,
contradicting h(x_c) = 0. If x_b ≤ z₁, then h is increasing on (0, x_b], so h < 0 before x_b, contradicting h(x_a) = 0.
So z₁ < x_b < z₂ and h′(x_b) < 0, i.e. f(x_b) > 1. If two coordinates i ≠ j had p_i = p_j = x_b, the second derivative of Φ_λ along p + t(e_i − e_j) at
t = 0 would be −2/x_b + 2λ²e^{−λx_b}/Z = (2/x_b)(f(x_b) − 1) > 0 (the log Z part is λ²[r_i + r_j − (r_i − r_j)²] with
r = G_λ(p)), so p would not be a maximiser. (e) Rolle's theorem for h on [x, x′]. ∎

So, up to a permutation, a maximiser lies on one of:
- the line L₁ = {(s, t, t, t, t) : t = (1 − s)/4, 0 ≤ s ≤ 1};
- the line L₂ = {p₂(s) = (s, s, t, t, t) : t = (1 − 2s)/3, 0 ≤ s ≤ 1/2};
- the interior of one of the families F(n₁, 1, n₃), (n₁, n₃) ∈ {(1, 3), (2, 2), (3, 1)}: values s₁ > s₂ > s₃ > 0 with
  multiplicities n₁, 1, n₃ (so s₂ = 1 − n₁s₁ − n₃s₃, and 1/5 ≤ s₁ ≤ 1/n₁, 0 ≤ s₃ ≤ 1/5).
(Two distinct values with multiplicities (k, 5 − k) give L₁ (k ∈ {1, 4}) or L₂ (k ∈ {2, 3}); one value is the uniform law,
which lies on both lines.)

**Certified statement (C5).** Let Λ = [λ_lo, λ_hi] with 5 < λ_lo. For every λ ∈ Λ there are closed intervals I_A(λ) ⊂
(1/5, 1/2] and I_B(λ) ⊂ [0, 1/5) (constant on each slab of the certificate) such that every maximiser of Φ_λ is, up to
permutation, p₂(s) with s ∈ I_A(λ) ∪ I_B(λ), and ψ_λ(s) = Φ_λ(p₂(s)) is strictly concave on I_A(λ) and on I_B(λ).

**Theorem 5.** Assume (C5) on Λ. For λ ∈ Λ let s_A(λ) be the maximiser of ψ_λ on I_A(λ), p\* = p₂(s_A(λ)),
r\* = G_λ(p\*) and ε(λ) = ⟨p\*, r\*⟩. Then ε is continuous and non-increasing on Λ, and for every ε with
ε(λ_hi) ≤ ε ≤ ε(λ_lo) there is λ ∈ Λ with ε(λ) = ε. For each such λ, the maximum of H(X, Y) over independent X, Y with
P(X = Y) = ε equals Ψ(λ) + λε, and it is attained exactly at (p\*, r\*) and (r\*, p\*), up to one common permutation of
A. Here p\* = (x₁, x₁, x₃, x₃, x₃) and r\* = (y₁, y₁, y₃, y₃, y₃) with x₁ > y₁ and x₃ < y₃. This is the balanced
two-block layout (m = 2) and its mirror.

*Proof.* The proof of Theorem 4 applies word for word, with (C) replaced by (C5), p_A(t) by p₂(s), and "t < 1/3" by
"s > 1/5". In step (i), G_λ(p\*) = (w₁, w₁, w₂, w₂, w₂) with w₁ < w₂ (as s > t and λ > 0), and 2w₁ + 3w₂ = 1, so
G_λ(p\*) = p₂(w₁) with w₁ < 1/5, and (C5) puts w₁ in I_B. In step (iv), x₁ = s > 1/5 > w₁ = y₁ and x₃ = t < 1/5 < w₂ = y₃.
The proof uses λ > 0 (steps (i) and (iv)); the stronger hypothesis λ_lo > 5 is needed only by the certificate. ∎

### The certificate for (C5) (`code/q5_certify.c`, FLINT/Arb, 128-bit balls)

For each λ-slab Λ′ (adaptive width), take a reference point p_ref = p₂(s_ref) with s_ref ≈ s_A at the slab's middle
(any point works; Φ_λ(p_ref) ≤ Ψ(λ)). The program certifies, for all λ ∈ Λ′:
1. (L₂) ψ_λ″ < 0 on I_A and I_B (ball evaluation of ψ″ = −Σ_k n_k c_k²/v_k + λ²[Σ_k n_k r_k c_k² − (Σ_k n_k r_k c_k)²],
   with v = (s, t), n = (2, 3), c = (1, −2/3), r_k = e^{−λv_k}/Z, and −n_k c_k²/v_k ≤ −n_k c_k²/sup v_k, so that I_B may start at 0
   and I_A may end at 1/2). I_A, I_B are the largest intervals around the numerical maximisers, from a fixed list of
   half-widths, on which this succeeds. Then FAR (below) on [0, 1/2] ∖ (I_A ∪ I_B).
2. (L₁) FAR on [0, 1].
3. (families) every box of a grid over [1/5 − 10⁻⁹, 1/n₁ + 10⁻⁹] × [−10⁻⁹, 1/5 + 10⁻⁹] (in (s₁, s₃); this contains
   [1/5, 1/n₁] × [0, 1/5] despite the rounding of the doubles 0.2 and 1/n₁) is certainly outside {s₁ ≥ s₂ ≥ s₃ ≥ 0}, or
   passes FAR, or passes ROLLE. The family tests conclude only about ordered points s₁ > s₂ > s₃ > 0; every other
   three-valued law is a permutation of such a point.
- FAR: Φ_λ(p) < Φ_λ(p_ref) on the box for all λ ∈ Λ′, by the naive ball enclosure or the mean-value form of
  D = Φ_λ(p) − Φ_λ(p_ref) in (λ, parameters) (∂_λD = ⟨p_ref, r_ref⟩ − ⟨p, r⟩).
- ROLLE: sup f < 1 on [inf s₂, sup s₁] or on [inf s₃, sup s₂] (Z enclosed over the box and Λ′; the ξ-interval is split
  into 8 pieces). By Lemma 5.1(e), no point of the box with s₁ > s₂ > s₃ is then a maximiser. The box points with s₁ = s₂
  or s₂ = s₃ lie on L₁ or L₂, which steps 1–2 handle.

So by Lemma 5.1 every maximiser is a permutation of p₂(s) with s ∈ I_A ∪ I_B: this is (C5). At λ_lo and λ_hi the program
brackets s_A by certified signs of ψ′ at two points of I_A (of the first or last slab), checks ψ″ < 0 on the bracket,
and prints certified lower and upper bounds of 5ε(λ), rounded outward to doubles and then printed as decimals
that are checked (in Arb) to lie outside those doubles (v0.7.1). It checks I_A ⊂ (1/5, 1/2] and
I_B ⊂ [0, 1/5) exactly. It prints
CERTIFIED and exits 0 only if every slab and both end enclosures succeed. Negative tests (environment variables, never
used in the runs): shifting p_ref by 0.01 (`Q5TEST_SHIFT=0.01`) or disabling ROLLE (`Q5TEST_NOROLLE=1`) makes the
λ ∈ [8, 8.05] run fail.

### The runs (v0.7.0)

`code/q5_certify.out` holds five runs of the committed source (`cc -O2 q5_certify.c -lflint -lmpfr -lgmp -lm`;
`./q5_certify lam_lo lam_hi h0`), on λ ∈ [5.01, 5.03], [5.03, 5.1], [5.1, 5.5], [5.5, 40] and [40, 80] (v0.7.0; the
runs were redone after the referee's fixes, and again in v0.7.1 after the review fixes: finiteness check of the end
enclosure, FLOOR/CEIL conversions in ROLLE, outward decimal printing; same results). Consecutive runs share their end points (the same decimal strings, hence the
same doubles), so together they cover λ ∈ [5.01d, 80], where 5.01d = 5.0099999999999998 is the double nearest 5.01 (only
the ε-range below is claimed). Each run printed CERTIFIED and exited 0. The certified, outward-rounded ends are
5ε(80) ∈ [6.5468·10⁻¹², 6.8137·10⁻¹²] and 5ε(5.01d) ∈ [0.994258727, 0.994262709]. (The run logs show every run's
command, end enclosures, CERTIFIED line and exit status.)

**Corollary 5.1 (computer-assisted).** For q = 5 and every ε with 6.82·10⁻¹² ≤ 5ε ≤ 0.9942, H(X, Y) is maximised exactly at
the pair (p\*, r\*) of Theorem 5 for any λ in the certified interval with ε(λ) = ε (the balanced two-block layout: two coordinates (x₁, y₁), three
coordinates (x₃, y₃), x₁ > y₁, x₃ < y₃) and at its mirror, up to one common permutation of the values, and nowhere else.

Remarks. (1) Lemma 5.1 replaces the counting step of Theorem 3. The Rolle test needs (H2) only near the two-block
maximisers (there f(x₁), f(x₃) < 1), not (H4). (2) Not covered: the two end ranges, 5ε > 0.9942 (prices roughly below 5.01; the landscape
flattens as λ ↓ 5) and 5ε < 6.82·10⁻¹² (prices roughly above 80; the double-precision brackets of s_A lose accuracy).

**Status of odd q.** Conjecture: for odd q and 0 < ε < 1/q the maximisers are exactly the balanced two-block
layouts (m coordinates (x₁, y₁), m + 1 coordinates (x₃, y₃)) and their mirrors. PROVED (computer-assisted, Corollary
3.1, full range since v0.6.0) for q ∈ {7, 9, 11, 13, 15, 21, 31, 41, 61, 101} and every 0 < ε < 1/q, and (Corollary 4.1) for
q = 3 and 9.18·10⁻⁷ ≤ 3ε ≤ 0.8416, and (Corollary 5.1, v0.7.0) for q = 5 and 6.82·10⁻¹² ≤ 5ε ≤ 0.9942. Since v0.8.0, (H2) and (H4)
hold for every odd q ≥ 7 (Theorem 6). Since v0.8.1, every odd q with 7 ≤ q ≤ 121 is settled for every ε (Corollary 3.2). Still OPEN: the q = 3 and q = 5
end ranges, and odd q ≥ 123 ((H3) only).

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

