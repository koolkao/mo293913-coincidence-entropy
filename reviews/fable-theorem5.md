Numerical checks are done; here is the referee report.

# Referee report: Lemma 5.1, (C5), Theorem 5, `q5_certify.c`, Corollary 5.1

I found no blocking error. The mathematics is correct and the program's tests are valid inclusions, but the family grid leaves two one-ulp slivers uncovered and the note misquotes one radius. I did not recompile or rerun `q5_certify.c`; the code was audited by reading, and the log was checked against independent computations.

## Lemma 5.1 and the reduction

- **(a)–(c)** are correct. The derivative is ∂Φ/∂p_i = −log p_i − 1 − λe^{−λp_i}/Z, and h′ = (1 − f)/x. Since f is unimodal, h′ has sign pattern +, −, +, so h has at most three roots; this still holds when max f = 1.
- **(d)** is correct. The middle root lies strictly in (z₁, z₂), so f(x_b) > 1. The second derivative along e_i − e_j is −2/x_b + λ²[r_i + r_j − (r_i − r_j)²] = (2/x_b)(f(x_b) − 1) > 0 when r_i = r_j.
- **(e)** is correct, with Z being the Z of the maximiser itself. The program respects this by enclosing Z over the whole box and slab.
- **The reduction is exhaustive.** One value is the uniform law, at s = 1/5 on both lines. Two values with multiplicities (1,4) or (4,1) give L₁, and (2,3) or (3,2) give L₂, because both lines are run over both orderings. Three values force multiplicities (n₁, 1, n₃) with n₁ + n₃ = 4.
- **Family boundaries.** I checked all six faces s₁ = s₂ and s₂ = s₃ of the three families; each lands on L₁ or L₂. Points with s₃ = 0 are excluded by (a).

## Theorem 5

The transfer from Theorem 4 is valid.

- **Step (i).** G_λ(p\*) = (w₁,w₁,w₂,w₂,w₂) with w₁ < w₂ cannot be a permutation of p₂(s″) with s″ > 1/5, because the value of multiplicity 2 would have to be the larger one. So w₁ ∈ I_B. This uses the separation of I_A and I_B by 1/5, which the program enforces. Near s = 1/5 concavity cannot be certified anyway, since ψ″(1/5) = (2/3)(λ² − 25) > 0.
- **Step (ii).** Danskin applies. All maximisers of J_λ have the same ⟨p, r⟩, so Ψ is differentiable at every point of Λ, including the endpoints, and ε = −Ψ′ is continuous and non-increasing.
- **Steps (iii) and (iv)** are fine.

## The program

**Valid inclusions (each checked line by line):**

- **Layout tables** `LINE1`, `LINE2`, `FAM`: values, multiplicities and Σ n_k c_jk = 0 are right, which justifies dropping the −1 in `grad`.
- **`phi_iv`**: correct range of −x log x. The minimum is at an endpoint by concavity, and 1/e is added to the upper bound when the interval straddles it.
- **FAR, naive form**: Φ_LAM(box) − Φ_LAM(p_ref) is a loose but valid enclosure of D for every λ in the slab.
- **FAR, mean-value form**: valid. The centre (λ_m, P_m) lies in the convex set slab × box. The gradient and ∂_λD = ⟨p_ref, r_ref⟩ − ⟨p, r⟩ are enclosed over the whole slab × box. It is used only when every v_k > 0 on the whole box, so no clipped box enters. Any p_ref on the simplex is a legitimate reference.
- **ROLLE**: valid. The ξ-pieces share endpoints and cover [inf s₂, sup s₁] and [inf s₃, sup s₂] with outward rounding. Empty intervals fail safely. The conclusion is used only for points with s₁ > s₂ > s₃.
- **`fam_out`**: both formulas for s₁ − s₂ and s₂ − s₃ are right.
- **ψ″ bound**: the formula is right, and −n c²/v ≤ −n c²/sup v holds. At s = 0 or s = 1/2, where ψ″ = −∞ at the endpoint, strict concavity on the closed interval still follows by continuity.
- **End enclosures**: the signs ψ′(a) > 0 > ψ′(b) with [a,b] ⊂ I_A of the first or last slab, plus slab concavity on I_A, put the maximiser in (a,b). The printed value encloses 5⟨p, G(p)⟩ over all s ∈ [a,b].

**Coverage:**

- **Slabs** share their endpoints bit for bit (l0 = l1), and the loop ends exactly at `hi`.
- **Runs** are joined by identical decimal strings, so the union is λ ∈ [5.03d, 80] with no gaps, where 5.03d = 5.03 + 2.5·10⁻¹⁶.
- **L₂** is covered as [0, IB0] ∪ I_B ∪ [IB1, IA0] ∪ I_A ∪ [IA1, 1/2], including the uniform law.
- **L₁** is covered on [0, 1].
- **Bisections** share midpoints; the budget and depth limits fail safe.
- **Doubles** are used only as heuristics or as exactly converted endpoints.

## Independent numerical checks

- **End values.** A 40-digit computation gives 5ε = 0.98290499 (λ = 5.03), 0.94441419 (5.1), 0.75711102 (5.5), 4.0524178·10⁻⁶ (40) and 6.55774·10⁻¹² (80). All lie inside the logged balls. The λ = 40 value sits at 0.89 of the radius, still inside.
- **Maximiser search.** A 6000-start alternating-Gibbs search at λ ∈ {5.03, 5.1, 5.5, 8, 20, 40} finds as global maximisers only the 2+3 point and its 3+2 Gibbs dual. At λ = 5.03 these have s_A ≈ 0.23246 and s_B ≈ 0.1684, matching the logged I_A and I_B. No three-valued or L₁ maximiser appears.

## Corollary 5.1 against the log

- **Upper end.** The log gives inf 5ε(5.03d) = 0.98290502 − 4.9·10⁻⁷ = 0.9829045 ≥ 0.9829. ✓
- **Lower end.** The log gives sup 5ε(80) = 6.680219·10⁻¹² + 1.3341·10⁻¹³ = 6.8136·10⁻¹² ≤ 6.82·10⁻¹². ✓
- The shared end values of consecutive runs agree digit for digit.

So the Corollary follows from the log.

## Findings

**Blocking:** none.

**Minor:**

1. **Uncovered slivers in the family grid (formal coverage gap; must fix).** The grid starts at the double `0.2` = 1/5 + 1.1·10⁻¹⁷, so family points with 1/5 < s₁ < 0.2d are in no box. For n₁ = 3 it ends at the double `1.0/3` = 1/3 − 1.9·10⁻¹⁷, so 1/3d < s₁ < 1/3 is also missed. The claim "every box of [1/5, 1/n₁] × [0, 1/5]" is therefore not literally what was run. No maximiser lives there:
   - Near s₁ = 1/5 every coordinate is within 5·10⁻¹⁷ of 1/5, and the Hessian of Φ on the tangent space is about (λ² − 25)/5 > 0, so there is no local maximum. Numerically the uniform law is 5.1·10⁻⁵ below Ψ at λ = 5.03.
   - Near s₁ = 1/3 the point has s₃ < 3·10⁻¹⁷, which is trivially non-maximal.
   
   Fix: widen the grid outward (for example from `0.2 − 1e-9` to `1.0/n1 + 1e-9`; `clip0` and `fam_out` already handle the overshoot) and rerun, or add the two-line argument to the note.

2. **Rounded radius in the note is inconsistent with the Corollary.** The note quotes 5ε(80) ∈ 6.680219…·10⁻¹² ± 1.4·10⁻¹³, whose upper end is 6.8202·10⁻¹² > 6.82·10⁻¹². Quote ± 1.34·10⁻¹³ as in the log, or change the Corollary's bound to 6.83·10⁻¹².

3. **Low end is 5.03d, not 5.03.** The certified range is [5.0300000000000002, 80]. This is harmless for the Corollary, which only uses the ε-range, but the note should say so or start the run at a double ≤ 5.03.

4. **I_B ⊂ [0, 1/5) is not literally enforced.** The code guarantees IA0 ≥ 0.2d > 1/5 but only IB1 ≤ 0.2d. Equality is impossible in practice because concavity fails near 1/5, and the logged IB1 values are at most 0.178. An explicit `IB1 < 0.2` check after the clamp would make it formal.

5. **Printed enclosures are decimal renderings.** `arb_printd` rounds the midpoint and radius. The margins (6.8136 vs 6.82, 0.9829045 vs 0.9829) absorb this, but printing certified `arb_get_ubound`/`lbound` values or adding a line to the note would be cleaner.

6. **Wording and presentation.**
   - The reduction should say explicitly that the family box tests conclude only for ordered points (s₁ > s₂ > s₃ > 0), and that wrongly ordered points are permutations handled in another box.
   - In the pasted `.out` excerpt the "last 2" progress lines appear after `CERTIFIED`/`exit 0`, which is an abridging artefact worth tidying.
   - Corollary 5.1 says "the" layout; it means the specific pair (p\*, r\*) of Theorem 5 at the λ with ε(λ) = ε.

VERDICT: CORRECT WITH MINOR FIXES
