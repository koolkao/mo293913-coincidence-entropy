# Referee report on Theorem 3

I checked every step by hand (no numerical or formal verification). I found no fatal error: the theorem, including the equality characterisation, follows from (H1)–(H4). There are a few small unstated steps and wording imprecisions, listed below.

## Line-by-line check

**Step 1 (identity).** Correct. Σ G(p_i, r_i) = F − α − β − λε uses only Σp = Σr = 1 and ⟨p, r⟩ = ε. The same holds for G′ because the constant is symmetric in (α, β). For Z, feasibility is part of the definition of a balanced layout, so F(Z) = α + β + λε + mG₁ + (m+1)G₃.

**Step 2 (profile G\*).** All formulas are correct:
- a\*(b) = e^{−1−α−λb} is the unique maximiser of a ↦ G(a, b), by strict concavity.
- G\*(b) = a\*(b) + φ(b) − βb, G\*′ = −λa\* − log b − 1 − β, G\*″ = λ²a\* − 1/b.
- The sign of G\*″ is that of λ²e^{−1−α}·b e^{−λb} − 1, and b e^{−λb} is unimodal for λ > 0, so G\*′ is strictly monotone on at most three pieces and has at most three zeros.
- Critical points of G in (0, ∞)² are exactly (a\*(b), b) with G\*′(b) = 0, since ∂_b G(a\*(b), b) = −log b − 1 − β − λa\*(b).
- (K) gives x_k = a\*(y_k) and G\*′(y_k) = 0.
- y₁ < y₃ follows from a\* strictly decreasing and (H1).
- (H2) is equivalent to G\*″(y_k) < 0.
- The minimum of G\* on [y₁, y₃] is interior, because both endpoints are strict local maxima; this gives the third zero y₂.

**Step 2, consequences (a) and (b).** Both correct. In (a), uniqueness of the maximiser T₁ follows from the monotonicity pattern plus G₃ < G₁, then uniqueness of a\*(y₁). In (b), the point (a\*(y₂), y₂) is not a local maximum because (a\*(b), b) → (a\*(y₂), y₂) with strictly larger G-values.

**Step 3 (half-plane bound).** Correct, and the case analysis is exhaustive:
- The maximum on D exists: D is closed, G is continuous, and G ≤ [φ(a) − αa] + [φ(b) − βb] → −∞ as a + b → ∞ (each bracket is bounded above and tends to −∞).
- a₀ = 0 < b₀ and a₀ = b₀ = 0 are excluded by the infinite one-sided derivatives.
- 0 < a₀ < b₀ is an interior local maximum, hence T₃ by (b) and (H1).
- a₀ = b₀ > 0 is excluded by (H4), since T₃ ∈ D has the larger value.
- Uniqueness of the maximiser is automatic, since every maximiser must be T₃.
- The mirrored statement for G′ on D′ is a valid transposition.

**Step 4 (counting).** Correct. k + j ≤ 2m + 1 gives min(k, j) ≤ m. For k ≤ m, Σ G ≤ kG₁ + (q − k)G₃ = qG₃ + k(G₁ − G₃) ≤ mG₁ + (m+1)G₃. The case j ≤ m with G′ and D′ is symmetric.

**Equality.** Correct. Each term is bounded by its own bound, so equality of the sums forces termwise equality and k = m (as G₁ > G₃). Uniqueness in (a) and Step 3 then identifies the coordinates as T₁ (m times) and T₃ (m + 1 times). The case j ≤ m gives Z′. The converse is immediate, since F and the constraint are symmetric under swapping p and r.

**Remarks.** The algebra in Remark 3 is correct: λG = u + v + uv at critical points; on the diagonal λG = 2w + w² with w e^w = √(AB); (H4) ⇔ (1+w)² < (1+u₃)(1+v₃).

## Fixable imprecisions (none fatal)

1. **Sign pattern of G\*′ is asserted, not argued.** "G\* increases on (0, y₁), decreases on (y₁, y₂), …" needs one line. G\*′ is strictly monotone on each of its three pieces, so each piece holds at most one zero. No zero sits at a junction: there G\*″ = 0, which contradicts (H2) for y₁ and y₃, and a zero at a turning point of G\*′ would leave fewer than three zeros. So there is one sign change per piece, starting from G\*′(0+) = +∞.

2. **The boundary b = 0 in (a).** sup over a, b ≥ 0 includes b = 0, where G\*(0) = e^{−1−α}. The monotonicity is stated only on (0, y₁). Add: G\* is continuous on [0, ∞), hence G\*(0) < G₁. This matters because Step 4 applies G ≤ G₁ to coordinates that may have r_i = 0.

3. **(b) is stated as an equality of sets but proved as an inclusion.** Only "every local maximum is T₁ or T₃" is proved, and only that is used. Either reword, or note that T₃ is indeed a local maximum (the Hessian determinant is 1/(x₃y₃) − λ² > 0 by (H2)).

4. **Superfluous justification in (a).** "G\*(b) → −∞ as b → ∞" is not needed once G\* is known to decrease on (y₃, ∞). It is harmless.

5. **"As in the proof of Theorem 2".** The argument is self-contained here; the reference can be dropped or kept as a pointer.

6. **Unused hypothesis.** ε < 1/q is never used in the proof. It presumably matters only for the existence of layouts satisfying (H1)–(H4). Worth saying so, so the reader does not look for where it enters.

7. **Remark 2 is heuristic.** "(H4) is necessary" is true of this proof scheme (Step 3 fails if G(s, s) ≥ G₃ for some s), not of the theorem's conclusion. Phrase it as such.

8. **Remark 1 wording.** "q points, each of weight 1/q" is confusing in a problem with no uniform weights. The point is that coordinates are counted as integers.

9. **Remark 3, small omission.** The diagonal maximum is at an interior s > 0 because d/ds G(s, s) → +∞ as s → 0+. The remark also needs λ > 0 for strict concavity and for dividing by λ.

VERDICT: CORRECT WITH MINOR FIXES
