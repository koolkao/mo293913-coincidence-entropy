**Verdict: CORRECT.** I found no WRONG or GAP items in the Theorem or its proof, only NITs; the one GAP is in the ε < 1/q remark, which is outside the theorem. I checked everything by hand, without tools, so the literature statements are from memory.

## Step-by-step check

**Statement and formula for α (correct).** With s = √((q−1)(qε−1)), α = (1+s)/q and 1−α = (q−1−s)/q:
- α² + (1−α)²/(q−1) = [(q−1) + s²]/(q(q−1)) = ε.
- α − β = (qα−1)/(q−1) = s/(q−1) ≥ 0.
- α ≤ 1 iff s ≤ q−1 iff ε ≤ 1.
- H(D_ε) = −α log α − (1−α) log β, since (q−1)β = 1−α.
- The asker's quadratic qα² − 2α + 1 − ε(q−1) = 0 has roots (1 ± s)/q, and the theorem takes the + root.

**Step 1, symmetrisation (correct).** Strict concavity gives H(p)+H(r) ≤ 2H(m) with equality iff p = r. The identity Σm² − ⟨p,r⟩ = |p−r|²/4 is right.

**Step 2, move to uniform (correct).**
- H(m_t) ≥ (1−t)H(m) + tH(u) ≥ H(m), and the intermediate value theorem applies because Σm² ≥ ε ≥ 1/q.
- No monotonicity of f is needed, since H(m) ≤ H(m_t) ≤ f(ε) directly.
- The equality case holds: if Σm² > ε then t > 0 and m ≠ u, so H(u) > H(m) and the inequality is strict. This also covers ε = 1/q.
- The constraint set is nonempty and compact for 1/q ≤ ε ≤ 1.

**Step 3(a), no zero coordinate (correct).**
- Case 1: v₁ = bt/(a−b), v₂ = −at/(a−b), v_j = t gives Σv = 0 and Σnv = 0 (using n_j = 0). The constraint defect is |v|² = O(t²), and d = e₁−e₂ with ⟨n,d⟩ = a−b ≠ 0 repairs it with an O(t²) step. Feasibility holds for small t, and the gain is t log(1/t) + O(t) > 0.
- Case 2: the defect −2t/k + t² + (s−t)² + s² = 0 reduces to s² − st + t² − t/k = 0, so s = [t + √(4t/k − 3t²)]/2 = √(t/k)(1+o(1)). The first-order term is −tφ′(1/k) = O(t), the second-order term is −(k/2)·2s²(1+o(1)) = −t(1+o(1)), and the remainder is O(s³) = O(t^{3/2}). The total is t log(1/t) + O(t) > 0.
- The two cases are exhaustive, and k ≥ 2 follows from c < 1.

**Step 3(b), Lagrange (correct).** Constraint qualification holds because n ≠ u. g(t) = −log t − 2νt has g″ = 1/t² > 0, so n takes at most two values. With g(a) = g(b) and a > b, the minimum of g lies strictly between them, so g′(a) = −1/a − 2ν > 0.

**Step 3(c), second order (correct).**
- The second-order necessary condition is valid here: H is C² on the open orthant, the constraints are independent, and the positivity constraints are inactive by (a).
- v = e_i − e_j lies in T when n_i = n_j = a, and vᵀ∇²L v = 2(−1/a − 2ν) > 0, a contradiction.
- So n = (a, b, …, b). Solving gives a = (1 ± √((q−1)(qc−1)))/q, and a > b iff a > 1/q selects +.
- Existence of a maximiser plus "every maximiser is D_c" gives f(c) = H(D_c).
- For q = 2 the tangent space is {0} and (c) is vacuous, which is harmless.

**Step 4 and uniqueness (correct).** The equality chain forces p = r, then Σm² = ε and m a maximiser, then m = D_ε up to permutation. The converse is trivial.

## Findings

1. **NIT, Theorem.** At ε = 1, β = 0 and the closed form contains 0·log 0; state the convention.
2. **NIT, Theorem.** "The hypothesis is TRUE" needs the qualifier already in the parenthesis. The asker's equation has a second root (1−s)/q, which is admissible when ε ≤ 1/(q−1). It gives a different law for q ≥ 3 that is a Lagrange critical point but not the maximum.
3. **NIT, Step 3(a) Case 1.** The phrase "exists since n is not uniform on its support... indeed" is draft residue. Just write "take d = e₁ − e₂, ⟨n,d⟩ = a − b ≠ 0". Also say explicitly that the O(t²) correction exists by solving the quadratic 2s(a−b) + 2s⟨v,d⟩ + 2s² + |v|² = 0, and that n+v+sd ≥ 0 for small t.
4. **NIT, Step 3(a) Case 2.** Mention the O(s³) = O(t^{3/2}) Taylor remainder and feasibility (1/k − s > 0).
5. **NIT, Step 3(c).** Say explicitly that both values occur, so b appears q−1 ≥ 1 times, and that "unique up to permutation" means the same permutation for p and r.
6. **NIT, remark on ε < 1/q.** The sentence "Step 2 fails: moving toward u decreases Σm² below ε is fine, but…" is garbled. The accurate statement is twofold. First, the intermediate value argument cannot reach ε, because Σm_t² ≥ 1/q > ε. Second, the symmetrised bound 2H(m) ≤ 2 log q is not attained: equality needs p = r = u, which has ⟨p,r⟩ = 1/q.
7. **GAP, remark only (not the theorem).** The KKT form p_i = A e^{−λ r_i}, r_i = B e^{−λ p_i} assumes all coordinates are positive, which is not argued. It fails at ε = 0, where supports are disjoint and the maximum is log⌊q/2⌋ + log⌈q/2⌉. For 0 < ε < 1/q a perturbation argument like 3(a) should give positivity, but it must be written. The sign λ > 0 is also asserted without proof.

## Are the ε < 1/q remarks accurate?

The structural claims hold up, given positivity:
- **At most three pair values.** With G(x) = a·exp(−b e^{−x}), G′ is unimodal, so x − G(x) has at most three zeros, and r_i is determined by p_i.
- **Middle value.** G′(x) = G(x)·b e^{−x} = λ² p_i r_i, and the middle fixed point is the one with G′ > 1, as stated.
- **Middle value occurs at most once.** The 2×2 Lagrangian Hessian block [[−1/p_i, −λ],[−λ, −1/r_i]] has determinant 1/(p_i r_i) − λ², so it is indefinite there. Taking the positive direction at i minus the same at j is tangent to all three constraints, so the argument is sound.
- **Even-q two-block claim.** It is feasible: p = (x on B₁, y on B₂) with r swapped gives ⟨p,r⟩ = qxy with x + y = 2/q, covering all of [0, 1/q]. It is also consistent with a local expansion near ε = 1/q. Writing p = u+δ, r = u+η with ⟨δ,η⟩ = −κ, the quadratic loss (q/2)(|δ|²+|η|²) ≥ qκ is minimised by η = −δ in any direction. The cubic terms then cancel, and the quartic term −(q³/6)Σδ_i⁴ favours all |δ_i| equal, which is a balanced ± split. For odd q that split is impossible, which fits "block sizes depend on ε".

This is a consistency check, not a proof, and I cannot verify the numerics scripts. "Not a full answer" is the right label.

## Literature

Yes, Step 3 is known. The reference as I recall it is Harremoës and Topsøe, "Inequalities between entropy and index of coincidence derived from information diagrams", IEEE Trans. Inform. Theory 47(7), 2001, pp. 2944–2960.

My recollection of the content is that they determine the exact range of (IC, H) for laws on n points:
- The upper boundary is traced by mixtures of a point mass and the uniform law on n points, which is exactly the family (α, β, …, β) with α ≥ β.
- The lower boundary is traced by mixtures of uniform laws on k and k+1 points.

So f(c) = H(D_c) is their upper-boundary result. I also recall Sakai and Iwata (around ISIT 2016, extremal relations between Shannon entropy and ℓ_α-norm) generalising the same extremal shapes; equivalently it is maximising Shannon entropy at fixed Rényi-2 entropy. Keeping your "cite only after reading" caveat is right, since I could not check the paper here.

The reduction in Steps 1–2 from two independent variables to that diagram is elementary, and I do not know a reference stating the two-variable result in this form. I know of no literature for ε < 1/q.
done
