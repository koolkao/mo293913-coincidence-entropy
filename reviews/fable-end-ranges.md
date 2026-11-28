# Referee report: v0.6.0 "The end ranges" (Lemma C, Lemma T, link, full-range Corollary 3.1)

I found no error that affects the corollary. Lemma T, the link and the covering argument are correct as written. The certificate logic of `odd_cusp.c` is sound, with one small mismatch between what the program proves and what Lemma C states (finding 1).

**What I did and did not do.** I re-derived every identity and inequality in Lemma T and the link by hand, and read `odd_cusp.c` and `tail_check.py` line by line against the note. I ran an independent mpmath cross-check (non-rigorous, q = 7 and 101). I did not compile or re-run `odd_cusp.c` or `tail_check.py` (python-flint is not installed here), so the logs are taken as produced by the listed source. Eight of the ten `odd_cusp` logs were not shown to me.

## Lemma T (hand check)

All steps hold for θ ∈ [3/7, 1/2), y ≥ 15.

- **(a)** P₁ < 1/θ and a < 1/θ give P₃ < e^{−θy}/θ, and e^{−θy}/θ is decreasing in θ, so it is at most (7/3)e^{−3y/7}. At y = 15 this is 0.0037678 < 0.00377. Likewise R₁ < 2e^{−y/2} = 0.0011062 < 0.00111. D > 0.99623 · 0.99889 = 0.995124 > 0.9951. L = y/(ab) = θ(1−θ)y/D is correct.
- **(H2)** Both products are bounded by θ(1−θ)y²e^{−θy}/D² or the (1−θ) analogue, hence by y²e^{−3y/7}/(4D²). At y = 15 this is 0.09172 < 0.0918. The function y²e^{−3y/7} decreases for y > 14/3, and D is only used through its constant lower bound, so the bound holds for all y ≥ 15.
- **(H4)** The identity s₀ = (u₃ + v₁ + log(u₁v₃))/2 is correct (v₃ = v₁ + log(u₁/u₃)). The four bounds on u₁, v₃, u₃, v₁ are correct, using R₃ = (1−θR₁)/(1−θ). This gives s₀ < log(y/2) − log D + (u₃+v₁)/2, with c ≈ 0.01395 < 0.01396 at y = 15, and c is decreasing in y. v₃ > θy holds because D < 1−R₁ < 1−θR₁. The reduction (H4) ⇐ w < W\* ⇐ s₀ < W\* + log W\* is valid, and W\* is increasing in θ. The derivative 3/(14W\*) − 1/y is right and positive (square 3y/14 + 1 > √(1+3y/7)). The value at y = 15 is 1.7255 + 0.5455 − 2.0149 = 0.2561 > c.
- **(H3)** M₂ = L[(1+L)(a−b) − δy] is correct, as are the two identities for θ(1−θ)(a−b) and θ(1−θ)[(a−b) − δab] (using 1−θ−δ = θ and θ+δ = 1−θ). Dropping the R₁ terms goes the right way. (1−θ)/θ ≤ 4/3, LθP₃ ≤ ye^{−3y/7}/(4D), δ/θ = 1/m ≤ 1/3 and 0.00111/3 = 0.00037 are all correct. At y = 15 the right side is 0.0021529 + 0.006087 = 0.008240 < 0.00825 < 1/121 (0.00825 · 121 = 0.99825), and it is decreasing in y.
- **Link** qε = 1 − D = P₃ + R₁(1−P₃) ≥ P₃, a > 2(1−c), P₁ ≥ 1, so y ≥ 2(1−c)log(1/c) ≈ 36.84.

## Lemma C mathematics

- The series for κ, the bound |ℓ_n| ≤ 2ρⁿ/n, the radius 1/(1−θ), g_{1−θ}(x) = g_θ(−x), the equation B²κ(−aB) = κ(a), L = κ(a)/B and monotonicity in B are all correct.
- Analyticity on a neighbourhood of [0, a₁] follows from F_B ≠ 0, which the program verifies on the whole ball, and from f′(w) = 1 + 1/w > 0.
- I derived c₂(M₀) = 1/12 + δ/4 = (m+2)/(6q) by hand for general m. The logged values for q = 5, 7, 101 match all four closed forms.

## `odd_cusp.c` rigor

- **Exact part.** `kappa_q` is exact mod tⁿ because X(0) = 0. Both Newton iterations start correct mod t with an invertible derivative, so 8 steps give far more than order 10. The `log_series` constant terms are 1. Coefficients c₀…c₉ are exact rationals.
- **Truncation orders.** The ball call uses n = N+1 = 11, so coefficients 0…10 exist, and coefficient 10 is M⁽¹⁰⁾(ξ)/10!. The exact polynomial has degree ≤ 9. There is no off-by-one.
- **Tail majorant.** Coefficient j of T(X(t)) is at most T̂(X̂(τ))/τ^j, with T̂(x) = 2ρ(ρx)^{K+1}/(1−ρx). This is valid for a nonzero constant term, uses upper bounds of the |X_i|, and the condition ρX̂(τ) < 1 is a certified comparison. The code implements exactly this with τ = 1/2.
- **B bracket.** G(lo, A) < 0 < G(hi, A) is certified over the whole ball with lo ≥ 0.5 > 0, and monotonicity in B gives B(ξ) ∈ [lo, hi] for every ξ ∈ A, including ξ = 0.
- **w bracket.** The final sign checks at (lo, s_low) and (hi, s_high) are recomputed unconditionally, so the enclosure is valid whatever the bisection did.
- **Linear recursion.** [t^k]F(B_{<k} + B_k t^k) = [t^k]F(B_{<k}) + F_B(ξ, B₀)·B_k exactly for k ≥ 1. The code computes r_k with B of length k, and Fb = 2B₀κ(X₀) − A·B₀²κ′(X₀) with a zero-exclusion check. The same holds for w with f′ = 1 + 1/W₀. These are valid inclusions.
- **Positivity and the endpoint comparison.** The R ball is a global enclosure over [0, a₁], so the Horner evaluation of p on a box encloses p(a) for each a. Step (iv) is a certified comparison.
- **Cross-check (mpmath, not rigorous).** The true 10th Taylor coefficients at ξ = 0.002, 0.01, 0.0207 lie well inside the logged R balls. For q = 7 they are about 7.3e-5, 6.4e-5, 1.2e-4, 7.2e-6, and for q = 101 about 4.3e-5, 4.4e-5, 6.3e-6, 4.1e-5. qε(a₁) agrees to 15 digits (0.999895218605769 and 0.999892898976772). The margins at a₁ are positive and match c_v·a₁^v.

## `tail_check.py`

Decimal constants are parsed as enclosing balls, and arb `<`/`>` return True only when certified. Each expression matches the bound in the text, with D replaced by 0.9951 after D > 0.9951 is itself checked.

## Findings

None is blocking.

1. **Minor (statement vs. program): a₁ is not 0.0207.** The program uses `strtod("0.0207")`, which is about 3.5·10⁻¹⁹ below 0.0207 (I checked this exactly). Lemma C is therefore certified on (0, a₁′] with a₁′ = double(0.0207), not on (0, 0.0207]. The corollary is unaffected, because step (iv) uses the same a₁′. Fix: state a₁ as "the IEEE double nearest 0.0207", or parse a₁ as an exact rational and round the box outward.
2. **Minor (script vs. text): 1/101 vs 1/121.** `tail_check.py` certifies the (H3) bound < 0.00825 and < 1/101, while Lemma T claims q ≤ 121. The step 0.00825 < 1/121 is trivial and true, but the script label and comparison should say 1/121. Similarly, the note says y > 36 while the script only checks > 15, which is all that is needed.
3. **Minor (robustness, not soundness): possible NULL dereference.** In `kappa_ball`, `arb_poly_set_coeff_si(r,j,0)` re-normalises, so the next `arb_poly_get_coeff_ptr(r,j)` would return NULL if the Horner result had an exactly zero top coefficient. This does not happen in the published runs and could only crash, never falsely certify. Fix: use `arb_poly_fit_length` and `_arb_poly_set_length`.
4. **Minor (documentation): stale wording.**
   - The header comment of `odd_cusp.c` still says B and w come from ball power-series Newton iterations; the code and the note use the linear recursion.
   - The note says "κ truncated at degree 10 is exact modulo a¹¹"; the code uses degree 9 mod a¹⁰ for κ(a), and degree 10 only inside the Newton step. Both are sufficient.
   - The CERTIFIED line prints "(H1)-(H4) hold … for every eps with claim ≤ q·eps < 1", which relies on the monotonicity and limit of qε proved in the note, not checked by the program.
5. **Minor (unproved side remark).** "The cusp leading coefficients have the closed forms above for every m" is only verified for the ten q (and q = 5). I confirmed c₂(M₀) for general m by hand; the other three are stated without proof. This is not used in the corollary, but should be labelled as observed or proved.
6. **Minor (reproducibility).** Only the q = 7, 101 and 5 logs were shown. The other eight should be confirmed to contain the same four exact-coefficient lines and "1 boxes" lines.

VERDICT: CORRECT WITH MINOR FIXES
