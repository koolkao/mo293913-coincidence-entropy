# Referee report: Corollary 3.2 and the `kappa_ball` change

Reasoning only, no tools run. I saw only `main()` of `odd_cusp.c`, so `margins_q`, `margins_ball` and `Bbracket` are taken as previously refereed.

## ITEM 1 (Corollary 3.2): CORRECT WITH MINOR FIXES

The argument is sound, but the evidence shown is incomplete and three statements in the draft are inaccurate.

**(a) Genericity: fine.**
- `odd_certify.c` accepts any odd q ≥ 7. The only q-dependent inputs are m = (Q−1)/2 and the balls θ = m/Q and 1−θ = (m+1)/Q; nothing refers to the ten q of Corollary 3.1.
- The acceptance test in `odd_certify.c` is the certified Arb comparison against the rationals on the command line. The double routines `a_for` and `bd` only choose the end points.
- `odd_cusp.c` accepts any odd q ≥ 3. The vanishing of c_k for k < v and c_v > 0 are checked exactly in ℚ for the q given, so the closed forms quoted for the ten q are not used.
- The tail assumption ρ = 1−θ ≥ θ holds for every odd q, since θ is an exact rational and 1−θ exceeds it by 1/q.

**(b) Joins: no gaps.**
- qε ≥ 0.9999 ≥ qε(a₁) gives a ≤ a₁ by monotonicity, so Lemma C applies.
- The stack in `odd_certify.c` covers [a_lo, a_hi] with boxes sharing double end points. With qε(a_lo) ≥ 9999/10000 and qε(a_hi) ≤ c certified, every qε in [c, 0.9999] comes from a certified a.
- qε ≤ c goes to Lemma T. All three ranges are closed and overlap at both joins.
- The q = 69 rerun is legitimate. `epsq_lo` only moves a_hi outward, and the certified claim is unchanged.
- The q = 69 failure is not a defect. The slack between the search target 1e-8 and the claim is 4·10⁻¹⁶ absolute, about one ulp of a_hi ≈ 2, so passing is a rounding accident per q (the logged values range from 0.99999996e-8 to 1.0000000441e-8).

**(c) Lemma T: fine.**
- I rechecked the (H3) constant at y = 15: e^{−45/7} ≈ 0.0016147, so (4/3)e^{−45/7} ≈ 0.002153 and 1.00037·15e^{−45/7}/(4·0.9951) ≈ 0.006087. The sum is ≈ 0.008240 < 0.00825 < 1/121 ≈ 0.0082645.
- All the bounds use only θ ∈ [3/7, 1/2) and δ/θ = 1/m ≤ 1/3, so the (H3) part holds for every odd q with 7 ≤ q ≤ 121, with q = 121 included.
- I rederived the M₂ identity and it is correct.
- The link uses only qε ≥ P₃, θ < 1/2 and P₁ ≥ 1, giving y ≥ 2(1−c)·log(1/c) ≈ 36.8. It is q-independent.

**(d) Logs: not yet sufficient.**

1. **The summary supports 39 of the 48 new q.** These are 17–67 and 71–105, excluding the Corollary 3.1 values.
   - The q = 69 rerun is not in the summary; only the failed first attempt appears, twice.
   - q = 107, 109 and 111 have an `odd_cusp` result but no `odd_certify` output.
   - q = 113–121 are absent.
   - So nine `odd_certify` results are outstanding (eight pending runs plus the unseen q = 69 rerun), not "the five largest". Either the summary is stale or the count is wrong. The corollary must not be asserted until all nine are in.
2. **"Every run printed CERTIFIED and exited 0" is false as written.** The q = 69 default run printed NOT CERTIFIED and exited 1. Say "every run except the superseded first q = 69 run", and log the rerun's exact command line.
3. **The mechanical check as described is too weak.** A grep for `CERTIFIED` also matches `NOT CERTIFIED`. For each q, require all of:
   - the exact line `q=<q> CERTIFIED: every eps with 100000004/10000000000000000 <= q*eps <= 9999/10000`;
   - the `odd_cusp` line `q=<q> CERTIFIED: … a1 = 0.02069999999999999965027975 … <= 9999/10000`;
   - the logged `odd_cusp` command with N = 10 (N is not echoed in the CERTIFIED line);
   - no `NOT CERTIFIED` or `FAILED` line outside the superseded q = 69 block;
   - two `exit 0` lines;
   - all 48 q present exactly once.
4. **Wording.**
   - "The same three programs" should read two programs plus Lemma T (`tail_check.py` is q-independent and not rerun).
   - "[17, 119] ∪ {121}" is just [17, 121]. The count 48 = 53 − 5 is right.
   - Lemma C is stated in the note for ten q only. Add a sentence that its statement and certificate apply verbatim to any odd q for which the program certifies, or restate it per q.
5. **Remaining runs may fail the same way as q = 69, at either end.** If one does, the same remedy is sound: move `epsq_lo` down or `epsq_hi` up and keep the claims. I suggest making 0.99e-8 the default `epsq_lo` for all q.

## ITEM 2 (`kappa_ball`, ρ = max(|θ|, |1−θ|)): CORRECT

- **Coefficient bound.** |ℓ_n| ≤ (|θ|ⁿ + |1−θ|ⁿ)/n ≤ 2ρⁿ/n ≤ 2ρⁿ for every θ in the ball, once ρ ≥ sup max(|θ|, |1−θ|). `abs_ub` on each ball followed by `arb_max` gives exactly that.
- **Tail sum.** Σ_{k>K} 2ρ^{k+1} x̂^k = 2ρ(ρx̂)^{K+1}/(1 − ρx̂). The code computes t = ρ·xh and tl = 2ρ·t^{K+1}/(1−t), gated by a certified `arb_lt(t, 1)`. This matches.
- **Per-coefficient step.** Coefficient j is bounded by T̂(X̂(τ))/τ^j with τ = 1/2. This needs only non-negative majorant coefficients, and truncating X to i < n is harmless because coefficient j < n of the composition depends only on X₀..X_j.
- **Nothing else in the tail used ρ = 1−θ.** The convergence condition is the same ρx̂ < 1, the Horner part uses the `LB` balls, and there is no sign or alternation argument.

Minor points, none affecting soundness:

1. **The old code was probably already sound.** If OMb was built as 1 − THb, then `arb_get_mag` on the ρ ball gives 1 − θ_min, which is ≥ θ_max whenever the ball's midpoint is ≤ 1/2. The change is a strengthening, not a bug fix.
2. **Other places may assume θ ≤ 1/2 over the whole ball.** I could not see the rest of `h4_free.c`. Check any step using the sign of δ = 1 − 2θ, or monotonicity in θ evaluated at an end point. Also update the note's "ρ = 1 − θ, as 1 − θ ≥ θ" wording for Theorem 6.
3. **`abs_ub` must return a true upper bound.** That means |mid| + rad rounded up. I took the stated behaviour as given.
