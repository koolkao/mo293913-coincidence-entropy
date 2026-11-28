# Referee report: Theorem 4 (q = 3) and `q3_certify.c`

I read the text and all 301 lines; nothing was compiled or run, so this covers soundness of the argument and the code, not whether any particular run actually terminates with `CERTIFIED`.

## (1) Mathematics of Theorem 4 given (C): CORRECT WITH MINOR FIXES

Lemmas 4.1–4.3 and steps (i)–(iv) are correct. I rederived each step and found no gap in the logic, only omissions in the statement:

- **(i)** The argument is valid, but "w₁ < w₂ since p*₁ > p*₂" needs λ > 0, which is never stated (fix M1).
- **(ii)** Danskin applies to Ψ on all of ℝ, and (C) pins the maximiser set at every λ ∈ Λ, endpoints included. Both one-sided derivatives therefore equal −ε(λ) on Λ, and the derivative of a convex function is monotone and continuous on the set where it exists.
- **(iii)** F = Ψ + λε forces J_λ = Ψ, so p maximises Φ_λ and r = G_λ(p). The pairing (σp*, σr*) or (σr*, σp*) follows from equivariance of G_λ and Lemma 4.3.
- **(iv)** Correct, again using λ > 0.

## (2) Does the program soundly certify (C) on each slab: YES

I found no soundness bug; every acceptance path proves a true inequality for all λ in the slab, and every failure path fails safe. The points you asked about:

- **Coverage.** The chamber is 0 ≤ s ≤ min(t, 1−3t), with s ≤ 1/4 and t ≤ 1/3, inside the root box [0, 0.375] × [0, 0.25] (l.176). The pruning at l.182–183 discards only boxes with s₀ > t₁ or s₀ > 1−3t₀. Children share the computed midpoint, so there are no gaps, and λ-splits push both halves (l.200). Depth, budget and stack limits all return failure (l.179, l.197).
- **Fiber identity and series.** φ(t+s) + φ(t−s) − 2φ(t) = −tK(s/t), the K coefficients 1/(k(2k−1)), and ω = 2/(2 + e^{−λ(1−3t)}) all check, as does l.126. Dropping the K-terms with k > 8 and using log(1+x) ≤ x both go in the safe direction. The preconditions s₁ ≤ t₀ (l.188) and σ₁ ≤ τ₀ (l.194) give |u| ≤ 1.
- **Tail.** The first dropped cosh term is (λs)¹⁸/18!, and the term ratio is at most (λs)²/(19·20) for k ≥ 9. T(s)/s⁴ is increasing in s, so evaluating at s₁ is valid (l.135–139), and the bound is used only when 1 − (λs₁)²/380 is certified positive.
- **FIBER acceptance** (l.142). G₁ > 0 and G₁ + G₂s₁² > 0 make G₁ + G₂s² positive on (0, s₁], since it is linear in s². The comparison line points are laws (τ ≤ 1/2 exactly when s ≤ t).
- **STRIP bound** (l.144–154). It uses lower bounds of G₁ and G₂. Evaluating at the vertex of a concave quadratic is always an upper bound, so the clipping logic only tightens; otherwise a naive enclosure is used. Non-finite cases leave `bound` at +inf or NaN, which l.189 and l.195 reject.
- **STRIPC** (l.161–165). ψ(t*) − ψ(t) ≥ (κ/2)·dist² is valid because ψ′(t*) = 0 at a certified sign change strictly inside I (l.238–239), and κ is rounded the right way (l.218, `ARF_RND_UP`). If `tsbound` falls back to TS = I the test cannot pass, because the distance is 0 and the bound is ≥ 0. κ, TS and I are computed for the full slab and remain valid on sub-slabs.
- **Mean-value form** (l.95–113). The derivatives −2g₀+g₁+g₂, g₁−g₂ and ⟨p_ref,w⟩−⟨p,w⟩ are correct. Gradients are enclosed over the whole box × LAM, the centre lies in the box, and the box lies in the open simplex (`allpos`), so the segment stays in the domain.
- **Concavity at t = 0 and t = 1/2** (l.211–217, l.284). The variance term 4w₁ + 2w₂ − 4(w₂−w₁)² is right, and −4/p₁ − 2/t ≤ −4/sup p₁ − 2/sup t holds on boxes touching 0. Strict concavity on the closed interval and the STRIPC Taylor bound at t = 0 follow by continuity of ψ.
- **B-chart and rounding** (l.192–193). τ = (1−t+s)/2 and σ = (1−3t−s)/2 are correct, and the corner assignments for min and max are correct. The double rounding error is at most about 3·10⁻¹⁶ for these magnitudes, below the 10⁻¹⁵ outward pad. A padded τ₁ > 1/2 only enlarges the enclosure.
- **Doubles.** They enter Arb exactly (`arf_set_d`). double(1/3) < 1/3 and the next double is > 1/3, so l.283 really gives I_A ⊂ [0, 1/3) and I_B ⊂ (1/3, 1/2]. Long-double numerics (`tstar`, `tnewton`) only choose candidates and are never trusted.
- **`eps_at`.** It brackets a certified sign change of ψ′ inside I_A, which by strict concavity is t_A, so the ε enclosures are valid.

## (3) Required fixes

None changes the verdict; M1–M3 and P1–P2 are the ones I would insist on.

**Text**

- **M1.** State Λ ⊂ (0, ∞) in (C) and Theorem 4 (the program enforces λ_lo > 3, l.265). It is used in (i) and (iv).
- **M2.** State the certified ε-range from the printed enclosures: [upper bound of ε(λ_hi), lower bound of ε(λ_lo)]. Give the actual λ_lo, λ_hi and run logs. Glued runs must share endpoints as identical decimal strings.
- **M3.** Add the one-line proof of the STRIPC inequality (ψ′(t_A) = 0, Taylor, limit at t = 0), and say κ and (τ₀, τ₁) are also used on I_B.
- **M4.** In (C), say I_A and I_B are closed intervals, constant per slab. In the theorem, t_A is well defined only after step (i), so move its definition or add a forward reference.
- **M5.** Fix the header comments. Lines 16–17 describe a Γ-test and a bound s₁²·max(0, −Γ) that the code does not implement. Lines 4–5 claim the program certifies "exactly one point in I_A and one in I_B", which is a consequence of Lemma 4.3, not of the code.

**Program**

- **P1.** l.192–193: replace the bare double arithmetic plus 10⁻¹⁵ pad with Arb or `nextafter` outward rounding, or document the IEEE binary64 / no `-ffast-math` assumption and the error bound.
- **P2.** l.300: `CERTIFIED` is printed even when `ok1` or `ok2` fail, with only the exit code differing. Print it conditionally.
- **P3.** l.133–134: a NaN lower bound gives `arf_sgn == 0` and the term is silently skipped. This is harmless today, because G₁ would be NaN too, but add an explicit `arb_is_finite(C)` check that fails the test.
- **P4.** l.285: the return values of the `cert_conc` re-runs are ignored. They are deterministic repeats of l.283–284, but assert them, or collect κ in the first pass.
- **P5.** l.236–239: when `tsbound` fails, set an explicit "STRIPC disabled" flag instead of relying on dist = 0.
- **P6.** l.269–270: guard against `l0 + h == l0`, which gives an infinite loop of degenerate slabs (no false certificate, but no termination).
- **P7.** Remove dead code: `best`, l.224, `cnt[8%8]`, the `powl(...,0)` factor at l.246. Free the `arb_get_str` strings.
- **P8.** Log per-slab I_A, I_B, κ and TS so the certificate can be audited independently.
