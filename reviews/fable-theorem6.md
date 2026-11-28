# Referee report on Theorem 6 (`h4_free.c`, v0.8.0 draft)

**Verdict: CORRECT WITH MINOR FIXES.** There is one proof-critical gap, a floating-point rounding sliver in the coverage of Part P. It needs a one-line fix and a re-run. Everything else I checked is sound. This was done by reasoning only; nothing was compiled or run.

## Proof-critical

**1. `h4_free.c:354` — the upper P₃ limit of Part P can round down, leaving a sliver just above a = A₁ uncovered.**
- The call is `pbox(PC, 1-t0*A1, t0, t1, 0)`, with `1-t0*A1` evaluated in doubles (two roundings to nearest).
- If the result is below the real number 1 − t0·A₁ (possible; the shortfall is at most about 7·10⁻¹⁷), then layouts with θ ∈ [t0, t0 + tiny] and a ∈ (A₁, A₁ + ~2·10⁻¹⁶) have P₃ = 1 − θa above the covered range.
- Part C stops exactly at the double A₁, and the crossing argument needs every a\* > A₁ with y < 15 to be in Part P. A first zero a\* in the sliver is not excluded.
- Fix (either one), then re-run all three modes:
  - pad the limit upward, e.g. `1 - t0*A1*(1-1e-9)` or two `nextafter` steps towards 1; extra boxes with a < A₁ are harmless, since the DOM and r claims are simply certified there too;
  - or run Part C to a slightly larger A₁ than Part P uses.

There is no other coverage gap:
- **θ strips and grid cells** (`:341`, `:347`, `:360-361`): neighbours share endpoints because the same expression is evaluated; the first endpoint is TLO and the last is forced to THI/UHI/VHI.
- **Bisection**: children share the midpoint. The geometric split `sqrt(p0*p1)` (`:245`) lies strictly inside when p1 > 4·p0.
- **Cut at P_c** (`:349-352`): y > 15 is certified at P₃ = P_c on each whole strip, and y decreases in P₃ at fixed θ.

## Checked and found correct

**(1) Lemma 6.1 and the mirror.**
- From (K): u_k = λe^{−1−α}e^{−v_k} and v_k = λe^{−1−β}e^{−u_k}. So u₁ = u₃eˢ and v₁ = v₃exp(−u₃(eˢ−1)), which gives φ_{u₃,v₃}(s) = 0.
- θu₁ + (1−θ)u₃ = L = θv₁ + (1−θ)v₃ gives θ(s′ + s) = v₃ − u₃, so the θ formula holds.
- Mirror: e^{s′} = v₃/v₁, so v₁(e^{s′}−1) = s and u₁(1−e^{−s}) = u₁ − u₃ = s′. And (1−θ)(s + s′) = (s + s′) − (v₃ − u₃) = u₁ − v₁.

**(2) θ-free margins.**
- AB = u₃v₃e^{u₃+v₃} gives w + log w = (u₃ + v₃ + log u₃v₃)/2, so (H4) ⇔ Q(u₃, v₃) > 0.
- (H2, k = 1) is 1 − uv at the mirrored point.

**(3) Crossing argument.**
- The set {a ∈ [A₁, a′] : M ≤ 0} is closed and non-empty, and M(A₁) > 0, so a\* > A₁ and M(a\*) = 0. Also y(a\*) ≤ y(a′) < 15 because y increases in a.
- At X the margin is zero, so neither sign alternative holds on its box.
- The corner alternative fails because r(X) ≥ ρ (Part P).
- The φ alternative contradicts Lemma 6.1, since θ ∈ [3/7, 1/2) ⊂ [3/7d, 1/2] and 1 − θ ∈ (1/2, 4/7] ⊂ [1/2, 4/7⁺]. Both inclusions are checked in Arb at `:330-331` and `:335-336`.
- Lemma T: I re-derived the (H2) and (H4) parts. They use only θ ∈ [3/7, 1/2) (the bounds e^{−θy}/θ ≤ (7/3)e^{−3y/7}, 1−θ > 1/2, θ(1−θ) ≤ 1/4, and W\* increasing in θ). The integrality step δ/θ = 1/m appears only in (H3). The constants at y = 15 reproduce by hand: 0.003768, 0.001106, D > 0.9951, 0.0917, c ≈ 0.01393, 0.2562.

**(4) Code.**
- **Part C** (`:40-178`):
  - Tail majorant: valid for a ball θ because ρ = 1−θ ≥ θ on [TLO, 1/2], and `arb_get_mag` takes the supremum over the box.
  - B bracket: B²κ(−aB) = g_{1−θ}(aB)/a² is increasing in B.
  - Linear recursions: F_B = 2B₀κ(X₀) − ξB₀²κ′(X₀) (`:105-106`) and f′ = 1 + 1/W₀ (`:132`) are right, and F_B ≠ 0 is checked.
  - Assembly: the remainder coefficient N is taken at the ball [0, A₁] from an (N+1)-term run (`:167`, `:172`). Dropping c₀…c_{v−1} is justified by `cusp_symbolic.py`, which proves identities in θ for the same formulas. `USE`/`VAL` select M₀, M₁, M₃ with orders 2, 2, 4.
- **Part P** (`:214-246`):
  - `gfun(g,NULL,OM,TH,x)` is g_{1−θ}.
  - `bbr` certifies g(lo) < inf Y and g(hi) > sup Y, with hi·(1−θ) < 1 certified.
  - u₃ = LP₃, v₃ = L(1 + θb), r = Lθ(a+b)/2; the mirror formulas (`:229-231`) are right.
  - All five DOM/r comparisons are Arb `ge`/`le` against exact doubles.
- **Part G**:
  - `wbracket` (`:84-85`) certifies f(lo) < 0 at inf s and f(hi) > 0 at sup s.
  - ∂_uQ = 1/(1+u) − w(1+u)/(u(1+w)²) is correct. The mean-value form uses the gradient over the whole box and an exact midpoint. The interval-Newton refinement is the standard contracting form.
  - `phitest`: D increases in s and u. Weight ≤ PHI forces D(s; u₁) ≥ 2r_lo/PHI, so s > s_a. Weight ≥ PLO forces D(s; u₀) ≤ 2r_hi/PLO, so s < s_b. Both ends are re-certified after the double bisection (`:307`, `:310`).
  - `phipos`: the lower bound v₀(1 − exp(−u₀·expm1(s₀))) − s₁ is valid for s₀ ≥ 0, u, v > 0.
  - Corner dismissal (`:315`): the 10⁻¹² factor dominates the double rounding, so the true max r on the box is < RHO.
- **Exit logic** (`:343`, `:357`, `:364-365`): CERTIFIED only if `!negctl`, parts is exactly "CPG", and no part returned early.

**(5) Output.**
- Three CERTIFIED runs with exit 0.
- Box counts (2832, 256 strips, 64×64 grid) match the text.
- The "seen" hulls lie inside DOM with r ≥ 0.1049 and 0.1250.
- The negative controls fail in Part G, as expected.

## Cosmetic / text

2. **Theorem 6 proof and certificate text**: Part G has four outcomes, not three. Add "or r < ρ on the whole box (excluded by Part P)". The output's "corner 78/45/41" boxes are otherwise unexplained.
3. **Lemma T statement** is for θ = m/q. Restate its (H2)/(H4) parts for real θ ∈ [3/7, 1/2), since Theorem 6 cites the proof and not the statement.
4. **"Why it works"**: "its θ-derivative is O(a)" looks wrong. The coefficients of a⁰…a³ vanish identically in θ, so ∂_θM₃ = O(a⁴). Presumably the ball enclosure of the derivative is meant; reword.
5. **Text** says A₁ = 0.3; say "the double nearest 0.3", as Lemma C does. "About 1–2 min each" should be about 1.5–2.6 min (89–154 s).
6. `h4_free.c:159` comment: "M3 = O(delta)" should refer to M₂ (H3).
7. `:272` comment says two Newton steps; the loop does three.
8. `:333-334`: an unrecognised `H4_MODE` silently runs H4. Reject unknown values.
9. `:355`: in mirror mode the label prints "(u3,v3)" for the point (v₁, u₁).
10. `:36-38`: the tail bound needs θ ≤ 1/2. Add an Arb assertion in `settheta` in case THI is ever changed.
11. `:238-239`: the "seen" values are hulls of enclosures, not true ranges (e.g. u₃ ≤ 1.097 although u₃ < 1 near a = A₁). Say so in the text if they are quoted.
12. **Corollary 6.1** depends on the pending (H3) batch. Keep it marked conditional until that log exists.
