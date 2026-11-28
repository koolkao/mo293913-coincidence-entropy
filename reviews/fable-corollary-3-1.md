**Referee report: Corollary 3.1 and `odd_certify.c`**

The reduction and the program's logic are sound, but the stated range is not what the program certifies: at the lower end, `qε = 10⁻⁸` is missed for five of the ten q on my machine. The `RUNLOG` in the section is an unfilled placeholder and I did not run the full computation, so "all boxes accepted on the full range" rests on a log I have not seen.

## (i) Reduction — correct

I re-derived each step by hand and found no error:

- **Parametrisation.** The two sum constraints hold, `qε = 1 − θ(1−θ)ab`, and `P₁ > 1 > R₁`, `P₃ < 1 < R₃` give the inequalities of (H1). Restricting to `a, b > 0` is harmless, because the corollary only needs one layout per ε to exist.
- **(K) ⇔ `g_θ(a) = g_{1−θ}(b)`.** Subtracting the k = 1, 3 equations gives two expressions for λ; they agree iff `a·log(P₁/P₃) = b·log(R₃/R₁)`, which is the stated identity. Then `λ = q·log(P₁/P₃)/b > 0`, and α, β from k = 1 make k = 3 hold too.
- **Monotonicity.** `g_t` is strictly increasing from 0 to ∞ on `(0, 1/t)`, so `b(a)` is well defined, C¹ and increasing, with `b' = g_θ'(a)/g_{1−θ}'(b)`.
- **Hypotheses.** `u_k = LP_k`, `v_k = LR_k`; (H2) is `u_k v_k < 1`; `λG = u + v + uv` at critical points gives the (H3) form; Remark 3 (the diagonal maximum, `w e^w = √(AB)`, `A = u₃e^{v₃}`, `B = v₃e^{u₃}`) gives the (H4) form.
- **Coverage.** `a ↦ a·b(a)` is continuous and strictly increasing, so `qε(a)` is strictly decreasing and maps `[a_lo, a_hi]` onto `[qε(a_hi), qε(a_lo)]`.
- **Maximum value formula.** Correct.

One remark: uniqueness of `a` follows directly, and globally, from strict monotonicity of `a·b(a)`. The "uniqueness of the maximiser" argument only gives it inside the certified range.

## (ii) Program — an accepted box is a valid proof

- **Enclosure of b.** `broot` moves `lo`/`hi` only on a certified ball sign of `g_{1−θ}(mid) − g_θ(a)`, with exact double inputs. The uncertified `lo = 0` is valid but makes the domain test fail; an uncertified `hi` becomes NaN. Monotonicity of `b` then gives `b([a₀,a₁]) ⊂ [b_l, b_u]`.
- **Bad inputs.** I confirmed that `interval(·, NaN)` and `log` of a non-positive ball are indeterminate and fail every positivity test, so boxes touching 0 or the pole are rejected (reason 1).
- **Enclosure of w.** Both ends are certified by sign evaluations at the exact lower and upper bounds of the `c` ball. `w + log w` is strictly increasing, so the interval contains the root for every `c` in the ball. Uncertified ends are rejected.
- **Derivatives.** `gfun`'s `g'`, the dual operations (including the aliased calls), the derivatives of `P₁, P₃, R₁, R₃`, and `w' = c'·w/(w+1)` are all correct. Finite differences at several `a` for q = 7 agree with the forward-mode values for all four margins to 4–8 digits.
- **Mean-value form.** `M(mid, B_m) + M'(A×B)·hull(a₀−mid, a₁−mid)` is valid: `B_m ∋ b(mid)`, and the box derivative uses `b' ∈ g_θ'(A)/g_{1−θ}'(B)`.
- **θ.** `THb` and `OMb` are rigorous 192-bit enclosures of `m/q` and `(m+1)/q`. They are not exact, so the text should say "rigorous enclosure" rather than "exact ball".
- **Non-rigorous floating point.** The double `TH`, `gd`, `bd`, `a_for` and the initial bisection brackets only choose `a_lo`, `a_hi` and starting points. No accepted box depends on them.
- **Subdivision.** The boxes tile `[a_lo, a_hi]` with shared double endpoints, and any failure exits with `FAILED`.

## Gaps

1. **Endpoints not certified as stated (fixable, but the corollary overstates as written).** `a_lo` and `a_hi` come from an uncertified double bisection, and the program never compares the printed end bounds with the requested range. Reproducing the end computation for all ten q:
   - Upper end: the certified bound is about `0.99990000000000006` for every q, so 0.9999 is covered.
   - Lower end: for q = 9, 13, 15, 41, 101 the certified bound is above `10⁻⁸` (for example `1.0000000037e-8` for q = 9 and `1.0000000324e-8` for q = 101). It is covered for q = 7, 11, 21, 31, 61.
   - These values depend on the platform's libm `log`, so another machine may differ.
   - Fix: run with padded arguments (say `0.99991` and `9.9e-9`) and have the program assert in ball arithmetic that the end bounds bracket the claimed range. Alternatively, state the corollary with the printed end values.

2. **Run log missing.** The section contains the literal placeholder `RUNLOG`. The corollary needs, for each q, the `CERTIFIED` line and the two end bounds. My only acceptance checks were q = 7 on `qε ∈ [0.4, 0.5]` (20 boxes) and tiny boxes at both ends of the range for all ten q, all accepted.

3. **Cosmetic or robustness points, none affecting soundness.**
   - There is no `argc` check, and an even `q` is silently accepted.
   - The three 4M-entry stacks are far larger than a depth-first search of depth 60 needs.
   - `b` and `w` enclosures have double-resolution width. This limits how close to `qε = 1` the method can go, but the (H4) margin at 0.9999 is about `2.6e-11` for q = 7, well above it.
   - "q = 3, 5, where (H4) is false" is not proved by this program. Single sample boxes for q = 3 and 5 do fail with reason 4, which is consistent with the claim.

VERDICT: CORRECT WITH MINOR FIXES
