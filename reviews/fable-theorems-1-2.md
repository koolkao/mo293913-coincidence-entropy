# Referee report: MO 293913, Theorems 1 and 2

**Verdicts.** Theorem 1 is CORRECT. Theorem 2 is CORRECT. The odd-q remarks are correct as far as they claim anything rigorous, but the lower-bound remark is a conjecture and its restriction to two-block configurations is not justified. I found nothing WRONG; the findings below are one GAP (odd q) and several NITs. I re-derived every step by hand, with no tools.

## Theorem 1 (ε ≥ 1/q): CORRECT

- **Step 1.** Correct: Σm² − ⟨p,r⟩ = |p−r|²/4, and strict concavity gives equality iff p = r.
- **Step 2.** Correct. The intermediate-value argument works, and strictness holds because H(u) > H(m) for m ≠ u, so Σm² > ε forces H(m) < H(m_t) ≤ f(ε).
- **Step 3(a), Case 1.** Correct. Explicitly v₁ = bt/(a−b), v₂ = −at/(a−b); Σnv = 0 uses n_j = 0; the O(t²) correction along e₁−e₂ costs O(t²) in entropy; all coordinates stay non-negative. The gain t log(1/t) dominates.
- **Step 3(a), Case 2.** Correct. The constraint reduces to s² − st + t² − t/k = 0, so s = √(t/k)(1+o(1)). The second-order loss is −k s²(1+o(1)) = −t(1+o(1)), which is O(t). The cases are exhaustive, and k ≥ 2 follows from c < 1.
- **Step 3(b).** Correct. g'' = 1/t² > 0, so there are at most two values, and g(a) = g(b) with a > b forces g'(a) > 0.
- **Step 3(c).** Correct. The sign convention of L matches (b); e_i − e_j lies in T when n_i = n_j; the quadratic form is 2(−1/a − 2ν) > 0, a contradiction. The quadratic q a² − 2a + 1 − c(q−1) = 0 gives the stated root, and a > b is equivalent to taking the plus sign.
- **Step 4 and endpoints.** Correct, including ε = 1/q and ε = 1.

Findings:

- **NIT (3(c)).** "Maximiser is D_c" uses existence (stated in Step 2) plus "every maximiser has this form". Say so in one clause.
- **NIT (statement).** At ε = 1 the formula needs the convention 0·log 0 = 0, since β = 0.
- **NIT (remark).** For q = 2 the two roots of the asker's equation give the same law up to permutation. For q > 2 the root α < 1/q is a different, non-optimal critical point; worth one sentence.
- **NIT (notation).** α is reused in Theorem 2 as a Lagrange multiplier. Rename it.

## Theorem 2 (ε < 1/q, q even): CORRECT

**Setup.** Verified: hℓ = ε/q; Σp* = 1; ⟨p*,r*⟩ = ε; the value is −q(h log h + ℓ log ℓ); the two expressions for α agree. Your two quoted numerical values check by hand: I get 2.34043 for q = 4, ε = 0.15 and 3.15135 for q = 6, ε = 0.1.

**The claim G ≤ G(h,ℓ).**

- **Reduction to G\*.** Correct. ∂ₐG = −log a − 1 − α − λb and G is strictly concave in a on [0,∞). At a*, φ(a*) − αa* − λa*b = a*, so G*(b) = a*(b) + φ(b) − αb. Equality G = G* holds only at a = a*(b), and a = 0 is excluded.
- **Sign of G\*''.** Correct. G*' and G*'' are as stated. b·G*'' = λ²e^{−1−α}·b e^{−λb} − 1 equals −1 at b = 0 and tends to −1 at ∞, with a unimodal middle term. So the pattern is −, possibly +, − with at most two sign changes.
- **Zero counting.** Correct. G*' is strictly monotone on each of at most three pieces, with G*'(0+) = +∞ and G*'(∞) = −∞, so it has at most three zeros.
- **Identification of zeros.** Correct. a*(ℓ) = h, a*(h) = ℓ, G*'(ℓ) = G*'(h) = 0, and G*(ℓ) = G*(h) by symmetry. Rolle gives a zero strictly between, so the zeros are exactly ℓ < z₂ < h.
- **Boundary b = 0.** Correct. G* is continuous at 0 and increasing near 0.

**Conclusion and equality case.** Correct. ΣG(p_i,r_i) = H(p)+H(r) − 2α − λε, and qG(h,ℓ) is the same expression at (p*,r*). The count (n − q/2)(h − ℓ) = 0 is right.

**ε = 0.** Correct: |S|(q−|S|) ≤ q²/4.

Findings:

- **NIT (zero counting).** "If three distinct, z₁, z₃ are local maxima" silently assumes each zero lies in the interior of a different monotone piece. It is true: a zero at a turning point of G*' is a non-crossing zero and leaves at most two zeros in total. Add that sentence.
- **NIT (Rolle).** The parenthetical "G* is not constant on [ℓ,h]" is unnecessary; Rolle applies directly, and constancy would contradict "at most three zeros" anyway.
- **NIT (ε = 0 equality).** The equality case is asserted in the theorem but not spelled out in the proof. It needs |S| = q/2 with both laws uniform on their supports, which is (p*,r*) with ℓ = 0.
- **NIT (log base).** a* = e^{…} assumes natural logarithms. Say so.

## Odd-q remarks

- **ε = 0 value.** Correct.
- **Upper bound.** Correct. The certificate never uses parity except for feasibility of (p*,r*). Strictness follows since equality needs n = q/2.
  - **NIT.** "Verbatim" holds only for ε > 0, since λ = ∞ at ε = 0. At ε = 0 the strict inequality follows from the direct count instead: log((q²−1)/4) < 2 log(q/2).
  - **NIT.** The bound is not tight, and the remark should say so.
- **Lower bound / two-block optimum: GAP.** This is a conjecture supported by numerics, and you label it "not proved", which is fair. But the restriction to two-block configurations has no structural justification.
  - Stationarity gives p_i = e^{−1−μ₁−λr_i} and r_i = e^{−1−μ₂−λp_i}. These two curves can meet in up to three points, by the same unimodality count as in your G* analysis.
  - So critical configurations can have three distinct pair-types, for example (q−1)/2 pairs (h',ℓ'), (q−1)/2 pairs (ℓ',h') and one diagonal pair (z,z).
  - A middle value taken once is exactly what the second-order exchange argument of Theorem 1, Step 3(c) cannot exclude.
  - Three-type configurations lose at ε = 0, q = 3 (value 0 against log 2). I could not rule them out near ε = 1/q, where the problem is degenerate to low order.
  - To close this, either compare the three-type family explicitly, or state the claim as "full-space numerics return two-block optima" if that is what the script does. The wording "find the global optimum among these" is ambiguous.

## Literature

- **Theorem 1, Step 3.** I know this as a published result: the maximum of Shannon entropy at fixed index of coincidence Σn² is attained by laws of the form (a, b, …, b) with a ≥ b. My recollection is that this is in Harremoës–Topsøe, "Inequalities between entropy and index of coincidence derived from information diagrams", IEEE Trans. Inform. Theory 47 (2001) 2944–2960. I also recall related extremal results on Shannon entropy versus ℓ_α-norm (Sakai–Iwata, around 2016) and Berry–Sanders (2003). This is from memory, not checked here, so your "cite only after reading" caveat should stay.
- **Reduction of the two-variable problem to that result (Steps 1–2).** Elementary; I do not know a specific source.
- **Theorem 2.** I do not know this result, or the certificate, in the literature. I also cannot say from memory whether the MO question has an answer covering it. Treat it as possibly new, pending a search.
