# Maximal joint entropy of independent X, Y with given P(X = Y): an answer to MathOverflow 293913 (preliminary)

Version 0.8.1 (preliminary, 28 November 2026). v0.8.1: Corollary 3.2 (computer-assisted): the balanced two-block layout and its mirror are the only maximisers for every odd q with 7 ≤ q ≤ 121 and every 0 < ε < 1/q (per-q runs of `odd_cusp.c` and `odd_certify.c` for the 48 further q, log `code/allq.out`, strict check `code/allq_check.py`, plus Lemma T). Fable: CORRECT WITH MINOR FIXES, applied (`reviews/fable-corollary-3-2.md`). v0.8.0: Theorem 6 (computer-assisted, `code/h4_free.c`): hypotheses (H2) and (H4) of Theorem 3 hold for every odd q ≥ 7 and every 0 < ε < 1/q, by a θ-free reformulation (the margins depend only on (u₃, v₃), and the layout weight is a function of (u₃, v₃) and one root) and a crossing argument; so for any odd q only (H3) remains. Fable (fresh-context referee): CORRECT WITH MINOR FIXES, applied (`reviews/fable-theorem6.md`). v0.7.1: fixes from the Astra 6.2 and Gemini 4 Neon reviews of v0.5.0–v0.7.0 (`reviews/prepub-v070-*.md`): a rounding direction in the q = 3 certifier (STRIPC, `code/q3_certify.c`) corrected and all q = 3 and q = 5 runs redone (same results), outward decimal printing and extra finiteness checks in `code/q5_certify.c`, wording. v0.7.0: Theorem 5 / Corollary 5.1, q = 5 settled (computer-assisted, FLINT/Arb, `code/q5_certify.c`) for 6.82·10⁻¹² ≤ 5ε ≤ 0.9942, by the priced problem of Theorem 4, a structure lemma (maximisers take at most three values, the middle one once) and a Rolle test; Fable: CORRECT WITH MINOR FIXES, applied (`reviews/fable-theorem5.md`). v0.6.0: the end ranges qε > 0.9999 (Lemma C, computer-assisted: exact Taylor coefficients + Arb remainder, `code/odd_cusp.c`) and qε < 1.00000004·10⁻⁸ (Lemma T, paper proof, constants checked by `code/tail_check.py`), so Corollary 3.1 now holds for every 0 < ε < 1/q for the ten listed q. Fable (fresh-context referee): CORRECT WITH MINOR FIXES, applied (`reviews/fable-end-ranges.md`). v0.5.0: Theorem 4 / Corollary 4.1, q = 3 settled (computer-assisted, FLINT/Arb) for 9.18·10⁻⁷ ≤ 3ε ≤ 0.8416. v0.4.1: fixes from the Astra 6.2 and Gemini 4 Neon reviews of v0.4.0 (endpoint checks in `odd_certify.c`, regenerated log, scope wording). v0.4.0: Corollary 3.1, odd q proved (computer-assisted, FLINT/Arb) for ten values of q and 1.00000004·10⁻⁸ ≤ qε ≤ 0.9999. v0.3.0: Theorem 3 (odd q, a counting certificate) and odd-q numerics. v0.1.1: Harremoës–Topsøe (2001) read and credited. v0.2.0: Lean proof
of Theorem 2; fixes from the Astra 6.2 and Gemini 4 Neon pre-publication reviews.

## 1. The question and the results

MathOverflow [293913](https://mathoverflow.net/questions/293913) (Nikita, 2018; no answers when checked on
28 November 2026) asks: for independent X, Y with values in {0, …, q−1} (q ≥ 2) and P(X = Y) = ε, what is the maximal
entropy H(X, Y), and where is it attained? The asker conjectured the optimum P(X=0) = P(Y=0) = α,
P(X=k) = P(Y=k) = (1−α)/(q−1), with α² + (1−α)²/(q−1) = ε. A comment notes that this cannot work for ε < 1/q.

| Case | Result | Status |
|---|---|---|
| 1/q ≤ ε ≤ 1, every q ≥ 2 | **Theorem 1.** The asker's hypothesis is true: max H(X,Y) = 2H(α, β, …, β), α = (1 + √((q−1)(qε−1)))/q, β = (1−α)/(q−1), attained only when the laws p of X and r of Y are both (α, β, …, β), up to one common permutation of the values | paper proof; referees CORRECT (see below) |
| 0 ≤ ε < 1/q, q even | **Theorem 2.** max H(X,Y) = −q(h log h + ℓ log ℓ), h, ℓ = (1 ± √(1−qε))/q, attained only when P(X = i) = h on one half of the points and ℓ on the other, and the law of Y assigns ℓ to the first half and h to the second (up to a permutation of the values) | paper proof (duality certificate); referees CORRECT; Lean-checked |
| 0 ≤ ε < 1/q, q odd | ε = 0 is exact (log((q−1)/2) + log((q+1)/2)). **Theorem 3** (conditional): if the balanced two-block KKT layout (m = (q−1)/2 coordinates (x₁, y₁), m + 1 coordinates (x₃, y₃)) satisfies four explicit inequalities (H1)–(H4), it and its mirror are the only maximisers. **Corollary 3.1** (computer-assisted, ball arithmetic): (H1)–(H4) hold, so the balanced layout is the unique maximiser up to mirror and permutation, for q = 7, 9, 11, 13, 15, 21, 31, 41, 61, 101 and every 0 < ε < 1/q (v0.6.0: end ranges by Lemmas C and T); (H4) is violated at the grid points checked for q = 3, 5 (numerics). Numerical layout scans (finite grids, not a proof) for q = 3, 5, 7, 9 find the balanced two-block layout optimal | Theorem 3: paper proof; Corollary 3.1: certified computation; referees: Fable CORRECT WITH MINOR FIXES for both (applied), Astra 6.2 and Gemini 4 Neon CORRECT (v0.4.0 review; fixes applied in v0.4.1); **Theorem 4 / Corollary 4.1** (q = 3, computer-assisted): the balanced two-block layout and its mirror are the only maximisers for 9.18·10⁻⁷ ≤ 3ε ≤ 0.8416 (Fable: CORRECT WITH MINOR FIXES, applied); **Theorem 5 / Corollary 5.1** (q = 5, computer-assisted): the same for 6.82·10⁻¹² ≤ 5ε ≤ 0.9942 (v0.7.0); **Theorem 6** (v0.8.0, computer-assisted): (H2) and (H4) for every odd q ≥ 7; **Corollary 3.2** (v0.8.1): every odd q ≤ 121, every ε; odd q ≥ 123 (only (H3) left) and the q = 3, 5 end ranges: **OPEN** (conjecture: balanced two-block) |

Theorem 2 is checked in Lean 4 / Mathlib (bound and attainment; not the uniqueness of the maximiser); Theorem 1 and the odd-q remarks are not in Lean. Here H(X,Y) = H(X) + H(Y) by independence, with natural logarithms.

## 2. Proof ideas

- **Theorem 1.** With m = (p+r)/2, concavity gives H(p) + H(r) ≤ 2H(m), and Σm² ≥ ⟨p,r⟩ = ε. Moving m toward the
  uniform law reduces to Σm² = ε exactly. At fixed index of coincidence Σm², the entropy is maximised by
  (α, β, …, β): for 1/q < ε < 1, a perturbation argument excludes zero coordinates, Lagrange multipliers give at
  most two values, and a second-order condition shows that the larger value occurs once (ε = 1/q and ε = 1 are
  immediate: the uniform law and a point mass).
- **Theorem 2.** For ε = 0 the supports of p and r are disjoint, and log s + log(q − s) ≤ 2 log(q/2). For
  0 < ε < 1/q, a Lagrangian certificate: G(a,b) = φ(a) + φ(b) − κ(a+b) − λab (φ(t) = −t log t) is at most
  G(h,ℓ) for all a, b ≥ 0, with equality only at (h,ℓ) and (ℓ,h). Summing over the q coordinates gives the bound,
  and parity is needed only to realise it.

NOTE.md has the full proofs.

## 3. What is standard and what is new

- Step 3 of Theorem 1 (maximum entropy at fixed index of coincidence) is known: it is the upper arc of
  Theorem II.1 in Harremoës–Topsøe, IEEE Trans. Inform. Theory 47(7) (2001) 2944–2960, doi:10.1109/18.959272 (read;
  see NOTE.md, Remarks). Our proof of it is self-contained, and we claim no priority for it. Their paper does not
  treat independent pairs with a constraint on P(X = Y), so the rest of Theorem 1 and Theorem 2 are not in it.
- In our search (MathOverflow, Zenodo, GitHub; 28 November 2026) we found no answer to MO 293913 and no statement
  of Theorem 2. A full literature search has not been done yet. This is a preliminary release.

## 4. Contents and checks

**Lean (Theorem 2).** Requirements: [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.33.1) and
Mathlib (commit `0df444a360eaa60ab8c11dca51a86af692955474`) are pinned by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```
lake exe cache get   # downloads the compiled Mathlib (several GB)
lake build           # builds MO293913Statement.lean, MO293913.lean and Check.lean
```

The build prints `#print axioms` for `OMA.solution` and `MO293913Check.theorem2`; each must report only
`[propext, Classical.choice, Quot.sound]`. `BUILD-LOG.txt` records a build from a fresh clone. The Lean sources use
no proof placeholders, no added axioms and no `native_decide`.


| File | What it is |
|---|---|
| `NOTE.md` | statements and proofs (Theorems 1, 2, 3; odd-q numerics; the Lean summary) |
| `MO293913Statement.lean`, `MO293913.lean` | the Lean statement and proof of Theorem 2 |
| `Check.lean` | an independent restatement, and the axiom report |
| `BUILD-LOG.txt` | a fresh-clone build on the pinned toolchain |
| `code/search_eps_ge_1_over_q.py` | ε ≥ 1/q: compares the formula with the best two-level laws (q = 2, …, 6, 8, 10) and with SLSQP over all (p, r) (60 starts, q = 2, …, 6), at interior ε; asserts agreement |
| `code/search_eps_lt_1_over_q.py` | ε < 1/q: SLSQP over all (p, r) (80 starts, q = 2, …, 6, four interior ε); asserts agreement with Theorem 2 for even q; prints candidates for odd q |
| `code/check_certificate.py` | finite-grid check of the Theorem 2 certificate G ≤ G(h,ℓ) for q = 2, 4, 6, 8; prints the predicted values |
| `code/odd_scan.c` | odd q: numerical p-space grid scan of the two-type and three-type layouts (C; not a proof) |
| `code/odd_certify.c` | odd q: rigorous FLINT/Arb certification of (H1)–(H4) along the balanced family (Corollary 3.1); log in `odd_certify.out` |
| `code/cusp_symbolic.py` | exact symbolic (sympy) cusp expansion of the four margins with θ symbolic: low-order coefficients vanish identically, leading ones in closed form (for every m); log `cusp_symbolic.out` |
| `code/q5_certify.c` | q = 5: rigorous FLINT/Arb certificate of statement (C5) of Theorem 5 (Corollary 5.1); log in `q5_certify.out` |
| `code/odd_cusp.c` | odd q: certification of (H1)–(H4) at the cusp 0 < a ≤ 0.0207 (qε ≥ 0.9999) by exact rational Taylor coefficients and an Arb Lagrange remainder (Lemma C); log in `odd_cusp.out` (with the q = 5 negative test) |
| `code/tail_check.py` | the numerical constants of Lemma T (ε → 0), certified with python-flint; log in `tail_check.out` |
| `code/odd_cusp_direct.py` | mpmath cross-check of the margins at a point (used with `CUSP_EVAL=a ./odd_cusp …`; not part of the proof) |
| `code/allq.out`, `code/allq_check.py` | Corollary 3.2: per-q runs for the 48 odd q in [17, 121] outside Corollary 3.1, and their strict check |
| `code/h4_free.c` | Theorem 6: (H2), (H4) for every θ ∈ [3/7, 1/2] (cusp Taylor in θ-boxes, a priori location, θ-free crossing test); log in `h4_free.out` (with negative controls) |
| `code/q3_certify.c` | q = 3: rigorous FLINT/Arb certificate of statement (C) of Theorem 4 (Corollary 4.1); log in `q3_certify.out`, per-slab data in `q3_slabs.log.xz` |
| `code/odd_hypotheses.py` | odd q: checks (H1)–(H4) of Theorem 3 at the best balanced layout (mpmath, 40 digits); outputs `odd_hypotheses.out` (q ≥ 7) and `odd_hypotheses_q35.out` (q = 3, 5) |
| `code/*.out` | their outputs |
| `reviews/` | the referee reports: Fable (an Anthropic model), and the pre-publication reviews by Astra 6.2 and Gemini 4 Neon |

The scripts need Python 3 with numpy, scipy and mpmath; `odd_scan.c` needs a C compiler (`cc -O3 odd_scan.c -lm`); `odd_certify.c` needs FLINT 3 (`cc -O2 odd_certify.c -lflint -lmpfr -lgmp -lm`). `odd_cusp.c` builds the same way. `odd_certify.c`, `odd_cusp.c`, `tail_check.py` (python-flint) `q3_certify.c` and `q5_certify.c` are parts of the computer-assisted proofs of Corollaries 3.1, 4.1 and 5.1. All other scripts (`odd_cusp_direct.py`, the other `*.py` and `odd_scan.c`) are numerical illustrations, not part of the proofs.

## 5. Authorship, AI disclosure, license

- Ming-Chih Kao (GitHub @koolkao).
- The proofs, code and text were written by Claude Code agents (Anthropic), directed by the owner. All referees are AI models: Fable (Anthropic) refereed Theorems 1–3 (Theorem 3: v0.3.0; Corollary 3.1 and its program: v0.4.0; Theorem 3 was found with brainstorming help from Fable and Gemini 4 Neon), and Astra 6.2 and Gemini 4 Neon reviewed
  the v0.1.1 package (Theorems 1, 2) before v0.2.0 and the v0.4.0 package (Theorem 3, Corollary 3.1 and its program) before v0.4.1, separately; their fixes are applied. The owner directed the work and is
  responsible for it.
- Code and text: Apache License 2.0 (`LICENSE`). The question is by Nikita on MathOverflow (CC BY-SA 3.0).
