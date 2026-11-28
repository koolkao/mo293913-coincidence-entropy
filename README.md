# Maximal joint entropy of independent X, Y with given P(X = Y): an answer to MathOverflow 293913 (preliminary)

Version 0.1.1 (preliminary, 28 November 2026). v0.1.1: Harremoës–Topsøe (2001) read and credited.

## 1. The question and the results

MathOverflow [293913](https://mathoverflow.net/questions/293913) (Nikita, 2018; no answers when checked on
28 November 2026) asks: for independent X, Y with values in {0, …, q−1} and P(X = Y) = ε, what is the maximal
entropy H(X, Y), and where is it attained? The asker conjectured the optimum P(X=0) = P(Y=0) = α,
P(X=k) = P(Y=k) = (1−α)/(q−1), with α² + (1−α)²/(q−1) = ε. A comment notes that this cannot work for ε < 1/q.

| Case | Result | Status |
|---|---|---|
| ε ≥ 1/q, every q | **Theorem 1.** The asker's hypothesis is true: max H(X,Y) = 2H(α, β, …, β), α = (1 + √((q−1)(qε−1)))/q, β = (1−α)/(q−1), attained only at p = r = (α, β, …, β) up to permutation | paper proof; referee Fable: CORRECT |
| ε < 1/q, q even | **Theorem 2.** max H(X,Y) = −q(h log h + ℓ log ℓ), h, ℓ = (1 ± √(1−qε))/q, attained only when P(X = i) = h on one half of the points and ℓ on the other, and Y is X with the halves swapped | paper proof (duality certificate); referee Fable: CORRECT |
| ε < 1/q, q odd | ε = 0 is exact (log((q−1)/2) + log((q+1)/2)); for 0 < ε < 1/q only a strict upper bound and numerics | **OPEN** |

No part is in Lean yet. Here H(X,Y) = H(X) + H(Y) by independence, with natural logarithms.

## 2. Proof ideas

- **Theorem 1.** With m = (p+r)/2, concavity gives H(p) + H(r) ≤ 2H(m), and Σm² ≥ ⟨p,r⟩ = ε. Moving m toward the
  uniform law reduces to Σm² = ε exactly. At fixed index of coincidence Σm², the entropy is maximised by
  (α, β, …, β): a perturbation argument excludes zero coordinates, Lagrange multipliers give at most two values,
  and a second-order condition shows that the larger value occurs once.
- **Theorem 2.** A Lagrangian certificate: G(a,b) = φ(a) + φ(b) − κ(a+b) − λab (φ(t) = −t log t) is at most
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

| File | What it is |
|---|---|
| `NOTE.md` | statements and proofs (Theorems 1, 2; odd-q remarks) |
| `code/search_eps_ge_1_over_q.py` | ε ≥ 1/q: compares the hypothesis with two-level laws and with SLSQP over all (p, r) (60 starts), q ≤ 6 |
| `code/search_eps_lt_1_over_q.py` | ε < 1/q: SLSQP over all (p, r) (80 starts), q = 2, …, 6 |
| `code/check_certificate.py` | grid check of the Theorem 2 certificate G ≤ G(h,ℓ) for q = 2, 4, 6, 8 |
| `code/*.out` | their outputs |
| `reviews/` | the referee reports (Fable) |

The scripts need Python 3 with numpy and scipy. They are numerical illustrations, not part of the proofs.

## 5. Authorship, AI disclosure, license

- Ming-Chih Kao (Stanford University, GitHub @koolkao).
- The proofs, code and text were written by Claude Code agents (Anthropic), directed by the owner. Fable
  refereed both theorems. The owner directed the work and is responsible for it.
- Code and text: Apache License 2.0 (`LICENSE`). The question is by Nikita on MathOverflow (CC BY-SA 3.0).
