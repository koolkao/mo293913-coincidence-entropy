import MO293913

/-!
# Independent check: Theorem 2 of NOTE.md, restated without the statement file's definitions

For even `q ≥ 2` and `0 ≤ ε < 1/q`: every pair of laws `p, r` on `Fin q` with `∑ p i * r i = ε` (that is,
`P(X = Y) = ε` for independent `X ~ p`, `Y ~ r`) has joint entropy
`H(X, Y) = ∑ i, ∑ j, η(p i * r j) ≤ q (η(h) + η(ℓ))`, `η = Real.negMulLog`, `h, ℓ = (1 ± √(1 - qε))/q`,
and some pair attains it.
-/

open Real

theorem MO293913Check.theorem2 (q : ℕ) (hq : Even q) (hq0 : 0 < q) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / q) :
    (∀ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 ≤ r i) → ∑ i, r i = 1 →
        ∑ i, p i * r i = ε →
        ∑ i, ∑ j, negMulLog (p i * r j) ≤
          q * (negMulLog ((1 + √(1 - q * ε)) / q) + negMulLog ((1 - √(1 - q * ε)) / q))) ∧
    ∃ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧
        ∑ i, p i * r i = ε ∧
        ∑ i, ∑ j, negMulLog (p i * r j) =
          q * (negMulLog ((1 + √(1 - q * ε)) / q) + negMulLog ((1 - √(1 - q * ε)) / q)) := by
  obtain ⟨⟨p, r, hp, hp1, hr, hr1, he, hH⟩, hub⟩ := OMA.solution q hq hq0 ε hε0 hε1
  exact ⟨fun p r hp hp1 hr hr1 he => hub ⟨p, r, hp, hp1, hr, hr1, he, rfl⟩,
    p, r, hp, hp1, hr, hr1, he, hH.symm⟩

#print axioms OMA.solution
#print axioms MO293913Check.theorem2
