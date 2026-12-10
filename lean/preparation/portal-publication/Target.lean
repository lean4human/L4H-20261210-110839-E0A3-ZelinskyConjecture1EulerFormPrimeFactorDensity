import Mathlib

open Filter
open scoped Topology

def wishpool_target_prop : Prop :=
  let eulerForm (n : ℕ) : Prop :=
    ∃ p a m : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ 0 < m ∧
      Nat.Coprime p m ∧ n = p ^ a * m ^ 2
  let satisfies (α β : ℝ) (n : ℕ) : Prop :=
    α * (ArithmeticFunction.cardDistinctFactors n : ℝ) + β ≤
      (ArithmeticFunction.cardFactors n : ℝ)
  let count (α β : ℝ) (X : ℕ) : ℕ :=
    let qualifies : ℕ → Prop := fun n => eulerForm n ∧ satisfies α β n
    letI : DecidablePred qualifies := fun n => Classical.propDecidable (qualifies n)
    ((Finset.Icc 1 X).filter qualifies).card
  ∀ α₁ α₂ β₁ β₂ : ℝ, 2 < α₂ → α₂ < α₁ →
    (∀ n, eulerForm n → satisfies α₁ β₁ n → satisfies α₂ β₂ n) ∧
    Tendsto (fun X : ℕ => (count α₁ β₁ X : ℝ) / count α₂ β₂ X) atTop (𝓝 0)
