-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.Abundancy.ZelinskyOmegaRatioDensity

open D5.S3.Arith.Abundancy
open Filter
open scoped Topology

private def targetEulerForm (n : ℕ) : Prop :=
  ∃ p a m : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ 0 < m ∧
    Nat.Coprime p m ∧ n = p ^ a * m ^ 2

private noncomputable def targetCount (α β : ℝ) (X : ℕ) : ℕ :=
  let qualifies : ℕ → Prop := fun n => targetEulerForm n ∧ ZelinskyOmegaRatioDensity.OR α β n
  letI : DecidablePred qualifies := fun n => Classical.propDecidable (qualifies n)
  ((Finset.Icc 1 X).filter qualifies).card

private theorem eulerForm_iff (n : ℕ) :
    StrongPseudoperfectEulerDensity.EulerForm n ↔ targetEulerForm n := by
  constructor
  · rintro ⟨p, a, m, hp, hp4, ha4, hm, hcop, hn⟩
    exact ⟨p, a, m, hp, hp4, ha4, hm, hcop, hn⟩
  · rintro ⟨p, a, m, hp, hp4, ha4, hm, hcop, hn⟩
    exact ⟨p, a, m, hp, hp4, ha4, hm, hcop, hn⟩

private theorem orCount_eq_targetCount (α β : ℝ) (X : ℕ) :
    ZelinskyOmegaRatioDensity.orCount α β X = targetCount α β X := by
  unfold ZelinskyOmegaRatioDensity.orCount targetCount
  apply congrArg Finset.card
  apply Finset.ext
  intro n
  simp only [Finset.mem_filter, eulerForm_iff]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change
    (∀ α₁ α₂ β₁ β₂ : ℝ, 2 < α₂ → α₂ < α₁ →
      (∀ n, targetEulerForm n → ZelinskyOmegaRatioDensity.OR α₁ β₁ n →
        ZelinskyOmegaRatioDensity.OR α₂ β₂ n) ∧
      Tendsto (fun X : ℕ => (targetCount α₁ β₁ X : ℝ) / targetCount α₂ β₂ X)
        atTop (𝓝 0)) at h
  apply ZelinskyOmegaRatioDensity.result
  intro α₁ α₂ β₁ β₂ h₂ h₁₂
  obtain ⟨inclusion, density⟩ := h α₁ α₂ β₁ β₂ h₂ h₁₂
  constructor
  · intro n hn hOR
    exact inclusion n ((eulerForm_iff n).mp hn) hOR
  · simpa only [orCount_eq_targetCount] using density
