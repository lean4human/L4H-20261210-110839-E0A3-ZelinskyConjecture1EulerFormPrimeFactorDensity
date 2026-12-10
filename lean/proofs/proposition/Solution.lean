-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.Abundancy.ZelinskyOmegaRatioDensity

open D5.S3.Arith.Abundancy

private theorem filter_eq_classical (p : ℕ → Prop) (decideP : DecidablePred p)
    (s : Finset ℕ) :
    @Finset.filter ℕ p decideP s =
      @Finset.filter ℕ p (fun n => Classical.propDecidable (p n)) s := by
  have deciders_eq : decideP = fun n => Classical.propDecidable (p n) :=
    funext fun n => Subsingleton.elim _ _
  exact congrArg (fun d => @Finset.filter ℕ p d s) deciders_eq

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, ZelinskyOmegaRatioDensity.claim,
    ZelinskyOmegaRatioDensity.orCount, ZelinskyOmegaRatioDensity.OR,
    StrongPseudoperfectEulerDensity.EulerForm, filter_eq_classical] using
    ZelinskyOmegaRatioDensity.result
