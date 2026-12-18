import MathlibExt.Algebra.Module.CoefficientComparisonShortExact

/-!
# Original projective coefficient classes lift through the quotient sequence

Keep the original readout square and the actual quotient projection \(\pi\).
If its actual target \(A/\ker f_1\) is projective in the native module category, the earned
epimorphism \(\pi\) admits a native projective factor-through of its identity. The down
linear map is an actual section; neither a section nor a splitting is supplied as a premise.

Source: native `Projective.factorThru`, original quotient surjectivity and the module category.
-/

noncomputable section

namespace LinearMap

open CategoryTheory

universe uR uA uB uC

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)
  [Projective (ModuleCat.of R (A ⧸ f₁.ker))]

local notation "π" => (coefficientComparisonProjection f₀ f₁ r h)

/-- The actual projective coefficient-class lift is the native factor-through of the
identity of the original second quotient, viewed as its original linear map. -/
def coefficientComparisonProjectiveSection : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker := by
  letI : Epi (ModuleCat.ofHom π) := (ModuleCat.epi_iff_surjective _).2
    (coefficientComparisonProjection_surjective f₀ f₁ r h)
  exact (Projective.factorThru (𝟙 (ModuleCat.of R (A ⧸ f₁.ker)))
    (ModuleCat.ofHom π)).hom

/-- The original projective coefficient lift is an actual section:
\(\pi\sigma=\mathrm{id}\). -/
theorem coefficientComparisonProjectiveSection_comp :
    π.comp (coefficientComparisonProjectiveSection f₀ f₁ r h) = LinearMap.id := by
  letI : Epi (ModuleCat.ofHom π) := (ModuleCat.epi_iff_surjective _).2
    (coefficientComparisonProjection_surjective f₀ f₁ r h)
  have hs : Projective.factorThru (𝟙 (ModuleCat.of R (A ⧸ f₁.ker)))
      (ModuleCat.ofHom π) ≫ ModuleCat.ofHom π = 𝟙 _ := by simp
  simpa [coefficientComparisonProjectiveSection] using congrArg (fun f => f.hom) hs

/-- Every projective original coefficient class has its specified original lift with
the same quotient value. -/
theorem coefficientComparisonProjectiveSection_apply (a : A ⧸ f₁.ker) :
    π (coefficientComparisonProjectiveSection f₀ f₁ r h a) = a :=
  congrArg (fun f => f a) (coefficientComparisonProjectiveSection_comp f₀ f₁ r h)

end LinearMap
