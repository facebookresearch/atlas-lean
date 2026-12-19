import MathlibExt.Algebra.Module.CommonULiftKernelCokernelCharts

/-!
# Reflection by actual common-ULift map coordinates

The common-carrier native morphism is the original raw linear map conjugated by the
canonical down/up module equivalences. Equality and zero are therefore reflected, and
bijectivity is equivalent to original raw bijectivity. No faithfulness of an additional
reader or comparison-isomorphism premise is required.

Source: native `ULift.moduleEquiv`, concrete module morphism extensionality and the actual
common-carrier raw-map construction.
-/

noncomputable section

namespace LinearMap

open CategoryTheory

universe uR uM uN uH

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]

/-- The actual common-carrier coordinate morphisms reflect equality of the original maps. -/
theorem toCommonULiftHom_eq_iff (f g : M →ₗ[R] N) :
    toCommonULiftHom.{uR, uM, uN, uH} f = toCommonULiftHom.{uR, uM, uN, uH} g ↔ f = g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun k => (k (ULift.up x)).down) h
    exact hx
  · rintro rfl
    rfl

/-- The actual coordinate morphism of the original zero map is the native zero morphism. -/
theorem toCommonULiftHom_zero :
    toCommonULiftHom.{uR, uM, uN, uH} (0 : M →ₗ[R] N) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native zero in common coordinates is equivalent to zero of the original raw map. -/
theorem toCommonULiftHom_eq_zero_iff (f : M →ₗ[R] N) :
    toCommonULiftHom.{uR, uM, uN, uH} f = 0 ↔ f = 0 := by
  rw [← toCommonULiftHom_zero, toCommonULiftHom_eq_iff]

/-- Injectivity of the common-carrier map is exactly injectivity of the original raw map. -/
theorem toCommonULiftHom_injective_iff (f : M →ₗ[R] N) :
    Function.Injective (toCommonULiftHom.{uR, uM, uN, uH} f) ↔ Function.Injective f := by
  constructor
  · intro hi x y hxy
    have hx : toCommonULiftHom.{uR, uM, uN, uH} f (ULift.up x) =
        toCommonULiftHom.{uR, uM, uN, uH} f (ULift.up y) := congrArg ULift.up hxy
    exact congrArg ULift.down (hi hx)
  · intro hi x y hxy
    apply ULift.ext
    exact hi (congrArg ULift.down hxy)

/-- Surjectivity of the common-carrier map is exactly original raw surjectivity. -/
theorem toCommonULiftHom_surjective_iff (f : M →ₗ[R] N) :
    Function.Surjective (toCommonULiftHom.{uR, uM, uN, uH} f) ↔ Function.Surjective f := by
  constructor
  · intro hs y
    rcases hs (ULift.up y) with ⟨x, hx⟩
    exact ⟨x.down, congrArg ULift.down hx⟩
  · intro hs y
    rcases hs y.down with ⟨x, hx⟩
    exact ⟨ULift.up x, ULift.ext hx⟩

/-- Native common-carrier bijectivity is equivalent to original raw bijectivity. -/
theorem toCommonULiftHom_bijective_iff (f : M →ₗ[R] N) :
    Function.Bijective (toCommonULiftHom.{uR, uM, uN, uH} f) ↔ Function.Bijective f := by
  exact and_congr (toCommonULiftHom_injective_iff f) (toCommonULiftHom_surjective_iff f)

end LinearMap
