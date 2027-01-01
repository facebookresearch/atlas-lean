/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
import MathlibExt.LinearAlgebra.Alternating.Wedge

/-!
# Smoothness of the pointwise wedge product

On a smooth manifold modelled on `ℂⁿ`, the constant function `1` is a smooth `0`-form and the
pointwise wedge product of two smooth real forms is a smooth form.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open scoped Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}

private lemma wedgeFin_apply (f : E [⋀^Fin p]→ₗ[ℝ] ℝ) (g : E [⋀^Fin q]→ₗ[ℝ] ℝ)
    (v : Fin (p + q) → E) :
    f.wedgeFin g v = ((p.factorial : ℝ) * q.factorial)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        f (fun i ↦ v (σ (Fin.castAdd q i))) * g (fun i ↦ v (σ (Fin.natAdd p i))) := by
  rw [AlternatingMap.wedgeFin, AlternatingMap.wedge_eq_inv_smul_alternatization,
    AlternatingMap.domDomCongr_smul, ← MultilinearMap.alternatization_domDomCongr, smul_apply,
    MultilinearMap.alternatization_apply]
  simp [Units.smul_def, mul_assoc]

-- The wedge product `AlternatingMap.wedgeFin`, for continuous alternating maps.
private def wedge (f : E [⋀^Fin p]→L[ℝ] ℝ) (g : E [⋀^Fin q]→L[ℝ] ℝ) :
    E [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  { f.toAlternatingMap.wedgeFin g.toAlternatingMap with
    cont := by
      change Continuous fun v ↦ f.toAlternatingMap.wedgeFin g.toAlternatingMap v
      simp only [wedgeFin_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
      fun_prop }

private lemma wedge_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E [⋀^Fin p]→L[ℝ] ℝ) (g : E [⋀^Fin q]→L[ℝ] ℝ) (L : F →L[ℝ] E) :
    (wedge f g).compContinuousLinearMap L =
      wedge (f.compContinuousLinearMap L) (g.compContinuousLinearMap L) := by
  ext v
  exact (wedgeFin_apply f.toAlternatingMap g.toAlternatingMap (L ∘ v)).trans
    (wedgeFin_apply (f.compContinuousLinearMap L).toAlternatingMap
      (g.compContinuousLinearMap L).toAlternatingMap v).symm

variable [FiniteDimensional ℝ E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}

-- A family of alternating forms is smooth if its values on every tuple are.
private lemma contDiffOn_of_apply {f : X → E [⋀^Fin p]→L[ℝ] ℝ}
    (hf : ∀ v, ContDiffOn ℝ ∞ (fun x ↦ f x v) s) : ContDiffOn ℝ ∞ f s := by
  let b := Module.finBasis ℝ E
  let L : (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] (Fin p → Fin (Module.finrank ℝ E)) → ℝ :=
    LinearMap.pi fun i ↦ (ContinuousAlternatingMap.apply ℝ E ℝ (b ∘ i)).toLinearMap
  have hL : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun g h hgh ↦
    ContinuousAlternatingMap.toAlternatingMap_injective
      (b.ext_alternating fun i _ ↦ congrFun hgh i)
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective hL
  exact (R.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ hf (b ∘ i))).congr fun x _ ↦ (LinearMap.congr_fun hR (f x)).symm

private lemma contDiffOn_wedge {f : X → E [⋀^Fin p]→L[ℝ] ℝ} {g : X → E [⋀^Fin q]→L[ℝ] ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ wedge (f x) (g x)) s := by
  refine contDiffOn_of_apply fun v ↦ .congr ?_ fun x _ ↦ wedgeFin_apply _ _ v
  exact contDiffOn_const.mul (.sum fun σ _ ↦ (contDiffOn_const.mul
    ((ContinuousAlternatingMap.apply ℝ E ℝ _).contDiff.comp_contDiffOn hf)).mul
      ((ContinuousAlternatingMap.apply ℝ E ℝ _).contDiff.comp_contDiffOn hg))

end

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

private lemma isSmooth_one : IsSmooth ℝ (Coordinates n) M (U := ⊤) (p := 0)
    fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Coordinates n) (Fin 0) 1 := fun a ↦ by
  refine (contDiffOn_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ (Coordinates n)
    (Fin 0) (1 : ℝ))).congr fun z hz ↦ ?_
  simp only [chartForm, dite_eq_left hz]
  rfl

private lemma isSmooth_wedge {p q : ℕ} (α : Forms n M p) (β : Forms n M q) :
    IsSmooth ℝ (Coordinates n) M fun x ↦ wedge (E := Coordinates n) (α.1 x) (β.1 x) := fun a ↦ by
  refine (contDiffOn_wedge (α.2 a) (β.2 a)).congr fun z hz ↦ ?_
  simp only [chartForm, dite_eq_left hz]
  exact wedge_comp (E := Coordinates n) _ _ _

/-- The pointwise wedge of smooth forms is smooth, and the constant function
`1` is a smooth `0`-form. -/
@[no_expose, nolint unusedArguments] -- The proof does not use `ExteriorTheory`.
public instance wedgeTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [ExteriorTheory ℝ (Coordinates n) M] :
    WedgeTheory n M where
  unit := ⟨_, isSmooth_one⟩
  unit_value _ := rfl
  wedge _ _ α β := ⟨_, isSmooth_wedge α β⟩
  value _ _ α β x v := wedgeFin_apply (E := Coordinates n) (α.1 ⟨x, trivial⟩).toAlternatingMap
    (β.1 ⟨x, trivial⟩).toAlternatingMap v

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
