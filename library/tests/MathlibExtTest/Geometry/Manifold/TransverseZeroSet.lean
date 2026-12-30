/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.TransverseZeroSet

public section

open AlternatingMap TransverseZeroSet
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.TransverseZeroSet

local notation "Coords " n => EuclideanSpace ℂ (Fin n)

/-- The first coordinate on `ℂ^(n + 1)`, as a family of one function. -/
def coord (n : ℕ) : Fin 1 → (Coords (n + 1)) → ℂ := fun _ z ↦ z 0

theorem mvfderiv_coord {n : ℕ} (j : Fin 1) (z : Coords (n + 1)) :
    mvfderiv 𝓘(ℂ, Coords (n + 1)) (coord n j) z =
      (EuclideanSpace.proj 0 : (Coords (n + 1)) →L[ℂ] ℂ) := by
  ext v
  rw [mvfderiv, mfderiv_eq_fderiv]
  exact congr($((EuclideanSpace.proj 0 : (Coords (n + 1)) →L[ℂ] ℂ).fderiv) v)

theorem contMDiff_coord {n : ℕ} (j : Fin 1) :
    ContMDiff 𝓘(ℂ, Coords (n + 1)) 𝓘(ℂ) ∞ (coord n j) :=
  (EuclideanSpace.proj 0 : (Coords (n + 1)) →L[ℂ] ℂ).contDiff.contMDiff

theorem linearIndependent_coord {n : ℕ} (z : Coords (n + 1)) :
    LinearIndependent ℂ fun j ↦ mvfderiv 𝓘(ℂ, Coords (n + 1)) (coord n j) z := by
  refine linearIndependent_unique_iff.mpr fun h ↦ ?_
  rw [mvfderiv_coord] at h
  have h1 : (EuclideanSpace.single 0 1 : Coords (n + 1)) 0 = 0 :=
    congr($h (EuclideanSpace.single 0 1))
  simp at h1

-- `k = d = 1`: a `0`-form is a function, and it pulls back to zero when it vanishes on `S`.
example (η : GlobalForms ℂ (Coords 1) (Coords 1) 0) :
    (∀ z : Coords 1, z 0 = 0 → η.1 ⟨z, trivial⟩ Fin.elim0 = 0) ↔
      ∀ z : Coords 1, z 0 = 0 →
        (wedgeProd fun j ↦ (mvfderiv 𝓘(ℂ, Coords 1) (coord 0 j) z).toLinearMap).wedgeFin
          (η.1 ⟨z, trivial⟩).toAlternatingMap = 0 := by
  have h := restrict_eq_zero_iff_wedge_eq_zero (d := 1) le_rfl le_rfl contMDiff_coord
    linearIndependent_coord η
  simp only [coord, forall_const] at h
  refine Iff.trans (forall₂_congr fun z _ ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩) h
  · ext v
    exact (congrArg (η.1 ⟨z, trivial⟩) (Subsingleton.elim _ _)).trans h0
  · exact (congrArg (η.1 ⟨z, trivial⟩) (Subsingleton.elim _ _)).trans congr($h0 Fin.elim0)

/-- The line `{z₀ = 0}` in `ℂ²` is parametrised by the other coordinate. -/
noncomputable def lineHomeomorph : {z | ∀ j, coord 1 j z = 0} ≃ₜ (Coords 1) where
  toFun z := !₂[z.1 1]
  invFun w := ⟨!₂[0, w 0], fun _ ↦ by simp [coord]⟩
  left_inv z := by
    ext i
    fin_cases i
    · simpa [coord] using (z.2 0).symm
    · simp
  right_inv w := by
    ext i
    fin_cases i
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The one-chart structure on the line `{z₀ = 0}` in `ℂ²`. -/
@[instance_reducible]
noncomputable def lineChartedSpace :
    ChartedSpace (Coords (2 - 1)) {z | ∀ j, coord 1 j z = 0} :=
  lineHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- `ℂ × ℂ ≃ ℂ²`, listing the coordinate along the line first. -/
noncomputable def lineEquiv : ((Coords (2 - 1)) × ℂ) ≃L[ℂ] Coords 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ !₂[p.2, p.1 (0 : Fin 1)]
      invFun := fun z ↦ (!₂[z 1], z 0)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun p ↦ by
        ext i
        · fin_cases i; simp
        · simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp }

theorem isImmersion_line : letI := lineChartedSpace
    Manifold.IsImmersion 𝓘(ℂ, Coords (2 - 1)) 𝓘(ℂ, Coords 2) ∞
      (Subtype.val : {z | ∀ j, coord 1 j z = 0} → Coords 2) := by
  let := lineChartedSpace
  have : IsManifold 𝓘(ℂ, Coords (2 - 1)) ∞ {z | ∀ j, coord 1 j z = 0} :=
    lineHomeomorph.toOpenPartialHomeomorph.isManifold_singleton rfl
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℂ) fun z ↦ ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    continuous_subtype_val.continuousAt lineEquiv fun w _ ↦ ?_
  ext i
  fin_cases i <;> rfl

/-- The constant `1`-form `φ` on `ℂ²`. -/
noncomputable def constForm (φ : (Coords 2) →L[ℂ] ℂ) : GlobalForms ℂ (Coords 2) (Coords 2) (2 - 1) :=
  ⟨fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℂ (Coords 2) ℂ (0 : Fin 1) φ, fun a ↦ by
    refine (contDiffOn_const (c := ContinuousAlternatingMap.ofSubsingleton ℂ (Coords 2) ℂ
      (0 : Fin 1) φ)).congr fun z hz ↦ ?_
    have hid : mfderiv 𝓘(ℂ, Coords 2) 𝓘(ℂ, Coords 2) (extChartAt 𝓘(ℂ, Coords 2) a).symm z =
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Coords 2) z) := by
      rw [extChartAt_model_space_eq_id]
      exact mfderiv_id
    simp only [chartForm, dite_eq_left hz]
    rw [hid]
    rfl⟩

-- Since `dz₀ ∧ dz₀ = 0`, the form `dz₀` pulls back to zero on the line `{z₀ = 0}`.
example : letI := lineChartedSpace
    pullback ℂ (Coords (2 - 1)) {z | ∀ j, coord 1 j z = 0} (Coords 2) (Coords 2) Subtype.val
      (constForm (EuclideanSpace.proj 0)).1 = 0 := by
  let := lineChartedSpace
  refine (pullback_subtypeVal_eq_zero_iff le_rfl one_le_two contMDiff_coord linearIndependent_coord
    isImmersion_line _).mpr fun z _ ↦ ?_
  have h : (wedgeProd fun _ : Fin 2 ↦
      (EuclideanSpace.proj 0 : (Coords 2) →L[ℂ] ℂ).toLinearMap) = 0 := by
    ext v
    rw [wedgeProd_apply]
    exact Matrix.det_zero_of_row_eq zero_ne_one rfl
  have hQ : (fun j ↦ (mvfderiv 𝓘(ℂ, Coords 2) (coord 1 j) z).toLinearMap) =
      fun _ ↦ (EuclideanSpace.proj 0 : (Coords 2) →L[ℂ] ℂ).toLinearMap :=
    funext fun j ↦ by rw [mvfderiv_coord]
  rw [hQ]
  exact h

-- The form `dz₁` does not restrict to zero on the line, so `dz₀ ∧ dz₁ ≠ 0` at some point of it.
example : ¬ ∀ z, (∀ j, coord 1 j z = 0) →
    (wedgeProd fun j ↦ (mvfderiv 𝓘(ℂ, Coords 2) (coord 1 j) z).toLinearMap).wedgeFin
      ((constForm (EuclideanSpace.proj 1)).1 ⟨z, trivial⟩).toAlternatingMap = 0 := by
  rw [← restrict_eq_zero_iff_wedge_eq_zero le_rfl one_le_two contMDiff_coord linearIndependent_coord]
  intro h
  let v : TangentSpace 𝓘(ℂ, Coords 2) (0 : Coords 2) := (EuclideanSpace.single 1 1 : Coords 2)
  have hv : v ∈ ⨅ j, (mvfderiv 𝓘(ℂ, Coords 2) (coord 1 j) 0).ker := by
    refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
    rw [mvfderiv_coord]
    change (EuclideanSpace.single 1 1 : Coords 2) 0 = 0
    simp
  have h1 := DFunLike.congr_fun (h 0 fun _ ↦ rfl) fun _ ↦ ⟨v, hv⟩
  change (EuclideanSpace.single 1 1 : Coords 2) 1 = 0 at h1
  simp at h1

end MathlibExtTest.Geometry.Manifold.TransverseZeroSet
