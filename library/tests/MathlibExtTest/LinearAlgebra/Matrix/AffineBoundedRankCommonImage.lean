/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AffineBoundedRankCommonImage
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Hyperplane directions in rank-one matrix spaces

Over the two-element field the first-row and first-column planes have equal dimension and upper
rank, but only the first-row plane has a positive-dimensional direction space at every line of
the domain. A rational affine line tests a nonempty translated family not containing zero.
-/

open Module LinearMap Submodule Matrix

namespace BinaryMatrixPlanes

private abbrev F := ZMod 2
private abbrev V := Fin 2 → F
private abbrev M := Matrix (Fin 2) (Fin 2) F

/- First standard basis vector. -/
private def e : V := Pi.single 0 1

/- The first coordinate line. -/
private abbrev axis := F ∙ e

private lemma axis_finrank : finrank F axis = 1 := by
  apply finrank_span_singleton
  intro h
  simpa [e] using congrFun h 0

/- The matrix `x ↦ φ(x)e`, supported in its first row. -/
private noncomputable def firstRow : Dual F V →ₗ[F] M :=
  toMatrix'.toLinearMap.comp (smulRightₗ.flip e)

private lemma firstRow_apply (φ : Dual F V) (x : V) :
    (firstRow φ).mulVecLin x = φ x • e :=
  toMatrix'_mulVec (φ.smulRight e) x

private lemma firstRow_injective : Function.Injective firstRow := by
  intro φ ψ h
  apply LinearMap.ext
  intro x
  simpa only [firstRow_apply, Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one] using
    congrArg (fun A : M ↦ A.mulVecLin x 0) h

/- The plane with a fixed output line. -/
private noncomputable abbrev rowPlane := firstRow.range.toAffineSubspace

private lemma rowPlane_nonempty : ∃ A, A ∈ rowPlane := ⟨0, firstRow.range.zero_mem⟩

private lemma rowPlane_dimension : finrank F rowPlane.direction = 2 := by
  rw [Submodule.toAffineSubspace_direction, LinearMap.finrank_range_of_inj firstRow_injective,
    Subspace.dual_finrank_eq, Module.finrank_fin_fun]

private lemma rowPlane_mem_iff (A : M) : A ∈ rowPlane ↔ A.mulVecLin.range ≤ axis := by
  constructor
  · rintro ⟨φ, rfl⟩ y ⟨x, rfl⟩
    exact mem_span_singleton.mpr ⟨φ x, (firstRow_apply φ x).symm⟩
  · intro h
    let φ := (LinearMap.proj 0 : V →ₗ[F] F).comp A.mulVecLin
    refine ⟨φ, Matrix.toLin'.injective ?_⟩
    apply LinearMap.ext
    intro x
    change (firstRow φ).mulVecLin x = A.mulVecLin x
    rw [firstRow_apply]
    obtain ⟨a, ha⟩ := mem_span_singleton.mp (h (A.mulVecLin.mem_range_self x))
    change A.mulVecLin x 0 • e = A.mulVecLin x
    rw [← ha]
    simp [e]

private lemma rowPlane_rank_le (A : M) (hA : A ∈ rowPlane) : A.rank ≤ 1 := by
  rw [← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono ((rowPlane_mem_iff A).mp hA)).trans_eq axis_finrank

/- A matrix in the first-row plane vanishes on `H` exactly when its row form annihilates `H`. -/
private lemma rowPlane_slice (H : Submodule F V) :
    Matrix.directionsVanishingOn rowPlane H = H.dualAnnihilator.map firstRow := by
  ext A
  constructor
  · rintro ⟨hA, hH⟩
    rw [Submodule.toAffineSubspace_direction] at hA
    obtain ⟨φ, rfl⟩ := hA
    refine ⟨φ, (mem_dualAnnihilator φ).mpr ?_, rfl⟩
    intro x hx
    have hz := LinearMap.mem_ker.mp (hH hx)
    rw [firstRow_apply] at hz
    simpa [e] using congrFun hz 0
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Submodule.toAffineSubspace_direction]
      exact firstRow.mem_range_self φ
    · exact LinearMap.mem_ker.mpr (by rw [firstRow_apply, (mem_dualAnnihilator φ).mp hφ x hx,
        zero_smul])

/- Every hyperplane slice has dimension exactly one, not just at least one. -/
private lemma rowPlane_slice_finrank (H : Submodule F V) (hH : finrank F H + 1 = 2) :
    finrank F (Matrix.directionsVanishingOn rowPlane H) = 1 := by
  rw [rowPlane_slice,
    ← (H.dualAnnihilator.equivMapOfInjective firstRow firstRow_injective).finrank_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  rw [Module.finrank_fin_fun] at h
  omega

/- The matrix `x ↦ x₀ v`, supported in its first column. -/
private noncomputable def firstColumn : V →ₗ[F] M :=
  toMatrix'.toLinearMap.comp (smulRightₗ (LinearMap.proj 0 : V →ₗ[F] F))

private lemma firstColumn_apply (v x : V) : (firstColumn v).mulVecLin x = x 0 • v :=
  toMatrix'_mulVec ((LinearMap.proj 0 : V →ₗ[F] F).smulRight v) x

private lemma firstColumn_eval (v : V) : (firstColumn v).mulVecLin e = v := by
  rw [firstColumn_apply]
  simp [e]

/- The plane with a fixed kernel line, rather than a fixed output line. -/
private noncomputable abbrev columnPlane := firstColumn.range.toAffineSubspace

private lemma columnPlane_dimension : finrank F columnPlane.direction = 2 := by
  rw [Submodule.toAffineSubspace_direction, LinearMap.finrank_range_of_inj]
  · exact Module.finrank_fin_fun F
  · intro u v h
    simpa only [firstColumn_eval] using congrArg (fun A : M ↦ A.mulVecLin e) h

private lemma columnPlane_rank_le (A : M) (hA : A ∈ columnPlane) : A.rank ≤ 1 := by
  obtain ⟨v, rfl⟩ := hA
  have hr : (firstColumn v).mulVecLin.range ≤ F ∙ v := by
    rintro y ⟨x, rfl⟩
    exact mem_span_singleton.mpr ⟨x 0, (firstColumn_apply v x).symm⟩
  rw [← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono hr).trans (finrank_span_le_card ({v} : Set V))

private lemma columnPlane_common_kernel (A : M) (hA : A ∈ columnPlane) :
    (LinearMap.proj 0 : V →ₗ[F] F).ker ≤ A.mulVecLin.ker := by
  obtain ⟨v, rfl⟩ := hA
  intro x hx
  exact LinearMap.mem_ker.mpr (by rw [firstColumn_apply, show x 0 = 0 from hx, zero_smul])

/- Projection onto the first axis attains the rank bound in both planes. -/
private lemma common_rank_one : ∃ A ∈ rowPlane, A ∈ columnPlane ∧ A.rank = 1 := by
  let π : Dual F V := LinearMap.proj 0
  refine ⟨firstRow π, firstRow.mem_range_self π, ⟨e, rfl⟩, ?_⟩
  have hr : (firstRow π).mulVecLin.range = axis := by
    refine le_antisymm ((rowPlane_mem_iff _).mp (firstRow.mem_range_self π)) ?_
    apply Submodule.span_le.mpr
    rintro y (rfl : y = e)
    exact ⟨e, firstColumn_eval e⟩
  rw [← Matrix.finrank_range_mulVecLin, hr, axis_finrank]

/- Killing the first input basis vector as well forces the first column to be zero. -/
private lemma columnPlane_slice_eq_bot : Matrix.directionsVanishingOn columnPlane axis = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro A ⟨hA, hH⟩
  rw [Submodule.toAffineSubspace_direction] at hA
  obtain ⟨v, rfl⟩ := hA
  have hv := LinearMap.mem_ker.mp (hH (mem_span_singleton_self e))
  rw [firstColumn_eval] at hv
  simp [hv]

/- Evaluation at `e` realizes every output, so no line contains all the images. -/
private lemma columnPlane_no_common_line : ¬ ∃ W : Submodule F V, finrank F W = 1 ∧
    ∀ A ∈ columnPlane, LinearMap.range A.mulVecLin ≤ W := by
  rintro ⟨W, hdim, hW⟩
  have htop : W = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    exact hW (firstColumn v) (firstColumn.mem_range_self v) ⟨e, firstColumn_eval v⟩
  rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
  omega

-- Apply the classification to the binary common-image plane, using its computed slices.
example : ∃ W : Submodule F V, finrank F W = 1 ∧
    ∀ A : M, A ∈ rowPlane ↔ LinearMap.range A.mulVecLin ≤ W :=
  Matrix.exists_common_image_of_hyperplane_directions (by decide : 0 < 1 ∧ 1 < 2)
    rowPlane rowPlane_nonempty rowPlane_rank_le fun H hH ↦ (rowPlane_slice_finrank H hH).ge

end BinaryMatrixPlanes

namespace TranslatedRow

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
private def first : Mat := single 0 0 1
private def step : Mat := single 0 1 1
private def family : AffineSubspace ℚ Mat := AffineSubspace.mk' first (ℚ ∙ step)
private def plane : Submodule ℚ (Fin 2 → ℚ) := ker (LinearMap.proj 0)

private lemma family_ne : first ∈ family := AffineSubspace.self_mem_mk' _ _

private lemma family_rank (A : Mat) (hA : A ∈ family) : A.rank ≤ 1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show A - first ∈ ℚ ∙ step from hA)
  have he : A = c • step + first := (sub_eq_iff_eq_add.mp hc.symm)
  have houter : A = vecMulVec ![(1 : ℚ), 0] ![1, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he, step, first, Matrix.single, vecMulVec]
  rw [houter]
  exact rank_vecMulVec_le _ _

private lemma zero_not_mem_family : 0 ∉ family := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (0 : Mat) - first ∈ ℚ ∙ step from h)
  have he := congrArg (fun X : Mat ↦ X 0 0) hc
  norm_num [step, first, Matrix.single] at he

private lemma slice_zero : Matrix.directionsVanishingOn family plane = ⊥ := by
  apply le_antisymm _ bot_le
  intro B hB
  have hb := hB.1
  rw [family, AffineSubspace.direction_mk'] at hb
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  let e : Fin 2 → ℚ := Pi.single 1 1
  have hv : e ∈ plane := by
    change e 0 = 0
    simp [e]
  have he := LinearMap.mem_ker.mp (hB.2 hv)
  have ha := congrFun he 0
  have hc : c = 0 := by
    change ((c • step) *ᵥ e) 0 = 0 at ha
    simpa [step, e] using ha
  simp [hc]

private lemma plane_dim : finrank ℚ plane = 1 := by
  let g := (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
  have hsur : range g = ⊤ := range_eq_top.mpr fun a ↦ ⟨fun _ ↦ a, rfl⟩
  have hr := g.finrank_range_add_finrank_ker
  change finrank ℚ (ker g) = 1
  rw [hsur, finrank_top, finrank_self, Module.finrank_fin_fun] at hr
  omega

-- The genuine affine line has the rank bound but fails the direction hypothesis.
example : first ∈ family ∧ (∀ A ∈ family, A.rank ≤ 1) ∧ (0 : Mat) ∉ family ∧
    finrank ℚ plane = 1 ∧ Matrix.directionsVanishingOn family plane = ⊥ :=
  ⟨family_ne, family_rank, zero_not_mem_family, plane_dim, slice_zero⟩

end TranslatedRow
