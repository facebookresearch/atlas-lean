/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilDegeneration
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

/-!
# The quadratic error of the cyclic matrix pencil
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {n : ℕ}

-- The commutator `S * D - D * S` acting on the multiplicity space.
def bracket (S D : Matrix (Fin n) (Fin n) k) : (Fin n → k) →ₗ[k] (Fin n → k) :=
  Matrix.mulVecLin (S * D - D * S)

private theorem surj_on_of_inj {A : (Fin n → k) →ₗ[k] (Fin n → k)}
    (W : Submodule k (Fin n → k)) (hi : Function.Injective A) (ha : ∀ v ∈ W, A v ∈ W) :
    ∀ v ∈ W, ∃ w ∈ W, A w = v := by
  let f := A.restrict (p := W) (fun {x} hx ↦ ha x hx)
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))
  intro v hv
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨v, hv⟩
  exact ⟨w.val, w.property, congrArg Subtype.val hw⟩

-- For `n > 1` and `ζ` a primitive `n`-th root of unity, the two brackets at the special point have
-- no common proper nonzero invariant subspace.
theorem bracket_irreducible {ζ : k} (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n)
    (W : Submodule k (Fin n → k))
    (hw : ∀ w ∈ W, bracket (shift 1) (twistDiag ζ 1) w ∈ W ∧
      bracket (shift 1) (shift 1 * twistDiag ζ 1) w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have : NeZero n := ⟨by omega⟩
  let S : Matrix (Fin n) (Fin n) k := shift 1
  let D : Matrix (Fin n) (Fin n) k := twistDiag ζ 1
  have hs : D * S = ζ • (S * D) := by
    have he : (twistDiag ζ (ζ * 1) : Matrix (Fin n) (Fin n) k) = ζ • D := by
      ext i j
      by_cases h : i = j <;> simp [D, twistDiag, h, mul_comm]
    rw [show D * S = S * twistDiag ζ (ζ * 1) from twistDiag_mul_shift hζ.pow_eq_one 1 1, he,
      Matrix.mul_smul]
  have hbr : S * D - D * S = (1 - ζ) • (S * D) := by rw [hs, sub_smul, one_smul]
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hz1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hζ.ne_one hn))
  have hiS : Function.Injective S.mulVec := by
    intro x y he
    have h := congrArg (shiftInv (n := n) (1 : k) 1).mulVec he
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show shiftInv 1 1 * S = 1 from shiftInv_mul_shift (one_mul _), Matrix.one_mulVec,
      Matrix.one_mulVec] at h
  have hiD : Function.Injective D.mulVec := by
    intro x y he
    funext i
    change (Matrix.diagonal (fun j : Fin n ↦ ζ ^ (j : ℕ) * 1)).mulVec x = _ at he
    have h : D.mulVec x i = D.mulVec y i := congrFun he i
    simpa [D, twistDiag, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, hz] using h
  have hi : Function.Injective (bracket S D) := by
    intro x y he
    change (S * D - D * S).mulVec x = (S * D - D * S).mulVec y at he
    rw [hbr, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at he
    exact hiD (hiS (smul_right_injective _ hz1 he))
  have hS (v) (hv : v ∈ W) : S.mulVec v ∈ W := by
    obtain ⟨w, hw', rfl⟩ := surj_on_of_inj W hi (fun w hw' ↦ (hw w hw').1) v hv
    have he : S * (S * D - D * S) = S * (S * D) - S * D * S := by
      rw [Matrix.mul_sub, Matrix.mul_assoc S D S]
    change S.mulVec ((S * D - D * S).mulVec w) ∈ W
    rw [Matrix.mulVec_mulVec, he]
    exact (hw w hw').2
  have hD (v) (hv : v ∈ W) : D.mulVec v ∈ W := by
    have hv' : (S * D - D * S).mulVec v ∈ W := (hw v hv).1
    rw [hbr, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hv'
    have hv'' := W.smul_mem (1 - ζ)⁻¹ hv'
    rw [inv_smul_smul₀ hz1] at hv''
    obtain ⟨w, hw', he⟩ := surj_on_of_inj (A := S.mulVecLin) W hiS hS _ hv''
    exact hiS he ▸ hw'
  apply eq_bot_or_eq_top_of_invariant (one_ne_zero (α := k)) (fun i : Fin n ↦ ζ ^ (i : ℕ) * 1)
    _ W hS hD
  intro i j he
  exact Fin.ext (hζ.pow_inj i.2 j.2 (by simpa using he))

end MathlibExt.LinearAlgebra.SectionPencil.Internal
