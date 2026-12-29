/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

namespace MathlibExt.GroupTheory.JordanLinearGroupsWanted

open scoped commutatorElement

/-- Averaging lemma: a finite-order element of a Banach algebra, all of whose
powers stay within distance 1 of the identity, is the identity. -/
private theorem jl_eq_one_of_pow {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [HasSummableGeomSeries E] (c : E) (m : ℕ) (hm : 0 < m)
    (hpow : c ^ m = 1) (hclose : ∀ k < m, ‖c ^ k - 1‖ < 1) : c = 1 := by
  have hmC : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hmR : ((m : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hcast : ((m : ℕ) • (1 : E)) = algebraMap ℂ E (m : ℂ) := by
    rw [← map_one (algebraMap ℂ E), ← map_nsmul, nsmul_eq_mul, mul_one]
  have hms : ((m : ℂ))⁻¹ • ((m : ℕ) • (1 : E)) = 1 := by
    rw [hcast, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hmC, map_one]
  have hdecomp : 1 - (m : ℂ)⁻¹ • (∑ k ∈ Finset.range m, c ^ k)
      = (m : ℂ)⁻¹ • (∑ k ∈ Finset.range m, (1 - c ^ k)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range]
    rw [smul_sub, hms]
  have hSnorm : ‖∑ k ∈ Finset.range m, (1 - c ^ k)‖ < (m : ℝ) := by
    calc ‖∑ k ∈ Finset.range m, (1 - c ^ k)‖
        ≤ ∑ k ∈ Finset.range m, ‖1 - c ^ k‖ := norm_sum_le _ _
      _ < ∑ k ∈ Finset.range m, (1 : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm⟩
          intro k hk
          rw [Finset.mem_range] at hk
          rw [norm_sub_rev]
          exact hclose k hk
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hnorm : ‖1 - (m : ℂ)⁻¹ • (∑ k ∈ Finset.range m, c ^ k)‖ < 1 := by
    rw [hdecomp, norm_smul]
    have h1 : ‖((m : ℂ))⁻¹‖ = ((m : ℝ))⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [h1]
    calc ((m : ℝ))⁻¹ * ‖∑ k ∈ Finset.range m, (1 - c ^ k)‖
        < ((m : ℝ))⁻¹ * (m : ℝ) :=
          mul_lt_mul_of_pos_left hSnorm (inv_pos.mpr (Nat.cast_pos.mpr hm))
      _ = 1 := inv_mul_cancel₀ hmR
  set P : E := (m : ℂ)⁻¹ • (∑ k ∈ Finset.range m, c ^ k) with hP
  have hU : ((Units.oneSub (1 - P) hnorm : E)) = P := by
    rw [Units.val_oneSub, sub_sub_cancel]
  have hPmul : P * (c - 1) = 0 := by
    rw [hP, smul_mul_assoc, geom_sum_mul, hpow, sub_self, smul_zero]
  have hzero : (Units.oneSub (1 - P) hnorm : E) * (c - 1) = 0 := by
    rw [hU]
    exact hPmul
  have hc : c - 1 = 0 :=
    (IsUnit.mul_right_eq_zero (Units.oneSub (1 - P) hnorm).isUnit).mp hzero
  exact sub_eq_zero.mp hc

/-- Commutator estimate: for unitaries, `‖⁅U,V⁆ - 1‖ ≤ 2 ‖U - 1‖ ‖V - 1‖`. -/
private theorem jl_norm_commutator_sub_one_le {E : Type*} [NormedRing E] [StarRing E]
    [CStarRing E] (u v : E) (hu : u ∈ unitary E) (hv : v ∈ unitary E) :
    ‖u * v * star u * star v - 1‖ ≤ 2 * ‖u - 1‖ * ‖v - 1‖ := by
  have hU : u * star u = 1 := Unitary.mul_star_self_of_mem hu
  have hV : v * star v = 1 := Unitary.mul_star_self_of_mem hv
  have hmem : star u * star v ∈ unitary E :=
    mul_mem (Unitary.star_mem hu) (Unitary.star_mem hv)
  have hid : (u * v - v * u) * (star u * star v) = u * v * star u * star v - 1 := by
    have e : (u * v - v * u) * (star u * star v)
        = (u * v * star u * star v) - (v * (u * star u) * star v) := by
      noncomm_ring
    rw [e, hU, mul_one, hV]
  calc ‖u * v * star u * star v - 1‖
      = ‖(u * v - v * u) * (star u * star v)‖ := by rw [← hid]
    _ = ‖u * v - v * u‖ :=
        CStarRing.norm_mul_coe_unitary _ ⟨star u * star v, hmem⟩
    _ ≤ 2 * ‖u - 1‖ * ‖v - 1‖ := by
        have e2 : u * v - v * u = (u - 1) * (v - 1) - (v - 1) * (u - 1) := by
          noncomm_ring
        rw [e2]
        calc ‖(u - 1) * (v - 1) - (v - 1) * (u - 1)‖
            ≤ ‖(u - 1) * (v - 1)‖ + ‖(v - 1) * (u - 1)‖ := norm_sub_le _ _
          _ ≤ ‖u - 1‖ * ‖v - 1‖ + (‖v - 1‖ * ‖u - 1‖) := by
              apply add_le_add <;> exact norm_mul_le _ _
          _ = 2 * ‖u - 1‖ * ‖v - 1‖ := by ring

section jlBridge
open scoped Matrix.Norms.L2Operator

/-- Bridge: for `g` with unitary coercion, `↑g⁻¹ = star ↑g`. -/
private theorem jl_coe_inv_eq_star (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)
      = star (((g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) := by
  have h : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      * star ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem hg
  have hinv : ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ))⁻¹
        * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ)
      = ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ))⁻¹ :=
        Matrix.coe_units_inv g
    _ = ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ))⁻¹
            * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
            * star ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ) := by
        rw [mul_assoc, h, mul_one]
    _ = star _ := by
        rw [hinv, one_mul]

/-- Bridge: the inverse also has unitary coercion. -/
private theorem jl_inv_unitary (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  rw [jl_coe_inv_eq_star n g hg]
  exact Unitary.star_mem hg

/-- Bridge (left): left multiplication by a unitary coercion is isometric. -/
private theorem jl_norm_unitary_mul_left (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (x : Matrix (Fin n) (Fin n) ℂ) :
    ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      * x‖ = ‖x‖ :=
  CStarRing.norm_coe_unitary_mul
    ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), hg⟩ x

/-- Bridge (right): right multiplication by a unitary coercion is isometric. -/
private theorem jl_norm_unitary_mul_right (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (x : Matrix (Fin n) (Fin n) ℂ) :
    ‖x * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)‖ = ‖x‖ :=
  CStarRing.norm_mul_coe_unitary x
    ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), hg⟩

/-- Bridge: conjugation by a unitary coercion is isometric. -/
private theorem jl_norm_conj (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (x : Matrix (Fin n) (Fin n) ℂ) :
    ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      * x * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ)‖ = ‖x‖ := by
  have hginv : ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)
      = ((star ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ), hg⟩ :
        unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Unitary.coe_star]
    exact jl_coe_inv_eq_star n g hg
  have e1 : ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) * x
        * ((star ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ), hg⟩ :
          unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)‖
      = ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) * x‖ :=
    CStarRing.norm_mul_coe_unitary _
      (star ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ), hg⟩)
  rw [hginv, e1]
  exact jl_norm_unitary_mul_left n g hg x

/-- Bridge: distance of unitary coercions equals distance of `g⁻¹ * h` to 1. -/
private theorem jl_dist_unitary (n : ℕ)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      - ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖
      = ‖((((g⁻¹ * h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
  have hginv : ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)
      ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    jl_inv_unitary n g hg
  have hgg : ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)
        * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : ((((g⁻¹ * h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) - 1
      = ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ)
        * (((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
          - ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)) := by
    have e2 : ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
            * (((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
              - ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ))
        = ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
            * ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
          - (((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)) := by
      noncomm_ring
    simp only [Units.val_mul]
    rw [e2, hgg]
  have enorm : ‖((((g⁻¹ * h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖
      = ‖(((h : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ)
        - (((g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)‖ := by
    rw [e]
    exact jl_norm_unitary_mul_left n g⁻¹ hginv _
  calc ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        - ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖
      = ‖((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        - ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ)‖ := norm_sub_rev _ _
    _ = ‖((((g⁻¹ * h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ := enorm.symm

end jlBridge

section jlTrick
open scoped MatrixOrder ComplexOrder

/-- Unitary trick: the averaged form `Q = ∑ ⋆g * g` is positive definite
and `G`-invariant. -/
private theorem jl_avg_form_posDef_invariant (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite ↥G] :
    ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.PosDef ∧
      ∀ h : ↥G, star ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) * Q
        * ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) = Q := by
  have := Fintype.ofFinite ↥G
  refine ⟨∑ g : ↥G, Matrix.conjTranspose ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
    Matrix (Fin n) (Fin n) ℂ)
      * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ), ?_, ?_⟩
  · have h1 : (1 : ↥G) ∈ (Finset.univ : Finset ↥G) := Finset.mem_univ 1
    rw [← Finset.add_sum_erase _ _ h1]
    have e1 : Matrix.conjTranspose (((((1 : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ)
          * (((((1 : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ) = 1 := by
      have h1c : (((((1 : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      rw [h1c]
      simp
    rw [e1]
    exact Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_sum _
        (fun i _ => Matrix.posSemidef_conjTranspose_mul_self _))
  · intro h
    have hgh : ∀ a b : ↥G, (((((a * b : ↥G) :
        Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
        = ((((a : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
          * ((((b : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ) := by
      intro a b
      rw [Subgroup.coe_mul G a b, Units.val_mul]
    have eterm : ∀ g : ↥G, star ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
            * ((Matrix.conjTranspose ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
              * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ)))
            * ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
          = star (((((g * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * (((((g * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ) := by
      intro g
      rw [hgh g h, star_mul, ← Matrix.star_eq_conjTranspose]
      simp only [mul_assoc]
    calc star ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
              * (∑ g : ↥G, Matrix.conjTranspose ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ)
                * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                  Matrix (Fin n) (Fin n) ℂ))
              * ((((h : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ)
          = ∑ g : ↥G, star (((((g * h : ↥G) :
              Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
              * (((((g * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun g _ => eterm g)
        _ = ∑ g : ↥G, Matrix.conjTranspose ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
              * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                Matrix (Fin n) (Fin n) ℂ) := by
            have hre : (∑ x : ↥G, star (((((x * h : ↥G) :
                Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                  Matrix (Fin n) (Fin n) ℂ)
                * (((((x * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                  Matrix (Fin n) (Fin n) ℂ))
                = ∑ x : ↥G, Matrix.conjTranspose ((((x : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                  Matrix (Fin n) (Fin n) ℂ)
                  * ((((x : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                    Matrix (Fin n) (Fin n) ℂ) :=
              Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => by
                change star (((((x * h : ↥G) :
                    Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                    Matrix (Fin n) (Fin n) ℂ)
                  * (((((x * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                    Matrix (Fin n) (Fin n) ℂ)
                  = Matrix.conjTranspose (((((x * h : ↥G) : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                    Matrix (Fin n) (Fin n) ℂ)
                    * (((((x * h : ↥G) :
                      Matrix.GeneralLinearGroup (Fin n) ℂ))) :
                      Matrix (Fin n) (Fin n) ℂ)
                rw [← Matrix.star_eq_conjTranspose])
            exact hre

/-- Conjugation into the unitary group: a finite `G` is conjugate into `U(n)`. -/
private theorem jl_exists_conj_unitary (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite ↥G] :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ,
      ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ, g ∈ G →
        ((((P * g * P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
          ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨Q, hQpos, hQinv⟩ := jl_avg_form_posDef_invariant n G
  have hQnn : 0 ≤ Q := hQpos.posSemidef.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQnn
  have hQunit : IsUnit Q := hQpos.isUnit
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
  have hdet : Q.det = star B.det * B.det := by
    rw [hB, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  rw [hdet] at hdetQ
  have hdetB : IsUnit B.det := isUnit_of_mul_isUnit_right hdetQ
  obtain ⟨P, hP⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr hdetB
  subst hP
  refine ⟨P, fun g hg => ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  have hginv := hQinv ⟨g, hg⟩
  have eU : ((((P * g * P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)
      = ((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ)
        * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
        * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) := by
    simp only [Units.val_mul]
  have hPBi : ((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)
        * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Units.mul_inv P
  rw [eU, star_mul, star_mul]
  have step1 : star ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ)
          * (star ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * star ((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ))
          * (((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)
            * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ))
        = star ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
          * (star ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ) * Q
            * ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ))
          * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ) := by
    rw [hB]
    simp only [mul_assoc]
  rw [step1, hginv]
  have step2 : star ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) * Q
          * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
        = star (((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ))
          * (((((P : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            * ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hB, star_mul]
    simp only [mul_assoc]
  rw [step2, hPBi, star_one, one_mul]

end jlTrick

/-- Transfer: the conclusion is invariant under conjugation in GL. -/
private theorem jl_of_map_conj (n J : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (φ : Matrix.GeneralLinearGroup (Fin n) ℂ →*
      Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hinj : Function.Injective φ)
    (A' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hle : A' ≤ G.map φ)
    (hnorm : ∀ g ∈ G.map φ, ∀ a ∈ A', g * a * g⁻¹ ∈ A')
    (hcomm : ∀ x ∈ A', ∀ y ∈ A', x * y = y * x)
    (hJ : A'.relIndex (G.map φ) ≤ J) :
    ∃ A : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ), A ≤ G ∧
      (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      A.relIndex G ≤ J := by
  refine ⟨A'.comap φ, ?_, ?_, ?_, ?_⟩
  · have h : A'.comap φ ≤ (G.map φ).comap φ := Subgroup.comap_mono hle
    rw [Subgroup.comap_map_eq_self_of_injective hinj] at h
    exact h
  · intro g hg a ha
    change φ (g * a * g⁻¹) ∈ A'
    have hga : φ g ∈ G.map φ := Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
    have haa : φ a ∈ A' := ha
    have hmem := hnorm (φ g) hga (φ a) haa
    have e : φ (g * a * g⁻¹) = φ g * φ a * (φ g)⁻¹ := by
      simp only [map_mul, map_inv]
    rw [e]
    exact hmem
  · intro x hx y hy
    have hmem := hcomm (φ x) hx (φ y) hy
    have e : φ (x * y) = φ (y * x) := by
      simp only [map_mul]
      exact hmem
    exact hinj e
  · rw [Subgroup.relIndex_comap]
    exact hJ

/-- Frobenius lemma: a finite-order unitary commuting with its commutator
with a near-identity unitary commutes with it. -/
private theorem jl_commute_of_commute_commutator {E : Type*} [NormedRing E]
    [StarRing E] [CStarRing E] [NormedAlgebra ℂ E] [HasSummableGeomSeries E]
    (U V : unitary E) (m : ℕ) (hm : 0 < m) (hUm : U ^ m = 1)
    (hcomm : U * ⁅U, V⁆ = ⁅U, V⁆ * U)
    (hV : ‖((V : unitary E) : E) - 1‖ < 1 / 2) : U * V = V * U := by
  have hUC : Commute U ⁅U, V⁆ := hcomm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply Subtype.ext
  refine jl_eq_one_of_pow _ m hm ?_ ?_
  · rw [← SubmonoidClass.coe_pow, hUC.commutatorElement_pow_left, hUm,
      commutatorElement_one_left, OneMemClass.coe_one]
  intro k _
  rw [← SubmonoidClass.coe_pow, hUC.commutatorElement_pow_left]
  -- Multiplying on the right by V * W preserves the norm and leaves W * V - V * W.
  let W := U ^ k
  have hmul : ⁅W, V⁆ * (V * W) = W * V := by rw [commutatorElement_def]; group
  rw [← CStarRing.norm_mul_coe_unitary _ (V * W), sub_mul, one_mul, ← Submonoid.coe_mul, hmul]
  have hsub : (W : E) * (V : E) - (V : E) * (W : E) =
      (W : E) * ((V : E) - 1) - ((V : E) - 1) * (W : E) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hsub]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
  linarith

section jlDescent
open scoped Matrix.Norms.L2Operator

/-- Frobenius step: if `x` commutes with `⁅x, s⁆` and `s` is within
`1 / 2` of `1`, then `x` commutes with `s`. -/
private theorem jl_frobenius_step (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite ↥G]
    (x s : Matrix.GeneralLinearGroup (Fin n) ℂ) (hxG : x ∈ G)
    (hxU : ((x : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (hsU : ((s : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (hsnorm : ‖(((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2)
    (hcomm : x * ⁅x, s⁆ = ⁅x, s⁆ * x) :
    x * s = s * x := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) :=
    FiniteDimensional.completeSpace ℂ (Matrix (Fin n) (Fin n) ℂ)
  let U : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨x, hxU⟩
  let V : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨s, hsU⟩
  have hU : Unitary.toUnits U = x := Units.ext rfl
  have hV : Unitary.toUnits V = s := Units.ext rfl
  have hpow : U ^ Nat.card G = 1 := by
    apply Unitary.toUnits_injective
    rw [map_pow, hU, map_one]
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hxG⟩ : G)))
  have hcommU : U * ⁅U, V⁆ = ⁅U, V⁆ * U := by
    apply Unitary.toUnits_injective
    rwa [map_mul, map_mul, map_commutatorElement, hU, hV]
  have h := jl_commute_of_commute_commutator U V (Nat.card G) Nat.card_pos hpow hcommU hsnorm
  simpa only [map_mul, hU, hV] using congrArg Unitary.toUnits h

/-- Near-identity elements commute: `x * y = y * x`. -/
private theorem jl_commute_of_near_one (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite ↥G]
    (hall : ∀ g : ↥G, ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (x y : Matrix.GeneralLinearGroup (Fin n) ℂ) (hxG : x ∈ G) (hyG : y ∈ G)
    (hx : ‖((((x : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4)
    (hy : ‖((((y : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4) :
    x * y = y * x := by
  by_contra hxy
  -- Minimize the distance to 1 among elements of G that do not commute with x.
  let S := {s ∈ G | x * s ≠ s * x}
  have hfin : S.Finite := (Set.toFinite (G : Set _)).subset fun _ hs => hs.1
  obtain ⟨s, ⟨hsG, hxs⟩, hmin⟩ := Set.exists_min_image S
    (fun g => ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖) hfin ⟨y, hyG, hxy⟩
  have hs : ‖(s : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 :=
    (hmin y ⟨hyG, hxy⟩).trans_lt (hy.trans (by norm_num))
  have hspos : 0 < ‖(s : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have he : s = 1 := Units.ext h
    simp [he] at hxs
  have hxU : (x : Matrix (Fin n) (Fin n) ℂ) ∈ unitary _ := hall ⟨x, hxG⟩
  have hsU : (s : Matrix (Fin n) (Fin n) ℂ) ∈ unitary _ := hall ⟨s, hsG⟩
  -- The commutator is closer still, so it commutes with x. Apply Frobenius once.
  apply hxs
  apply jl_frobenius_step n G x s hxG hxU hsU hs
  by_contra hc
  have hcG : ⁅x, s⁆ ∈ G := G.commutator_le_self (Subgroup.commutator_mem_commutator hxG hsG)
  apply not_lt_of_ge (hmin ⁅x, s⁆ ⟨hcG, hc⟩)
  simp only [commutatorElement_def, Units.val_mul, jl_coe_inv_eq_star n x hxU,
    jl_coe_inv_eq_star n s hsU]
  exact (jl_norm_commutator_sub_one_le _ _ hxU hsU).trans_lt
    (mul_lt_of_lt_one_left hspos (by linarith))

end jlDescent

section jlCore
open scoped Matrix.Norms.L2Operator

/-- The near-identity set: elements of `G` within `1 / 4` of `1`. -/
private def jlNearOneSet (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {g | g ∈ G ∧ ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4}

/-- The near-identity closure is contained in `G` and commutative. -/
private theorem jl_near_one_closure_comm (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite ↥G]
    (hall : ∀ g : ↥G, ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    Subgroup.closure (jlNearOneSet n G) ≤ G ∧
    ∀ a ∈ Subgroup.closure (jlNearOneSet n G),
    ∀ b ∈ Subgroup.closure (jlNearOneSet n G), a * b = b * a := by
  have hmem : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ, g ∈ jlNearOneSet n G →
      g ∈ G ∧ ‖((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4 :=
    fun g hg => hg
  refine ⟨?_, ?_⟩
  · rw [Subgroup.closure_le]
    intro g hg
    exact (hmem g hg).1
  · have hpair : (jlNearOneSet n G).Pairwise Commute := by
      intro a ha b hb _
      change a * b = b * a
      obtain ⟨haG, han⟩ := hmem a ha
      obtain ⟨hbG, hbn⟩ := hmem b hb
      exact jl_commute_of_near_one n G hall a b haG hbG han hbn
    have : IsMulCommutative ↥(Subgroup.closure (jlNearOneSet n G)) :=
      Subgroup.isMulCommutative_closure hpair
    intro a ha b hb
    have h := mul_comm' (⟨a, ha⟩ : ↥(Subgroup.closure (jlNearOneSet n G)))
      (⟨b, hb⟩ : ↥(Subgroup.closure (jlNearOneSet n G)))
    have h2 := congrArg Subtype.val h
    simpa using h2

/-- The near-identity closure is normalized by `G`. -/
private theorem jl_near_one_closure_normal (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hall : ∀ g : ↥G, ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (hg : g ∈ G)
    (a : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (ha : a ∈ Subgroup.closure (jlNearOneSet n G)) :
    g * a * g⁻¹ ∈ Subgroup.closure (jlNearOneSet n G) := by
  have hgU : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    hall ⟨g, hg⟩
  have hcg : ∀ s : Matrix.GeneralLinearGroup (Fin n) ℂ,
      (MulAut.conj g).toMonoidHom s = g * s * g⁻¹ :=
    fun s => MulAut.conj_apply g s
  have hmaps : ∀ s ∈ jlNearOneSet n G,
      (MulAut.conj g).toMonoidHom s ∈ jlNearOneSet n G := by
    intro s hs
    have hs' : s ∈ G ∧ ‖((s : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4 := hs
    have hgg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ)
            * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ) = 1 := Units.mul_inv g
    have e : (((((MulAut.conj g).toMonoidHom s :
        Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ) - 1
        = ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ)
          * ((((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) - 1)
          * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) := by
      rw [hcg]
      simp only [Units.val_mul]
      have e4 : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ)
              * ((((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ) - 1)
              * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ)
          = ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ)
            * (((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ)
            * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ) - 1 := by
        have e5 : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
              Matrix (Fin n) (Fin n) ℂ)
                * ((((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                  Matrix (Fin n) (Fin n) ℂ) - 1)
                * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                  Matrix (Fin n) (Fin n) ℂ)
            = ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
              Matrix (Fin n) (Fin n) ℂ)
              * (((s : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ)
              * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ)
              - ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
                Matrix (Fin n) (Fin n) ℂ)
              * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ) := by
          noncomm_ring
        rw [e5, hgg]
      rw [e4]
    refine ⟨?_, ?_⟩
    · rw [hcg]
      exact mul_mem (mul_mem hg hs'.1) (inv_mem hg)
    · rw [e, jl_norm_conj n g hgU]
      exact hs'.2
  have hsub : (Subgroup.closure (jlNearOneSet n G)).map (MulAut.conj g).toMonoidHom
      ≤ Subgroup.closure (jlNearOneSet n G) := by
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro y ⟨s, hs, rfl⟩
    exact hmaps s hs
  have hmem : (MulAut.conj g).toMonoidHom a
      ∈ (Subgroup.closure (jlNearOneSet n G)).map (MulAut.conj g).toMonoidHom :=
    Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
  have hfin := hsub hmem
  rwa [hcg] at hfin

/-- Finite cover of the unitary group by `1 / 8`-balls. -/
private theorem jl_cover_unitary (n : ℕ) :
    ∃ N : Finset (Matrix (Fin n) (Fin n) ℂ),
    ∀ M : Matrix (Fin n) (Fin n) ℂ, M ∈ unitary (Matrix (Fin n) (Fin n) ℂ) →
      ∃ y ∈ N, ‖M - y‖ < 1 / 8 := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) :=
    FiniteDimensional.proper ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨t, _, hfin, hcover⟩ :=
    hcomp.finite_cover_balls (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨hfin.toFinset, fun M hM => ?_⟩
  have hM1 : ‖M‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Matrix (Fin n) (Fin n) ℂ) with hsub | hnt
    · have hM0 : M = 0 := Subsingleton.elim M 0
      rw [hM0, norm_zero]
      exact zero_le_one
    · have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := hnt
      have h1 : ‖M‖ = 1 := CStarRing.norm_coe_unitary ⟨M, hM⟩
      exact h1.le
  have hMball : M ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM1
  obtain ⟨y, hyt, hMemy⟩ := Set.mem_iUnion₂.mp (hcover hMball)
  refine ⟨y, hfin.mem_toFinset.mpr hyt, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hMemy
  exact hMemy

/-- Index bound by the cover cardinality. -/
private theorem jl_relIndex_le (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hall : ∀ g : ↥G, ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
      Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (N : Finset (Matrix (Fin n) (Fin n) ℂ))
    (hN : ∀ M : Matrix (Fin n) (Fin n) ℂ, M ∈ unitary (Matrix (Fin n) (Fin n) ℂ) →
      ∃ y ∈ N, ‖M - y‖ < 1 / 8) :
    (Subgroup.closure (jlNearOneSet n G)).relIndex G ≤ N.card := by
  have hchoice : ∀ q : (↥G ⧸ (Subgroup.closure (jlNearOneSet n G)).subgroupOf G),
      ∃ y ∈ N, ‖(((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) - y‖ < 1 / 8 := by
    intro q
    exact hN _ (hall q.out)
  choose y hyN hyclose using hchoice
  have hinj : Function.Injective
      (fun q : (↥G ⧸ (Subgroup.closure (jlNearOneSet n G)).subgroupOf G) =>
        (⟨y q, hyN q⟩ : ↥N)) := by
    intro q q' heq
    have hyeq : y q = y q' := congrArg Subtype.val heq
    have hxG : ((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ)) ∈ G := q.out.2
    have hxG' : ((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ)) ∈ G := q'.out.2
    have hxU : ((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      hall q.out
    have h1 := hyclose q
    have h2 := hyclose q'
    rw [hyeq] at h1
    have h2' : ‖y q' - ((((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ)‖ < 1 / 8 := by
      rw [norm_sub_rev]
      exact h2
    have htri : ‖((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
          Matrix (Fin n) (Fin n) ℂ)
          - ((((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)‖ < 1 / 4 := by
      calc ‖((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
            Matrix (Fin n) (Fin n) ℂ)
            - ((((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)‖
          = ‖((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ) - y q'
            + (y q' - ((((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ))‖ := by
            congr 1
            abel
        _ ≤ ‖((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ) - y q'‖
            + ‖y q' - ((((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
              Matrix (Fin n) (Fin n) ℂ)‖ := norm_add_le _ _
        _ < 1 / 8 + 1 / 8 := add_lt_add h1 h2'
        _ = 1 / 4 := by norm_num
    have hdist := jl_dist_unitary n ((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))
      ((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ)) hxU
    have hcloseGL : ‖((((((q.out : Matrix.GeneralLinearGroup (Fin n) ℂ))⁻¹ *
          ((q'.out : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 4 := by
      rwa [hdist] at htri
    have hclose : ‖(((q.out : ↥G)⁻¹ * (q'.out : ↥G) :
        Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ <
        1 / 4 := hcloseGL
    have hmemG : (((q.out : ↥G)⁻¹ * (q'.out : ↥G) :
        Matrix.GeneralLinearGroup (Fin n) ℂ)) ∈ G :=
      mul_mem (inv_mem hxG) hxG'
    have hSmem : (((q.out : ↥G)⁻¹ * (q'.out : ↥G) :
        Matrix.GeneralLinearGroup (Fin n) ℂ)) ∈ jlNearOneSet n G :=
      ⟨hmemG, hclose⟩
    have hsubmem : (((q.out : ↥G))⁻¹ * (q'.out : ↥G)) ∈
        (Subgroup.closure (jlNearOneSet n G)).subgroupOf G :=
      Subgroup.subset_closure hSmem
    have hclass : QuotientGroup.mk ((q.out : ↥G)) =
        QuotientGroup.mk ((q'.out : ↥G)) :=
      QuotientGroup.eq.mpr hsubmem
    have e1 : QuotientGroup.mk ((q.out : ↥G)) = q := Quotient.out_eq q
    have e2 : QuotientGroup.mk ((q'.out : ↥G)) = q' := Quotient.out_eq q'
    rw [e1, e2] at hclass
    exact hclass
  have hle : Nat.card (↥G ⧸ (Subgroup.closure (jlNearOneSet n G)).subgroupOf G)
      ≤ Nat.card ↥N :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_finsetCard N] at hle
  exact hle

/-- The unitary core: uniform bound for finite unitary subgroups. -/
private theorem jl_unitary_core (n : ℕ) :
    ∃ J : ℕ, ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ), Finite ↥G →
      (∀ g : ↥G, ((((g : Matrix.GeneralLinearGroup (Fin n) ℂ))) :
        Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) →
      ∃ A : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ), A ≤ G ∧
        (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
        (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        A.relIndex G ≤ J := by
  obtain ⟨N, hN⟩ := jl_cover_unitary n
  refine ⟨N.card, fun G hfin hall => ?_⟩
  have : Finite ↥G := hfin
  obtain ⟨hle, hcomm⟩ := jl_near_one_closure_comm n G hall
  refine ⟨Subgroup.closure (jlNearOneSet n G), hle, ?_, ?_, ?_⟩
  · intro g hg a ha
    exact jl_near_one_closure_normal n G hall g hg a ha
  · intro x hx y hy
    exact hcomm x hx y hy
  · exact jl_relIndex_le n G hall N hN

end jlCore

end MathlibExt.GroupTheory.JordanLinearGroupsWanted

@[expose] public section

/-!
# Jordan's theorem for finite complex linear groups — wishlist

Records that finite subgroups of `GL_n(ℂ)` have abelian normal subgroups of bounded index.
-/

namespace MathlibExt.GroupTheory.JordanLinearGroupsWanted

/--
**Jordan's theorem on finite linear groups.** For every natural number $n$ there is a natural
number $J$ such that every finite subgroup $G$ of $\mathrm{GL}_n(\mathbb{C})$ contains an abelian
subgroup $A$ that is normal in $G$ and has index $[G : A] \le J$.

Proves `Wanted` entry `jordan_linear_groups`.

Source: C. Jordan, J. Reine Angew. Math. 84 (1878); Lean
states complex GL_n specialization `GL_n(ℂ)` while general theorem holds over any char-zero field
with bound depending only on n.
-/
public theorem jordan_linear_groups
    (n : ℕ) : ∃ J : ℕ, ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) Complex)),
      Finite ↥G →
        ∃ (A : Subgroup (Matrix.GeneralLinearGroup (Fin n) Complex)),
          A ≤ G ∧
          (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
          (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
          A.relIndex G ≤ J := by
  obtain ⟨J, hJ⟩ := jl_unitary_core n
  refine ⟨J, fun G hfinG => ?_⟩
  have : Finite ↥G := hfinG
  obtain ⟨P, hP⟩ := jl_exists_conj_unitary n G
  have hφinj : Function.Injective (MulAut.conj P).toMonoidHom :=
    MulEquiv.injective (MulAut.conj P)
  have hfinG' : Finite ↥(G.map (MulAut.conj P).toMonoidHom) := by
    apply Finite.of_surjective (fun x : ↥G =>
      (⟨(MulAut.conj P).toMonoidHom x,
        Subgroup.mem_map.mpr
          ⟨(x : Matrix.GeneralLinearGroup (Fin n) ℂ), x.2, rfl⟩⟩ :
        ↥(G.map (MulAut.conj P).toMonoidHom)))
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hall' : ∀ u : ↥(G.map (MulAut.conj P).toMonoidHom),
      (((u : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
    have hPy := hP x hx
    have e : y = P * x * P⁻¹ := by
      rw [← hxy]
      exact MulAut.conj_apply P x
    subst e
    exact hPy
  obtain ⟨A', hAle, hAnorm, hAcomm, hAJ⟩ :=
    hJ (G.map (MulAut.conj P).toMonoidHom) hfinG' hall'
  exact jl_of_map_conj n J G _ hφinj A' hAle hAnorm hAcomm hAJ

end MathlibExt.GroupTheory.JordanLinearGroupsWanted
