/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FormalHeckeReduction
public import MathlibExt.NumberTheory.PartitionCongruences.PoleFamilies
import Mathlib.Tactic

/-!
# The level change for the upper Hecke branches

For nonzero `p`, if the input is invariant at level `p²`, the translated branches
are permuted by the action at level `p`. Averaging keeps precisely
the Fourier coefficients with index divisible by `p`.
-/

open UpperHalfPlane ModularForm PowerSeries CongruenceSubgroup Finset
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped MatrixGroups Manifold Real

namespace MathlibExt.PartitionCongruences

variable {p : ℕ} {f : ℍ → ℂ} {a : ℂ⟦X⟧}

private theorem branch_change [NeZero p] (γ : SL(2, ℤ)) (hc : γ ∈ Gamma0 p)
    (i j : ℕ) (he : (p : ℤ) ∣ γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j) (z : ℍ) :
    ∃ δ ∈ Gamma0 (p ^ 2), heckeUpperMatrix p i • (γ • z) =
      δ • (heckeUpperMatrix p j • z) := by
  obtain ⟨t, ht⟩ := he
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  let δ : SL(2, ℤ) := ⟨!![γ 0 0 + i * γ 1 0, t; p * γ 1 0, γ 1 1 - γ 1 0 * j], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd + γ 1 0 * ht⟩
  have hm : δ ∈ Gamma0 (p ^ 2) := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, sq]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hc))
  refine ⟨δ, hm, ?_⟩
  have hp := NeZero.ne p
  apply UpperHalfPlane.ext
  rw [coe_heckeUpperMatrix_smul hp, coe_specialLinearGroup_apply,
    coe_specialLinearGroup_apply, coe_heckeUpperMatrix_smul hp]
  have ht' := congrArg (Int.cast : ℤ → ℂ) ht
  push_cast at ht'
  simp only [algebraMap_int_eq, Fin.isValue, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Matrix.cons_val_one, Int.cast_sub, Complex.ofReal_sub, δ]
  have hn : (p : ℂ) ≠ 0 := NeZero.ne _
  rw [show (p : ℂ) * γ 1 0 * (((z : ℂ) + j) / p) + (γ 1 1 - (γ 1 0 : ℂ) * j) =
    γ 1 0 * (z : ℂ) + γ 1 1 by field_simp; ring]
  have hden : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero γ z
  rw [div_add' _ _ _ hden, div_div, div_eq_div_iff (mul_ne_zero hden hn) hden]
  rw [mul_comm ((γ 1 0 : ℂ) * z + γ 1 1) (p : ℂ), ← mul_assoc]
  congr 1
  field_simp
  linear_combination ht'

/-- For nonzero `p`, averaging a holomorphic `Γ₀(p²)`-invariant
function along the upper Hecke branches yields a holomorphic
`Γ₀(p)`-invariant function. -/
public theorem Level.average [NeZero p] (hf : Level (p ^ 2) f) :
    Level p (ModularForm.heckeU 0 p f) := by
  refine ⟨mdifferentiable_heckeU hf.holo _ _, fun γ hγ z ↦ ?_⟩
  let a := (γ 0 0 : ZMod p)
  let b := (γ 0 1 : ZMod p)
  let d := (γ 1 1 : ZMod p)
  have hc := Gamma0_mem.mp hγ
  have had : a * d = 1 := by
    have he := γ.det_coe
    rw [Matrix.det_fin_two] at he
    have h := congrArg (Int.cast : ℤ → ZMod p) he
    push_cast at h
    simpa [hc] using h
  let σ (j : ℕ) := (d * (b + j * d)).val
  let τ (j : ℕ) := (a * (j * a - b)).val
  rw [heckeU_apply _ (NeZero.ne p), heckeU_apply _ (NeZero.ne p)]
  congr 1
  refine sum_nbij' σ τ (fun _ _ ↦ mem_range.mpr (ZMod.val_lt _))
    (fun _ _ ↦ mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
  · intro j hj
    simp only [σ, τ, ZMod.natCast_zmod_val]
    rw [mul_right_comm d, mul_comm d a, had, one_mul, add_sub_cancel_left,
      mul_left_comm, had, mul_one, ZMod.val_natCast_of_lt (mem_range.mp hj)]
  · intro j hj
    simp only [σ, τ, ZMod.natCast_zmod_val]
    rw [mul_right_comm a, had, one_mul, add_sub_cancel, mul_left_comm, mul_comm d a,
      had, mul_one, ZMod.val_natCast_of_lt (mem_range.mp hj)]
  · intro i _
    have he : (p : ℤ) ∣ γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * σ i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [σ, ZMod.natCast_zmod_val, hc, mul_zero, add_zero]
      rw [← mul_assoc, had, one_mul, sub_self]
    obtain ⟨δ, hδ, he'⟩ := branch_change γ hγ i (σ i) he z
    rw [he', hf.invariant δ hδ]

private theorem branch_sum (hp : p ≠ 0) (n : ℕ) (z : ℍ) :
    ∑ j ∈ range p, seriesParam (heckeUpperMatrix p j • z) ^ n =
      if p ∣ n then (p : ℂ) * seriesParam z ^ (n / p) else 0 := by
  let u := Complex.exp (2 * Real.pi * Complex.I / p)
  let v := Complex.exp (2 * Real.pi * Complex.I * z / p)
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hζ : IsPrimitiveRoot u p := Complex.isPrimitiveRoot_exp _ hp
  have h (j : ℕ) : seriesParam (heckeUpperMatrix p j • z) ^ n = v ^ n * (u ^ n) ^ j := by
    rw [show seriesParam (heckeUpperMatrix p j • z) = v * u ^ j by
      rw [seriesParam, Function.Periodic.qParam, coe_heckeUpperMatrix_smul hp,
        Complex.ofReal_one, div_one]
      dsimp [v, u]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      field_simp, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j n]
  simp only [h, ← mul_sum]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hv : v ^ p = seriesParam z := by
      rw [seriesParam, Function.Periodic.qParam, Complex.ofReal_one, div_one]
      dsimp [v]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn]
    simp [pow_mul, hζ.pow_eq_one, hv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), mul_comm]
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd _).mp hd), ← pow_mul, Nat.mul_comm n p,
      pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]

/-- The Hecke average of a convergent Fourier expansion at nonzero
index `p` has Fourier series given by coefficient extraction. -/
public theorem average_series (hp : p ≠ 0) (hf : HasQSeries a f) :
    HasQSeries (PowerSeries.heckeU p a) (ModularForm.heckeU 0 p f) := by
  intro z
  rw [heckeU_apply _ hp]
  have h := (hasSum_sum (s := range p) (fun j _ ↦ hf (heckeUpperMatrix p j • z))).mul_left
    ((p : ℂ)⁻¹)
  change HasSum (fun i ↦ (p : ℂ)⁻¹ * ∑ j ∈ range p,
    coeff i a * seriesParam (heckeUpperMatrix p j • z) ^ i) _ at h
  simp only [← mul_sum, branch_sum hp] at h
  have hi : Function.Injective (fun k : ℕ ↦ p * k) := mul_right_injective₀ hp
  have hs := (hi.hasSum_iff (f := fun i ↦ (p : ℂ)⁻¹ * (coeff i a *
    (if p ∣ i then (p : ℂ) * seriesParam z ^ (i / p) else 0))) (by
      intro i hn
      have hd : ¬p ∣ i := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [hd])).mpr h
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  change HasSum (fun i ↦ coeff i (PowerSeries.heckeU p a) * seriesParam z ^ i) _
  convert hs using 1
  funext i
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, coeff_heckeU,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
  field_simp

end MathlibExt.PartitionCongruences
