/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.RationalPhases
public import MathlibExt.NumberTheory.PrimeClosure.PrimePhase
import Mathlib.Tactic

/-!
# Real minor frequencies in a fixed progression

For a fixed reduced progression, suppose `N` tends to infinity and `Minor l N θ` holds along
the same filter. Expand the congruence condition by additive characters. Each shifted
frequency still satisfies the minor frequency criterion on the longer prime interval.
-/

open Real Finset Filter
open scoped FourierTransform Topology

namespace MathlibExt.NumberTheory.PrimeClosure

variable {W b : ℕ}

private theorem detect [NeZero W] (b p : ℕ) (θ : ℝ) :
    (∑ j : ZMod W, (𝐞 (-((θ + j.val) / W) * b) : ℂ) * (log p : ℂ) *
      (𝐞 ((θ + j.val) / W * p) : ℂ)) =
    if p ≡ b [MOD W] then W * ((log p : ℂ) * (𝐞 (θ * (p - (b : ℝ)) / W) : ℂ)) else 0 := by
  let z := (p : ZMod W) - b
  have he : z = 0 ↔ p ≡ b [MOD W] := sub_eq_zero.trans (ZMod.natCast_eq_natCast_iff ..)
  have ht (j : ZMod W) : (𝐞 (-((θ + j.val) / W) * b) : ℂ) *
      (𝐞 ((θ + j.val) / W * p) : ℂ) =
      ZMod.stdAddChar (j * z) * (𝐞 (θ * (p - (b : ℝ)) / W) : ℂ) := by
    have h := ZMod.stdAddChar_coe (N := W) ((j.val : ℤ) * (p - (b : ℤ)))
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    unfold z
    rw [h, fourierChar_apply, fourierChar_apply, fourierChar_apply, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [mul_comm _ (log p : ℂ), mul_assoc (log p : ℂ), ht]
  rw [← mul_sum, ← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [he]
  split_ifs <;> simp [mul_left_comm]

private theorem lift_sum (hb : Reduced W b) [NeZero W] (N : ℕ) (θ : ℝ) :
    (∑ j : ZMod W, (𝐞 (-((θ + j.val) / W) * b) : ℂ) *
      primeSum (W * N) ((θ + j.val) / W)) =
    W * ∑ n ∈ range N with (W * n + b).Prime,
      (log (W * n + b : ℕ) : ℂ) * (𝐞 (θ * n) : ℂ) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hb.1.trans hb.2.1
  let f (p : ℕ) := (log p : ℂ) * (𝐞 (θ * (p - (b : ℝ)) / W) : ℂ)
  have hf (n : ℕ) : f (W * n + b) =
      (log (W * n + b : ℕ) : ℂ) * (𝐞 (θ * n) : ℂ) := by
    unfold f
    rw [show θ * (↑(W * n + b) - (b : ℝ)) / W = θ * n by push_cast; field_simp; ring]
  have he := sum_class hb (0 : ZMod 1) N f
  simp only [ZMod.val_zero, mul_zero, zero_add, mul_one, hf,
    Subsingleton.elim (_ : ZMod 1) 0, true_and] at he
  rw [he]
  unfold primeSum
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [detect]
  rw [← sum_filter]
  have hh : ((W * N).primesLE.filter fun p => p ≡ b [MOD W]) =
      ((Ioc 0 (W * N)).filter fun p => p.Prime ∧ p ≡ b [MOD W]) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
    constructor
    · exact fun h => ⟨⟨h.1.2.pos, h.1.1⟩, h.1.2, h.2⟩
    · exact fun h => ⟨⟨h.1.2, h.2.1⟩, h.2.2⟩
  rw [hh]

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {θ : ι → ℝ}

private theorem minor_shift (h : Minor l N θ) (hw : 0 < W) (j : ℕ) :
    Minor l (fun i => W * N i) (fun i => (θ i + j) / W) := by
  intro a ha
  refine tendsto_atTop_mono (fun i => ?_) (h a ha)
  have hw₀ : (0 : ℝ) < W := by exact_mod_cast hw
  let x := (θ i + j) / W * a
  have ht : ‖((θ i * a : ℝ) : UnitAddCircle)‖ ≤ W * ‖(x : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq, UnitAddCircle.norm_eq]
    refine (round_le _ ((W : ℤ) * round x - (j : ℤ) * a)).trans (le_of_eq ?_)
    rw [← abs_of_pos hw₀, ← abs_mul]
    congr 1
    push_cast
    unfold x
    field_simp
    ring
  rw [Nat.cast_mul, mul_comm (W : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

private theorem constant_minor (h : Minor l N θ) :
    Tendsto (fun i => (∑ n ∈ range (N i), (𝐞 (θ i * n) : ℂ)) / N i) l (𝓝 0) := by
  have ht : Tendsto (fun i => (N i : ℝ) * ‖(θ i : UnitAddCircle)‖) l atTop := by
    simpa using h 1 one_pos
  refine squeeze_zero_norm' ?_ ht.inv_tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  have h₁ := geometric_bound (θ i) (Nat.zero_le (N i))
  rw [Nat.Ico_zero_eq_range] at h₁
  have hn : 0 < (N i : ℝ) := by
    by_contra! h₀
    exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h₀ (norm_nonneg _))
  rw [norm_div, Complex.norm_natCast, Pi.inv_apply, div_le_iff₀ hn, inv_mul_eq_div,
    le_div_iff₀ hi]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hn.le]

/-- For lengths tending to infinity and minor frequencies, the
normalized Fourier discrepancy of the prime weight in any fixed
reduced progression tends to zero along the given filter. -/
public theorem Minor.progression (h : Minor l N θ) (hn : Tendsto N l atTop)
    (hb : Reduced W b) :
    Tendsto (fun i => discrepancy W b (N i) (θ i) / N i) l (𝓝 0) := by
  have hw := hb.1.trans hb.2.1
  let : NeZero W := ⟨hw.ne'⟩
  have hn' : Tendsto (fun i => W * N i) l atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hw) hn
  let f (j : ZMod W) (i : ι) := (𝐞 (-((θ i + j.val) / W) * b) : ℂ) *
    (primeSum (W * N i) ((θ i + j.val) / W) / ↑(W * N i))
  have hf (j : ZMod W) (_ : j ∈ univ) : Tendsto (f j) l (𝓝 0) := by
    have hp := ((minor_shift h hw j.val).prime hn').norm
    rw [norm_zero] at hp
    exact squeeze_zero_norm (fun i => by simp [f]) hp
  have ht := ((tendsto_finsetSum univ hf).const_mul
    ((W.totient / (W : ℝ) : ℝ) : ℂ)).sub (constant_minor h)
  simp only [sum_const_zero, mul_zero, sub_zero] at ht
  refine ht.congr fun i => ?_
  simp only [f, ← mul_div_assoc, ← sum_div, lift_sum hb, discrepancy, sub_mul, one_mul,
    sum_sub_distrib, sub_div]
  congr 1
  have h₀ : (W : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  simp only [primeWeight, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    ← sum_filter, Complex.ofReal_mul, mul_assoc, ← mul_sum, Nat.cast_mul]
  rw [mul_left_comm _ (W : ℂ), mul_div_mul_left _ _ h₀]

end MathlibExt.NumberTheory.PrimeClosure
