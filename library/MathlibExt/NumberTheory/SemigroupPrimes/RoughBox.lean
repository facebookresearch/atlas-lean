/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Occupancy

/-!
# Cancellation on a rectangle of rough numbers

The loss in the bilinear estimate tends to zero as the logarithmic cutoff
and the modulus both tend to infinity. Neither limit needs a prescribed
lower rate relative to the other.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real Filter Topology

/-- The rectangle count constant times the square root of `variance z q`. -/
def boxLoss (z : ℝ) (q : ℕ) := boxConstant * Real.sqrt (variance z q)

/-- For all real `z` and natural `q`, the loss factor for rectangles is nonnegative. -/
theorem boxLoss_nonneg (z : ℝ) (q : ℕ) : 0 ≤ boxLoss z q :=
  mul_nonneg boxConstant_pos.le (Real.sqrt_nonneg _)

/-- Along any filter on which the real cutoff `z` and natural modulus `q` both tend to infinity,
`boxLoss z q` tends to zero. -/
theorem tendsto_boxLoss {ι : Type*} {l : Filter ι} {z : ι → ℝ} {q : ι → ℕ}
    (hz : Tendsto z l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun i => boxLoss (z i) (q i)) l (𝓝 0) := by
  have hp := (tendsto_penalty_sq.comp hq).const_mul (boxConstant ^ 2)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (3 / 4) (by norm_num)).comp hz)
    |>.const_mul 4
  have hd (x : ℝ) : 3 * x / 4 = 3 / 4 * x := by ring
  simpa only [boxLoss, variance, hd, Function.comp_def, Real.rpow_two, neg_mul,
    mul_assoc, mul_zero, add_zero, Real.sqrt_zero] using (hp.add he).sqrt.const_mul boxConstant

/-- Suppose `z ≥ 32` and the sides of a rectangle have lengths `P, M ≥ exp z`,
with `q * exp z ≤ P * M` for the positive modulus `q`. For a primitive character
and arbitrary subsets of positive integers on those sides with all prime factors
above `exp z`, this estimates a bilinear sum weighted on the first side by a
function bounded in norm by `L ≥ 0`. -/
theorem rough_box {z P M L : ℝ} {q : ℕ} [NeZero q] {ψ : AddChar (ZMod q) ℂ}
    (hψ : ψ.IsPrimitive) (hz : 32 ≤ z) (hP : exp z ≤ P) (hM : exp z ≤ M)
    (hq : q * exp z ≤ P * M) {s t : Finset ℕ}
    (hs : s ⊆ sifted z ⌊P⌋₊) (ht : t ⊆ sifted z ⌊M⌋₊) {f : ℕ → ℂ}
    (hL : 0 ≤ L) (hf : ∀ n ∈ s, ‖f n‖ ≤ L) :
    ‖∑ n ∈ s, f n * ∑ m ∈ t, ψ ↑(n * m)‖ ≤ L * (P * M) / z ^ 2 * boxLoss z q := by
  have hz' : 0 < z := by linarith
  have hp := (exp_pos z).trans_le hP
  have hm := (exp_pos z).trans_le hM
  have hc := boxConstant_pos
  have hb := boxLoss_nonneg z q
  have hu := occupancy_nonneg hz'.le q hp.le
  have hv := occupancy_nonneg hz'.le q hm.le
  apply le_of_sq_le_sq _ (by positivity)
  refine (bilinear hψ (occupancy_bound hz hp.le hs) (occupancy_bound hz hm.le ht) hf).trans ?_
  have h1 := card_bound hz hP hs
  have h2 := card_bound hz hM ht
  have h3 := occupancy_product hz' hP hM hq
  calc
    _ ≤ L ^ 2 * (P * (boxConstant / z)) * (M * (boxConstant / z)) *
        (P * M / z ^ 2 * variance z q) := by gcongr
    _ = _ := by
      rw [boxLoss, mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg z q)]
      ring

end MetaMathlibExt.SemigroupPrimes
