/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.OrderMass
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Convergence of the squarefree Romanoff series -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset

/-- **Squarefree Romanoff weight.** For a squarefree natural number $d$ for which $2$ has
positive order $h$ modulo $d$, the weight is $1/(\varphi(d)h)$; it is zero otherwise. -/
@[expose] public noncomputable def weight (d : ℕ) : ℝ :=
  open Classical in
  if Squarefree d then (d.totient : ℝ)⁻¹ / (orderOf (2 : ZMod d) : ℝ) else 0

private theorem block_bound {C : ℝ} (bound : ∀ (X : ℕ), 2 ≤ X → ∀ s : Finset ℕ,
    (∀ d ∈ s, Squarefree d ∧ orderOf (2 : ZMod d) ∈ Icc 1 X) →
    ∑ d ∈ s, (d.totient : ℝ)⁻¹ ≤ C * Real.log X) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, Squarefree d ∧ 0 < orderOf (2 : ZMod d) ∧
      Nat.log 2 (orderOf (2 : ZMod d)) = j) :
    ∑ d ∈ s, weight d ≤ C * Real.log 2 * ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
  have hpow : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (by omega) 2
  have hm := bound _ hpow s fun d hd ↦ by
    obtain ⟨hsq, hpos, hj⟩ := hs d hd
    refine ⟨hsq, mem_Icc.mpr ⟨hpos, ?_⟩⟩
    simpa only [← hj] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (orderOf (2 : ZMod d))).le
  calc
    _ ≤ ∑ d ∈ s, (d.totient : ℝ)⁻¹ / (2 : ℝ) ^ j := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hsq, hpos, hj⟩ := hs d hd
      simp only [weight, hsq, ite_true]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        exact_mod_cast hj ▸ Nat.pow_log_le_self 2 hpos.ne')
    _ ≤ C * Real.log (↑(2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ j := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, one_div, inv_pow]
      push_cast
      ring

private theorem summable_majorant (A : ℝ) :
    Summable fun j : ℕ ↦ A * ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)).mul_left A
  apply h.congr
  intro j
  simp only [pow_one]
  ring

/-- **Convergence of the squarefree Romanoff series.** The sum of
$1/(\varphi(d)\operatorname{ord}_d(2))$ over squarefree moduli of positive order converges. -/
public theorem summable_weight : Summable weight := by
  classical
  obtain ⟨C, hC, hbound⟩ := sum_inv_totient_small_order
  let A := C * Real.log 2
  let B (j : ℕ) := A * ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.log_nonneg (by norm_num))
  have hB : Summable B := summable_majorant A
  apply summable_of_sum_le (c := ∑' j, B j)
  · intro d
    simp only [weight]
    split <;> positivity
  intro t
  let s := t.filter fun d ↦ Squarefree d ∧ 0 < orderOf (2 : ZMod d)
  let idx (d : ℕ) := Nat.log 2 (orderOf (2 : ZMod d))
  have he : ∑ d ∈ s, weight d = ∑ d ∈ t, weight d := by
    apply sum_subset (filter_subset ..)
    intro d hd hds
    by_cases h : Squarefree d
    · have hn : orderOf (2 : ZMod d) = 0 := by
        by_contra! hp
        exact hds (mem_filter.mpr ⟨hd, h, Nat.pos_of_ne_zero hp⟩)
      simp [weight, hn]
    · simp [weight, h]
  rw [← he, ← sum_fiberwise_of_maps_to (fun d (hd : d ∈ s) ↦ mem_image_of_mem idx hd)]
  apply le_trans _ (hB.sum_le_tsum (s.image idx) (fun j _ ↦ by dsimp [B]; positivity))
  apply sum_le_sum
  intro j _
  apply block_bound hbound
  intro d hd
  obtain ⟨hds, hj⟩ := mem_filter.mp hd
  obtain ⟨_, hsq, hpos⟩ := mem_filter.mp hds
  exact ⟨hsq, hpos, hj⟩

end MathlibExt.NumberTheory.Romanoff
