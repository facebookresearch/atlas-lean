/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.GridErrors
import Mathlib.Tactic

/-!
# Almost sure limits on grids

The discounted population telescopes on each grid. The nonnegative integer times
are a common subsequence of every grid of step `1 / (m + 1)` for natural
`m`, so the limits agree. A summable error then handles any one characteristic on all grids.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν d : ℝ} {u : PMF ℕ} {χ : ℝ → Noise → ℝ}

/-- A sequence of positive mesh sizes with every nonnegative integer on every grid. -/
@[expose] public noncomputable def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

/-- The mesh size is positive at every index. -/
public lemma mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

/-- The mesh sizes tend to zero by `tendsto_one_div_add_atTop_nhds_zero_nat`. -/
public lemma mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Discount the characteristic sum by the growth exponent of the offspring law. -/
@[expose] public noncomputable def scaled (a : ℝ) (u : PMF ℕ) (χ : ℝ → Noise → ℝ)
    (t : ℝ) (ω : Noise) : ℝ := exp (-(growthRate a u * t)) * total a χ t ω

/-- The candidate limit, taken along nonnegative integer times. -/
@[expose] public noncomputable def gridLimit (a : ℝ) (u : PMF ℕ) (ω : Noise) : ℝ :=
  limUnder atTop fun n : ℕ ↦ scaled a u (living a) n ω

private lemma converge_of_differences {f : ℕ → ℝ} (hf : Summable fun n ↦ f (n + 1) - f n) :
    ∃ y, Tendsto f atTop (𝓝 y) := by
  have ht := hf.hasSum.tendsto_sum_nat.add_const (f 0)
  refine ⟨_, ht.congr' (Eventually.of_forall fun n ↦ ?_)⟩
  rw [Finset.sum_range_sub, sub_add_cancel]

private lemma converge_living (ha : 0 < a) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u)
    (hd : 0 < d) : ∀ᵐ ω ∂noiseLaw u, ∃ y, Tendsto
      (fun n : ℕ ↦ scaled a u (living a) (n * d) ω) atTop (𝓝 y) := by
  filter_upwards [(controlled_increment ha hu hd.le).grid ha hu hr hd] with ω h
  apply converge_of_differences
  refine (h.mul_left (exp (-(growthRate a u * d)))).congr fun n ↦ ?_
  simp only [scaled, Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_sub]
  rw [mul_add, neg_add, exp_add]
  have he (x y v w : ℝ) : exp (-y) * (exp (-x) * v - exp (-x) * (exp y * w)) =
      exp (-x) * exp (-y) * v - exp (-x) * w := by
    rw [exp_neg y]
    field_simp
  rw [← mul_sub]
  exact he _ _ _ _

/-- Under positive lifetime and growth rates and binary offspring, almost
surely the discounted population along `n * mesh m` for natural `n` converges
to the same limit for every natural `m`. -/
public theorem grid_living (ha : 0 < a) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∀ᵐ ω ∂noiseLaw u, ∀ m, Tendsto
      (fun n : ℕ ↦ scaled a u (living a) (n * mesh m) ω) atTop (𝓝 (gridLimit a u ω)) := by
  refine ae_all_iff.mpr fun m ↦ ?_
  filter_upwards [converge_living ha hu hr (mesh_pos m)] with ω hw
  obtain ⟨y, hy⟩ := hw
  have hseq : Tendsto (fun n : ℕ ↦ n * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n (Nat.succ_pos m)) tendsto_id
  have hi : Tendsto (fun n : ℕ ↦ scaled a u (living a) n ω) atTop (𝓝 y) := by
    refine (hy.comp hseq).congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply, mesh, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, mul_one_div_cancel (by positivity), mul_one]
  rw [gridLimit, hi.limUnder_eq]
  exact hy

/-- For positive rates and a supercritical binary law, any admissible
characteristic sum discounted at the growth rate converges almost surely
on every reciprocal integer grid to its coefficient times the population limit. -/
public theorem IsToll.grid (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∀ᵐ ω ∂noiseLaw u, ∀ m, Tendsto (fun n : ℕ ↦ scaled a u χ (n * mesh m) ω) atTop
      (𝓝 (coefficient a u χ * gridLimit a u ω)) := by
  refine ae_all_iff.mpr fun m ↦ ?_
  filter_upwards [grid_living ha hu hr,
    (h.controlled ha hν hu hr).grid ha hu hr (mesh_pos m)] with ω hz he
  have ht := he.tendsto_atTop_zero.add ((hz m).const_mul (coefficient a u χ))
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  unfold scaled
  ring

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
