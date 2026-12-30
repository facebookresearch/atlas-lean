/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Oscillation
import Mathlib.Tactic

/-!
# From reciprocal integer grids to real time

Between grid points, charge oscillations for those already born at the
left endpoint and full capacity for new arrivals. The new arrivals are
bounded by a difference of two cumulative sums. Neither the population
nor the number of mutations carried by a given clone size need be monotone.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t s d : ℝ} {u : PMF ℕ} {χ : ℝ → Noise → ℝ} {ω : Noise}

private lemma term_change (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (hw : Good a ν ω) (hst : s ≤ t) (ht : t < s + d) (c : Individual) :
    |term a χ t ω c - term a χ s ω c| ≤ term a (oscillation a ν χ d) s ω c +
      (term a (fun _ ↦ capacity a ν) (s + d) ω c - term a (fun _ ↦ capacity a ν) s ω c) := by
  by_cases hb : IsBorn ω c ∧ birthTime a ω c ≤ s
  · have hb' := And.intro hb.1 (hb.2.trans hst)
    have hb'' := And.intro hb.1 (hb'.2.trans ht.le)
    simp only [term, ite_eq_left hb, ite_eq_left hb', ite_eq_left hb'', sub_self, add_zero]
    have he := h.change_le hs (hw c) (s - birthTime a ω c) (sub_nonneg.mpr hst)
      (show t - s < d by linarith)
    rw [show s - birthTime a ω c + (t - s) = t - birthTime a ω c by ring] at he
    exact he
  · simp only [term, ite_eq_right hb, sub_zero, zero_add]
    by_cases hb' : IsBorn ω c ∧ birthTime a ω c ≤ t
    · rw [ite_eq_left hb', ite_eq_left ⟨hb'.1, hb'.2.trans ht.le⟩,
        abs_of_nonneg (h.nonneg ..)]
      exact h.bound _ _ (hw c)
    · rw [ite_eq_right hb', abs_zero]
      split
      · exact zero_le_one.trans (one_le_capacity ..)
      · exact le_rfl

/-- On a good tree, the change in a right locally constant admissible sum
from `s` to `t ∈ [s,s+d)` is bounded by the oscillation charges at `s` plus
the capacities of births in `(s,s+d]`. -/
public theorem IsToll.total_change (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (hw : Good a ν ω) (hst : s ≤ t) (ht : t < s + d) :
    |total a χ t ω - total a χ s ω| ≤ total a (oscillation a ν χ d) s ω +
      (total a (fun _ ↦ capacity a ν) (s + d) ω - total a (fun _ ↦ capacity a ν) s ω) := by
  let S := (hw.root.births (s + d)).toFinset
  have he {x : ℝ} (hx : x ≤ s + d) (f : ℝ → Noise → ℝ) :
      total a f x ω = ∑ c ∈ S, term a f x ω c :=
    total_eq_sum a x f ω S fun c hb hc ↦ (Set.Finite.mem_toFinset _).mpr ⟨hb, hc.trans hx⟩
  rw [he ht.le, he (hst.trans ht.le), he (hst.trans ht.le), he le_rfl,
    he (hst.trans ht.le), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun c _ ↦ term_change h hs hw hst ht c)

private lemma scale_change {r x y e : ℝ} (hr : 0 < r) (hy : 0 ≤ y)
    (hst : s ≤ t) (ht : t < s + d) (he : |x - y| ≤ e) :
    |exp (-(r * t)) * x - exp (-(r * s)) * y| ≤ exp (-(r * s)) * e +
      (1 - exp (-(r * d))) * (exp (-(r * s)) * y) := by
  have h₁ : exp (-(r * t)) ≤ exp (-(r * s)) := by gcongr
  have h₂ : exp (-(r * d)) * exp (-(r * s)) ≤ exp (-(r * t)) := by
    rw [← exp_add, show -(r * d) + -(r * s) = -(r * (s + d)) by ring]
    gcongr
  refine (abs_sub_le _ (exp (-(r * t)) * y) _).trans (add_le_add ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul h₁ he (abs_nonneg _) (exp_pos _).le
  · rw [← sub_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonneg hy,
      neg_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [sub_mul, one_mul]; gcongr) hy

private lemma scaled_change (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (hr : 0 < growthRate a u) (hw : Good a ν ω) (hst : s ≤ t) (ht : t < s + d) :
    |scaled a u χ t ω - scaled a u χ s ω| ≤ scaled a u (oscillation a ν χ d) s ω +
      (exp (growthRate a u * d) * scaled a u (fun _ ↦ capacity a ν) (s + d) ω -
        scaled a u (fun _ ↦ capacity a ν) s ω) +
      (1 - exp (-(growthRate a u * d))) * scaled a u χ s ω := by
  apply (scale_change hr (h.total_nonneg s ω) hst ht (h.total_change hs hw hst ht)).trans_eq
  unfold scaled
  rw [← mul_assoc (exp (growthRate a u * d)), ← exp_add,
    show growthRate a u * d + -(growthRate a u * (s + d)) = -(growthRate a u * s) by ring]
  ring

private lemma interpolate {X : ℝ → ℝ} {L : ℝ} {E : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (he : ∀ (m n : ℕ) t, (n : ℝ) * mesh m ≤ t → t < n * mesh m + mesh m → |X t - L| ≤ E m n)
    (hg : ∀ m, Tendsto (E m) atTop (𝓝 (B m))) (hb : Tendsto B atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (hb.eventually (gt_mem_nhds hε)).exists
  have hd := mesh_pos m
  have hi : Tendsto (fun t : ℝ ↦ ⌊t / mesh m⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hd)
  filter_upwards [eventually_ge_atTop (0 : ℝ), ((hg m).comp hi).eventually (gt_mem_nhds hm)]
    with t ht h
  rw [Real.dist_eq]
  have hl := Nat.floor_le (div_nonneg ht hd.le)
  have hu := Nat.lt_floor_add_one (t / mesh m)
  refine (he m _ t ((le_div_iff₀ hd).mp hl) ?_).trans_lt h
  simpa only [add_mul, one_mul] using (div_lt_iff₀ hd).mp hu

/-- If the discounted sum of an admissible right locally constant
contribution has a common limit on the reciprocal integer grids almost
surely, it has that same limit along all real times almost surely. The
rates are positive and the binary offspring law is supercritical. -/
public theorem IsToll.interpolate (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u)
    {L : Noise → ℝ} (hl : ∀ᵐ ω ∂noiseLaw u, ∀ m, Tendsto (fun n : ℕ ↦
      scaled a u χ (n * mesh m) ω) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ scaled a u χ t ω) atTop (𝓝 (L ω)) := by
  let M := fun _ : ℝ ↦ capacity a ν
  let O := fun m ↦ oscillation a ν χ (mesh m)
  have ho := ae_all_iff.mpr fun m ↦ (h.oscillation_toll (mesh m)).grid ha hν hu hr
  filter_upwards [ae_good ha hν hu, hl, (isToll_capacity a ν).grid ha hν hu hr, ho]
    with ω hw hX hM hO
  let X (t : ℝ) := scaled a u χ t ω
  let Y (t : ℝ) := scaled a u M t ω
  let y := coefficient a u M * gridLimit a u ω
  let r := growthRate a u
  let E (m n : ℕ) :=
    let s := (n : ℝ) * mesh m
    scaled a u (O m) s ω + (exp (r * mesh m) * Y (s + mesh m) - Y s) +
      (1 - exp (-(r * mesh m))) * X s + |X s - L ω|
  let B (m : ℕ) := coefficient a u (O m) * gridLimit a u ω +
    (exp (r * mesh m) * y - y) + (1 - exp (-(r * mesh m))) * L ω
  refine ExponentialPopulationBirthDeath.interpolate (E := E) (B := B) ?_ ?_ ?_
  · intro m n t hst ht
    exact (abs_sub_le _ (X (n * mesh m)) _).trans
      (add_le_add (scaled_change h hs hr hw hst ht) le_rfl)
  · intro m
    have hY : Tendsto (fun n : ℕ ↦ Y (n * mesh m + mesh m)) atTop (𝓝 y) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
        (hM m).comp (tendsto_add_atTop_nat 1)
    have he := (((hO m m).add ((hY.const_mul (exp (r * mesh m))).sub (hM m))).add
      ((hX m).const_mul (1 - exp (-(r * mesh m))))).add ((hX m).sub_const (L ω)).abs
    rw [sub_self, abs_zero, add_zero] at he
    exact he
  · have he := (((h.coefficient_oscillation hs ha hν hu hr).mul_const (gridLimit a u ω)).add
      (((mesh_zero.const_mul r).rexp.mul_const y).sub_const y)).add
      ((((mesh_zero.const_mul r).neg.rexp.const_sub 1)).mul_const (L ω))
    simp only [zero_mul, mul_zero, exp_zero, neg_zero, one_mul, sub_self, add_zero] at he
    exact he

/-- For positive lifetime rate and supercritical binary offspring, the
discounted population tends almost surely to the integer-grid limit as
real time tends to infinity. -/
public theorem living_limit (ha : 0 < a) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ scaled a u (living a) t ω) atTop
      (𝓝 (gridLimit a u ω)) :=
  (isToll_living a 1).interpolate (rightStep_living a 1) ha one_pos hu hr (grid_living ha hu hr)

/-- With positive rates and supercritical binary offspring the discounted
sum of an admissible right locally constant contribution tends almost surely
to its coefficient times the integer-grid limit as real time tends to infinity. -/
public theorem IsToll.real_limit (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ scaled a u χ t ω) atTop
      (𝓝 (coefficient a u χ * gridLimit a u ω)) :=
  h.interpolate hs ha hν hu hr (h.grid ha hν hu hr)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
