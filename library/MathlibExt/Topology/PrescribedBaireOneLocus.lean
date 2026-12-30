/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.BaireOneContinuityPoints
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Realizing prescribed continuity sets by bounded Baire-one functions

A countable intersection of open sets in a metric space can be prescribed as the zero set of
a nonnegative upper semicontinuous function with decreasing continuous approximants. If the
set is dense, this function is continuous exactly there.
-/

public section

open Filter Set Metric
open scoped Topology NNReal

namespace MathlibExt.BaireLoci

variable {X : Type*} [MetricSpace X]

/-- **Countable intersections of open sets are exactly the zero sets of decreasing limits.**
In a metric space, a set $S$ is a $G_\delta$ set if and only if it is the zero set of an upper
semicontinuous real function obtained as the pointwise limit of a decreasing sequence of
continuous functions taking values in $[0,1]$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.16, p. 244,
https://www.jirka.org/ra/, asks for continuous approximants to the particular popcorn function
on the unit interval. The zero-set prescription is a separate result. -/
theorem isGdelta_iff_zeroSet_decreasing_limit (S : Set X) : IsGδ S ↔
    ∃ (f : X → ℝ) (u : ℕ → X → ℝ), UpperSemicontinuous f ∧ (∀ n, Continuous (u n)) ∧
      Antitone u ∧ (∀ n x, u n x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) ∧
      ∀ x, f x = 0 ↔ x ∈ S := by
  classical
  constructor
  · intro hS
    obtain ⟨O, ho, hO⟩ := hS.eq_iInter_nat
    let w (j : ℕ) := (1 : ℝ) / 2 / 2 ^ j
    let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hw (j : ℕ) : 0 < w j := by dsimp [w]; positivity
    let T (n j : ℕ) (x : X) : ℝ := thickenedIndicator (hδ n) (O j)ᶜ x
    let B (j : ℕ) (x : X) := if x ∈ O j then (0 : ℝ) else 1
    have hT (n j : ℕ) (x : X) : T n j x ∈ Icc 0 1 :=
      ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hδ n) (O j)ᶜ x⟩
    have hB (j : ℕ) (x : X) : B j x ∈ Icc 0 1 := by dsimp [B]; split <;> simp
    have dom (t : ℝ) (ht : t ∈ Icc 0 1) (j : ℕ) : w j * t ∈ Icc 0 (w j) :=
      ⟨mul_nonneg (hw j).le ht.1, mul_le_of_le_one_right (hw j).le ht.2⟩
    have hs : Summable w := summable_geometric_two' 1
    let f (x : X) := ∑' j, w j * B j x
    let u (n : ℕ) (x : X) := ∑' j, w j * T n j x
    have bound (n j : ℕ) (x : X) : ‖w j * T n j x‖ ≤ w j := by
      have ht := dom _ (hT n j x) j
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have summ (n : ℕ) (x : X) : Summable (fun j ↦ w j * T n j x) :=
      hs.of_nonneg_of_le (fun j ↦ (dom _ (hT n j x) j).1) (fun j ↦ (dom _ (hT n j x) j).2)
    have hc (n : ℕ) : Continuous (u n) := continuous_tsum
      (fun j ↦ continuous_const.mul
        (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) _).continuous))
      hs (fun j x ↦ bound n j x)
    have hm : Antitone u := by
      intro n m hnm x
      apply Summable.tsum_le_tsum _ (summ m x) (summ n x)
      intro j; apply mul_le_mul_of_nonneg_left _ (hw j).le
      apply NNReal.coe_le_coe.mpr
      exact thickenedIndicator_mono (hδ m) (hδ n)
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hnm 1)) _ x
    have hu (n : ℕ) (x : X) : u n x ∈ Icc 0 1 := by
      refine ⟨tsum_nonneg (fun j ↦ (dom _ (hT n j x) j).1), ?_⟩
      exact ((summ n x).tsum_le_tsum (fun j ↦ (dom _ (hT n j x) j).2) hs).trans_eq
        (tsum_geometric_two' 1)
    have lim (x : X) : Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
      apply tendsto_tsum_of_dominated_convergence hs _ (.of_forall fun n j ↦ bound n j x)
      intro j
      have h := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat (O j)ᶜ) x
      rw [(ho j).isClosed_compl.closure_eq] at h
      apply Filter.Tendsto.const_mul
      by_cases hx : x ∈ O j <;> simpa [T, B, hx] using NNReal.tendsto_coe.mpr h
    have hle (n : ℕ) (x : X) : f x ≤ u n x :=
      Antitone.le_of_tendsto (fun i j hij ↦ hm hij x) (lim x) n
    have usc : UpperSemicontinuous f := by
      intro x b hb
      obtain ⟨n, hn⟩ := ((lim x).eventually_lt_const hb).exists
      exact ((hc n).continuousAt.eventually_lt_const hn).mono (fun y hy ↦ (hle n y).trans_lt hy)
    refine ⟨f, u, usc, hc, hm, hu, lim, fun x ↦ ?_⟩
    rw [hO, mem_iInter]
    constructor
    · intro hz j; by_contra hj
      have hsB := hs.of_nonneg_of_le (fun k ↦ (dom _ (hB k x) k).1) (fun k ↦ (dom _ (hB k x) k).2)
      have hpos : 0 < f x := hsB.tsum_pos (fun k ↦ (dom _ (hB k x) k).1) j
        (by simpa [B, hj] using hw j)
      exact (ne_of_gt hpos) hz
    · intro hx; simp [f, B, hx]
  · rintro ⟨f, u, usc, _, _, hu, lim, hz⟩
    let O (n : ℕ) := f ⁻¹' Iio (1 / ((n : ℝ) + 1))
    refine isGδ_iff_eq_iInter_nat.mpr ⟨O, fun n ↦ usc.isOpen_preimage _, ?_⟩
    ext x; rw [mem_iInter, ← hz]
    constructor
    · intro h n; change f x < 1 / ((n : ℝ) + 1); rw [h]; positivity
    · intro h
      have h₀ : 0 ≤ f x := ge_of_tendsto (lim x) (.of_forall fun n ↦ (hu n x).1)
      apply h₀.antisymm'; by_contra! hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
      exact (not_lt_of_ge (h n).le) hn

/-- **The dense Gδ sets are precisely the continuity sets of real Baire-one functions.**
On a metric Baire space, a set $S$ is dense and $G_\delta$ if and only if some real Baire-one
function is continuous precisely on $S$.

Source: `IsBaireOne.dense_isGdelta_setOf_continuousAt` gives necessity; the realization is
proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.16, p. 244,
https://www.jirka.org/ra/, on the popcorn function on the unit interval. -/
theorem dense_isGdelta_iff_baireOne_continuitySet [BaireSpace X] (S : Set X) :
    Dense S ∧ IsGδ S ↔ ∃ f : X → ℝ, IsBaireOne f ∧ ∀ x, ContinuousAt f x ↔ x ∈ S := by
  constructor
  · rintro ⟨hd, hG⟩
    obtain ⟨f, u, usc, hc, _, hu, lim, hz⟩ := (isGdelta_iff_zeroSet_decreasing_limit S).mp hG
    refine ⟨f, ⟨u, hc, lim⟩, fun x ↦ ⟨fun h ↦ (hz x).mp ?_, fun hx ↦ ?_⟩⟩
    · apply (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto _ h
      exact (mem_closure_iff_frequently.mp (hd x)).mono (fun y hy ↦ (hz y).mpr hy)
    · have h₀ (y : X) : 0 ≤ f y := ge_of_tendsto (lim y) (.of_forall fun n ↦ (hu n y).1)
      apply Metric.continuousAt_iff'.mpr
      intro ε hε
      have hlt := usc x ε (show f x < ε by rwa [(hz x).mpr hx])
      filter_upwards [hlt] with y hy
      simpa only [(hz x).mpr hx, Real.dist_eq, sub_zero, abs_of_nonneg (h₀ y)] using hy
  · rintro ⟨f, hf, h⟩
    have e : {x | ContinuousAt f x} = S := by ext x; exact h x
    simpa only [e] using hf.dense_isGdelta_setOf_continuousAt

end MathlibExt.BaireLoci
