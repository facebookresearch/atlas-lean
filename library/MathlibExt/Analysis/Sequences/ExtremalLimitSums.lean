/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# When extremal limits are additive

For bounded real sequences, the two terms must approach their respective extremal limits
along a common subsequence, not merely along separate ones. Complementary oscillations can make
both inequalities strict.
-/

public section

open Filter Set Topology Bornology

namespace Real

private lemma bounded_sum_range {x y : ℕ → ℝ} (hx : IsBounded (range x))
    (hy : IsBounded (range y)) : IsBounded (range (x + y)) := by
  obtain ⟨⟨lx, hlx⟩, ⟨ux, hux⟩⟩ := isBounded_iff_bddBelow_bddAbove.mp hx
  obtain ⟨⟨ly, hly⟩, ⟨uy, huy⟩⟩ := isBounded_iff_bddBelow_bddAbove.mp hy
  apply isBounded_iff_bddBelow_bddAbove.mpr
  constructor
  · refine ⟨lx + ly, ?_⟩; rintro _ ⟨n, rfl⟩
    exact add_le_add (hlx (mem_range_self n)) (hly (mem_range_self n))
  · refine ⟨ux + uy, ?_⟩; rintro _ ⟨n, rfl⟩
    exact add_le_add (hux (mem_range_self n)) (huy (mem_range_self n))

private lemma joint_limits_at_cluster_of_sum {x y : ℕ → ℝ} (hx : IsBounded (range x)) {c : ℝ}
    (hc : MapClusterPt c atTop (x + y)) : ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ a : ℝ,
      Tendsto (x ∘ i) atTop (𝓝 a) ∧ Tendsto (y ∘ i) atTop (𝓝 (c - a)) := by
  obtain ⟨j, hj, hs⟩ := hc.tendsto_subseq
  obtain ⟨a, _, k, hk, ha⟩ := tendsto_subseq_of_bounded hx (x := x ∘ j)
    (fun n ↦ mem_range_self (j n))
  refine ⟨j ∘ k, hj.comp hk, a, ha, ?_⟩
  simpa only [Function.comp_def, Pi.add_apply, add_sub_cancel_left] using
    (hs.comp hk.tendsto_atTop).sub ha

/-- **Equality in the upper-limit inequality for sums.**
Let $(x_n)$ and $(y_n)$ be bounded real sequences indexed by the nonnegative integers. Then
$\limsup_n(x_n+y_n)=\limsup_n x_n+\limsup_n y_n$ if and only if a single strictly increasing
map $i:\mathbb N\to\mathbb N$ satisfies $x_{i(k)}\to\limsup_n x_n$ and
$y_{i(k)}\to\limsup_n y_n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.8(a,b), p. 81, https://www.jirka.org/ra/. The exercise asks for the
inequality and a strict example; the equality criterion is derived here. -/
theorem limsup_add_eq_iff_common_subsequence {x y : ℕ → ℝ} (hx : IsBounded (range x))
    (hy : IsBounded (range y)) : limsup (x + y) atTop = limsup x atTop + limsup y atTop ↔
      ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (x ∘ i) atTop (𝓝 (limsup x atTop)) ∧
        Tendsto (y ∘ i) atTop (𝓝 (limsup y atTop)) := by
  obtain ⟨xl, xu⟩ := isBounded_iff_bddBelow_bddAbove.mp hx
  obtain ⟨yl, yu⟩ := isBounded_iff_bddBelow_bddAbove.mp hy
  obtain ⟨sl, su⟩ := isBounded_iff_bddBelow_bddAbove.mp (bounded_sum_range hx hy)
  constructor
  · intro h
    obtain ⟨i, hi, a, ha, hb⟩ := joint_limits_at_cluster_of_sum hx
      (MapClusterPt.limsup sl.isBoundedUnder_of_range.isCoboundedUnder_le
        su.isBoundedUnder_of_range)
    have hxa := (MapClusterPt.of_comp hi.tendsto_atTop ha.mapClusterPt).le_limsup
      xu.isBoundedUnder_of_range
    have hyb := (MapClusterPt.of_comp hi.tendsto_atTop hb.mapClusterPt).le_limsup
      yu.isBoundedUnder_of_range
    have h₁ : a = limsup x atTop := by linarith
    have h₂ : limsup (x + y) atTop - a = limsup y atTop := by linarith
    exact ⟨i, hi, h₁ ▸ ha, h₂ ▸ hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    have hs : Tendsto ((x + y) ∘ i) atTop (𝓝 (limsup x atTop + limsup y atTop)) := ha.add hb
    exact le_antisymm (limsup_add_le xl.isBoundedUnder_of_range xu.isBoundedUnder_of_range
      yl.isBoundedUnder_of_range.isCoboundedUnder_le yu.isBoundedUnder_of_range)
      ((MapClusterPt.of_comp hi.tendsto_atTop hs.mapClusterPt).le_limsup su.isBoundedUnder_of_range)

/-- **Equality in the lower-limit inequality for sums.**
Let $(x_n)$ and $(y_n)$ be bounded real sequences indexed by the nonnegative integers. Then
$\liminf_n(x_n+y_n)=\liminf_n x_n+\liminf_n y_n$ if and only if a single strictly increasing
map $i:\mathbb N\to\mathbb N$ satisfies $x_{i(k)}\to\liminf_n x_n$ and
$y_{i(k)}\to\liminf_n y_n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.7(b,c), p. 81, https://www.jirka.org/ra/. The exercise asks for the
inequality and a strict example; the equality criterion is derived here. -/
theorem liminf_add_eq_iff_common_subsequence {x y : ℕ → ℝ} (hx : IsBounded (range x))
    (hy : IsBounded (range y)) : liminf (x + y) atTop = liminf x atTop + liminf y atTop ↔
      ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (x ∘ i) atTop (𝓝 (liminf x atTop)) ∧
        Tendsto (y ∘ i) atTop (𝓝 (liminf y atTop)) := by
  obtain ⟨xl, xu⟩ := isBounded_iff_bddBelow_bddAbove.mp hx
  obtain ⟨yl, yu⟩ := isBounded_iff_bddBelow_bddAbove.mp hy
  obtain ⟨sl, su⟩ := isBounded_iff_bddBelow_bddAbove.mp (bounded_sum_range hx hy)
  constructor
  · intro h
    obtain ⟨i, hi, a, ha, hb⟩ := joint_limits_at_cluster_of_sum hx
      (MapClusterPt.liminf su.isBoundedUnder_of_range.isCoboundedUnder_ge
        sl.isBoundedUnder_of_range)
    have hxa := (MapClusterPt.of_comp hi.tendsto_atTop ha.mapClusterPt).liminf_le
      xl.isBoundedUnder_of_range
    have hyb := (MapClusterPt.of_comp hi.tendsto_atTop hb.mapClusterPt).liminf_le
      yl.isBoundedUnder_of_range
    have h₁ : a = liminf x atTop := by linarith
    have h₂ : liminf (x + y) atTop - a = liminf y atTop := by linarith
    exact ⟨i, hi, h₁ ▸ ha, h₂ ▸ hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    have hs : Tendsto ((x + y) ∘ i) atTop (𝓝 (liminf x atTop + liminf y atTop)) := ha.add hb
    exact le_antisymm
      ((MapClusterPt.of_comp hi.tendsto_atTop hs.mapClusterPt).liminf_le sl.isBoundedUnder_of_range)
      (le_liminf_add xl.isBoundedUnder_of_range xu.isBoundedUnder_of_range
        yl.isBoundedUnder_of_range yu.isBoundedUnder_of_range.isCoboundedUnder_ge)

private lemma alternating_extrema (v : ℕ → ℝ)
    (h : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hz : ∃ᶠ n in atTop, v n = 0)
    (ho : ∃ᶠ n in atTop, v n = 1) :
    IsBounded (range v) ∧ liminf v atTop = 0 ∧ limsup v atTop = 1 := by
  have lo : BddBelow (range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (h n).1⟩
  have hi : BddAbove (range v) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (h n).2⟩
  exact ⟨isBounded_iff_bddBelow_bddAbove.mpr ⟨lo, hi⟩,
    le_antisymm (liminf_le_of_frequently_le (hz.mono fun _ hn ↦ hn.le) lo.isBoundedUnder_of_range)
      (le_liminf_of_le hi.isBoundedUnder_of_range.isCoboundedUnder_ge (.of_forall fun n ↦ (h n).1)),
    le_antisymm (limsup_le_of_le lo.isBoundedUnder_of_range.isCoboundedUnder_le
      (.of_forall fun n ↦ (h n).2))
      (le_limsup_of_frequently_le (ho.mono fun _ hn ↦ hn.ge) hi.isBoundedUnder_of_range)⟩

/-- **Strict inequalities for both extremal limits of a sum.**
There exist two bounded real sequences $(x_n)$ and $(y_n)$ for which
$\liminf_n x_n+\liminf_n y_n<\liminf_n(x_n+y_n)$ and
$\limsup_n(x_n+y_n)<\limsup_n x_n+\limsup_n y_n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercises 2.3.7(c) and 2.3.8(b), p. 81, https://www.jirka.org/ra/. The choice of one pair
of complementary sequences witnessing both strict inequalities is derived here. -/
theorem exists_strict_liminf_and_limsup_add : ∃ x y : ℕ → ℝ,
    IsBounded (range x) ∧ IsBounded (range y) ∧
    liminf x atTop + liminf y atTop < liminf (x + y) atTop ∧
    limsup (x + y) atTop < limsup x atTop + limsup y atTop := by
  let x (n : ℕ) : ℝ := if Even n then 0 else 1
  let y (n : ℕ) : ℝ := if Even n then 1 else 0
  have he : ∃ᶠ n : ℕ in atTop, Even n := frequently_atTop.mpr
    fun N ↦ ⟨2 * N, by omega, by simp⟩
  have ho : ∃ᶠ n : ℕ in atTop, ¬ Even n := frequently_atTop.mpr
    fun N ↦ ⟨2 * N + 1, by omega, by simp⟩
  obtain ⟨hx, hi, hs⟩ := alternating_extrema x (fun n ↦ by unfold x; split <;> norm_num [mem_Icc])
    (he.mono fun n hn ↦ by simp [x, hn]) (ho.mono fun n hn ↦ by simp [x, hn])
  obtain ⟨hy, hi', hs'⟩ := alternating_extrema y (fun n ↦ by unfold y; split <;> norm_num [mem_Icc])
    (ho.mono fun n hn ↦ by simp [y, hn]) (he.mono fun n hn ↦ by simp [y, hn])
  have hsum : x + y = fun _ ↦ 1 := by ext n; by_cases hn : Even n <;> simp [x, y, hn]
  refine ⟨x, y, hx, hy, ?_⟩
  norm_num [hsum, hi, hi', hs, hs', liminf_const, limsup_const]

end Real
