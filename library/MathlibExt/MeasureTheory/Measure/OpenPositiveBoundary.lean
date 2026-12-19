/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Open sets with boundaries of positive measure

Cover the rational points of the unit interval with open intervals of small total length.
Their union is dense in the interval but its boundary has positive length. Joining the vertical
strips above the union by an upper band keeps a positive-area boundary while making an open
connected planar set.
-/

public section

open Set Metric MeasureTheory Bornology
open scoped ENNReal

namespace OpenPositiveBoundary

local notation "J" => Ioo (0 : ℝ) 1
local notation "Rats" => range ((↑) : ℚ → ℝ)

/-- **Short intervals around a prescribed sequence of points.**
For any sequence $r_n\in(0,1)$ and any $\varepsilon>0$, there are intervals
$(a_n,b_n)\subseteq(0,1)$ containing the respective $r_n$, whose lengths have a convergent sum
strictly less than $\varepsilon$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.4(a), p. 127, for the rationals in the unit interval and a budget of $1/2$.
The arbitrary sequence and positive budget are derived here. -/
theorem exists_short_intervals (r : ℕ → ℝ) (hr : ∀ n, r n ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ → ℝ, (∀ n, r n ∈ Ioo (a n) (b n) ∧ Ioo (a n) (b n) ⊆ J) ∧
      Summable (fun n => b n - a n) ∧ (∑' n, (b n - a n)) < ε := by
  let d (n : ℕ) := min (min (r n) (1 - r n)) (ε / 8 * (1 / 2 : ℝ) ^ n)
  have hd (n) : 0 < d n := lt_min (lt_min (hr n).1 (sub_pos.mpr (hr n).2)) (by positivity)
  let a n := r n - d n
  let b n := r n + d n
  have hlen (n) : b n - a n ≤ ε / 4 * (1 / 2 : ℝ) ^ n := by
    have h := min_le_right (min (r n) (1 - r n)) (ε / 8 * (1 / 2 : ℝ) ^ n)
    change r n + d n - (r n - d n) ≤ _
    change d n ≤ _ at h
    linarith
  have hs := summable_geometric_two.mul_left (ε / 4)
  have ha : Summable (fun n => b n - a n) := Summable.of_nonneg_of_le
    (fun n => by dsimp [a, b]; linarith [hd n]) hlen hs
  refine ⟨a, b, fun n => ?_, ha, ?_⟩
  · have h := min_le_left (min (r n) (1 - r n)) (ε / 8 * (1 / 2 : ℝ) ^ n)
    have h₁ : d n ≤ r n := h.trans (min_le_left ..)
    have h₂ : d n ≤ 1 - r n := h.trans (min_le_right ..)
    exact ⟨⟨by dsimp [a]; linarith [hd n], by dsimp [b]; linarith [hd n]⟩,
      Ioo_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith)⟩
  · have H := ha.tsum_le_tsum hlen hs
    rw [tsum_mul_left, tsum_geometric_two] at H
    linarith

/-- **Boundary of a small open cover of the rationals in the unit interval.**
Suppose the open intervals $(a_n,b_n)\subseteq(0,1)$ have positive lengths with convergent sum
less than $1/2$, and their union $U$ contains every rational in $(0,1)$. Then $U$ is open,
its closure is $[0,1]$, and its boundary is $[0,1]\setminus U$ with positive Lebesgue measure.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.4(b)–(c), p. 127, with Proposition 10.5.1, p. 123, for the Jordan boundary
criterion. The formulation only requiring the union to cover the rationals is derived here. -/
theorem frontier_of_small_rational_cover (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (hsub : ∀ n, Ioo (a n) (b n) ⊆ J) (hs : Summable (fun n => b n - a n))
    (hlen : (∑' n, (b n - a n)) < 1 / 2) (hq : J ∩ Rats ⊆ ⋃ n, Ioo (a n) (b n)) :
    let U := ⋃ n, Ioo (a n) (b n)
    IsOpen U ∧ closure U = Icc 0 1 ∧ frontier U = Icc 0 1 \ U ∧ 0 < volume (frontier U) := by
  let U := ⋃ n, Ioo (a n) (b n)
  have hop : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hu : U ⊆ J := iUnion_subset hsub
  have hc : closure U = Icc 0 1 := by
    have H := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (t := J) isOpen_Ioo
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact Subset.antisymm (closure_mono hu)
      (closure_minimal (H.trans (closure_mono hq)) isClosed_closure)
  have hv : volume U < 1 := by
    have H := measure_iUnion_le (μ := volume) (fun n => Ioo (a n) (b n))
    simp only [Real.volume_Ioo] at H
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (sub_pos.mpr (hab n)).le) hs] at H
    apply H.trans_lt
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith
  have hfr := hop.frontier_eq.trans (congrArg (· \ U) hc)
  refine ⟨hop, hc, hfr, ?_⟩
  rw [hfr, measure_sdiff (hu.trans Ioo_subset_Icc_self) hop.measurableSet.nullMeasurableSet
    (hv.trans_le (by simp)).ne, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact tsub_pos_of_lt hv

private abbrev raised (U : Set ℝ) := U ×ˢ Ioo (0 : ℝ) 2 ∪ J ×ˢ Ioo (1 : ℝ) 2

/-- **Joining vertical strips in a connected open set with positive boundary area.**
Let $U\subseteq(0,1)$ be open with boundary of positive Lebesgue
measure. Then $W=(U\times(0,2))\cup((0,1)\times(1,2))$ is a bounded, connected open subset
of the plane whose boundary has positive planar Lebesgue measure.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.4(d), p. 127. The generalization from the rational cover in that exercise
to every open subset of the unit interval with boundary of positive measure is derived here. -/
theorem connected_strips_positive_frontier {U : Set ℝ} (ho : IsOpen U) (hU : U ⊆ J)
    (hpos : 0 < volume (frontier U)) :
    let W := U ×ˢ Ioo (0 : ℝ) 2 ∪ J ×ˢ Ioo (1 : ℝ) 2
    IsOpen W ∧ Bornology.IsBounded W ∧ IsConnected W ∧ 0 < volume (frontier W) := by
  let A := J ×ˢ Ioo (1 : ℝ) 2
  have hA : IsPreconnected A := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hpin : ((1 / 2, 3 / 2) : ℝ × ℝ) ∈ A := by norm_num [A]
  have hop : IsOpen (raised U) := (ho.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  have ht : Ioo (1 : ℝ) 2 ⊆ Ioo 0 2 := Ioo_subset_Ioo zero_le_one le_rfl
  have hb : Bornology.IsBounded (raised U) := ((isBounded_Ioo (0 : ℝ) 1).prod
    (isBounded_Ioo 0 2)).subset (union_subset (prod_mono hU Subset.rfl) (prod_mono Subset.rfl ht))
  refine ⟨hop, hb, ⟨⟨_, Or.inr hpin⟩, isPreconnected_of_forall ((1 / 2, 3 / 2) : ℝ × ℝ) ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ (hp | hp)
    · let V := ({x} : Set ℝ) ×ˢ Ioo (0 : ℝ) 2
      have hV : IsPreconnected V := isPreconnected_singleton.prod isPreconnected_Ioo
      have hVU : V ⊆ U ×ˢ Ioo (0 : ℝ) 2 := prod_mono (singleton_subset_iff.mpr hp.1) Subset.rfl
      refine ⟨A ∪ V, union_subset subset_union_right (hVU.trans subset_union_left), Or.inl hpin,
        Or.inr ⟨rfl, hp.2⟩, hA.union (x, 3 / 2) ⟨hU hp.1, by norm_num⟩ ⟨rfl, by norm_num⟩ hV⟩
    · exact ⟨A, subset_union_right, hpin, hp, hA⟩
  · have hf : frontier U ×ˢ J ⊆ frontier (raised U) := by
      rw [hop.frontier_eq, ho.frontier_eq]
      rintro ⟨x, y⟩ ⟨⟨hx, hnx⟩, hy⟩
      constructor
      · apply closure_mono (s := U ×ˢ Ioo (0 : ℝ) 2) subset_union_left
        rw [closure_prod_eq]; exact ⟨hx, subset_closure ⟨hy.1, hy.2.trans (by norm_num)⟩⟩
      · rintro (h | h)
        · exact hnx h.1
        · exact hy.2.not_gt h.2.1
    have H := measure_mono (μ := volume) hf
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo] at H
    norm_num at H
    exact hpos.trans_le H

/-- **Existence of a bounded connected open planar set that is not Jordan measurable.**
There is a bounded connected open set in $\mathbb R^2$ whose boundary has positive Lebesgue
measure, so it fails the null-boundary condition for Jordan measurability.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.4(a)–(d), p. 127, using the boundary criterion of Proposition 10.5.1,
p. 123. Non-nullity is expressed here using Lebesgue measure. -/
theorem exists_bounded_connected_open_positive_frontier :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Bornology.IsBounded W ∧ IsConnected W ∧
      0 < volume (frontier W) := by
  have hq : (J ∩ Rats).Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
  have hn : (J ∩ Rats).Nonempty := ⟨1 / 2, by norm_num, (1 / 2 : ℚ), by norm_num⟩
  obtain ⟨r, hr⟩ := hq.exists_eq_range hn
  have hR (n) : r n ∈ J ∩ Rats := hr.symm ▸ mem_range_self n
  obtain ⟨a, b, hab, hs, hlen⟩ := exists_short_intervals r (fun n => (hR n).1)
    (ε := 1 / 2) (by norm_num)
  let U := ⋃ n, Ioo (a n) (b n)
  have hsub : U ⊆ J := iUnion_subset (fun n => (hab n).2)
  have hcov : J ∩ Rats ⊆ U := by
    rw [hr]; rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, (hab n).1⟩
  obtain ⟨ho, -, -, hp⟩ := frontier_of_small_rational_cover a b
    (fun n => (hab n).1.1.trans (hab n).1.2) (fun n => (hab n).2) hs hlen hcov
  exact ⟨raised U, connected_strips_positive_frontier ho hsub hp⟩

end OpenPositiveBoundary
