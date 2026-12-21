/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
public import Mathlib.Analysis.Asymptotics.Theta
-- Reuse the planar rational-grid lower bound, stated on pairs of indexed coordinates.
import all MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Quadratic growth for open planar patterns

We transfer the rational-grid lower bound to the planar product using the area-preserving
map from two indexed coordinates to an ordered pair. The upper bound is the area of the
containing square. See [Geneson, Theorem 4.5, p. 17](https://math.colgate.edu/~integers/y1/y1.pdf#page=17).
-/

namespace MetaMathlibExt

open Set MeasureTheory

private abbrev pairMap : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow

private lemma indexed_contains {S : Set (Fin 2 → ℝ)} {P : Set (ℝ × ℝ)}
    (h : PointSetContainsPattern (pairMap.symm ⁻¹' S) P) :
    ContainsPatternD S (rationalPattern 0 P) := by
  obtain ⟨fx, fy, hx, hy, hmap⟩ := h
  refine ⟨![fx, fy], ?_, ?_⟩
  · intro i p hp q hq hlt
    fin_cases i
    · exact hx _ hp.1 _ hq.1 hlt
    · exact hy _ hp.1 _ hq.1 hlt
  · intro p hp
    have hm : pairMap.symm (fx (p 0), fy (p 1)) ∈ S := hmap _ hp.1
    convert hm using 1
    funext i; fin_cases i <;> rfl

private lemma indexed_le_planar (n : ℝ) (P : Set (ℝ × ℝ)) :
    opxD 2 n (rationalPattern 0 P) ≤ opx n P := by
  apply (opxD_le_iff (opx_nonneg ..)).2
  intro S hS hSn hfree
  let T := pairMap.symm ⁻¹' S
  have hopen : IsOpen T := hS.preimage pairMap.symm.continuous
  have hbox : T ⊆ Icc 0 n ×ˢ Icc 0 n := by
    intro p hp
    obtain ⟨lo, hi⟩ := hSn hp
    exact ⟨⟨lo 0, hi 0⟩, ⟨lo 1, hi 1⟩⟩
  have harea : volume.real T = volume.real S :=
    (volume_preserving_finTwoArrow ℝ).symm.measureReal_preimage hS.measurableSet.nullMeasurableSet
  rw [← harea]
  exact (opx_le_iff (opx_nonneg ..)).1 le_rfl hopen hbox (fun h ↦ hfree (indexed_contains h))

/-- **Open patterns have quadratic continuous Turán number.** For every nonempty open set
$P \subseteq \mathbb{R}^2$, $\operatorname{opx}(n, P) = \Theta(n^2)$ as the real number $n$ tends
to infinity.

The paper does not assume that $P$ is nonempty. The assumption is needed, since
$\operatorname{opx}(n, \emptyset) = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.5
(`integers-2024-A1-thm-4-5`). -/
public theorem opx_open_isTheta {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hne : P.Nonempty) :
    (fun n : ℝ => opx n P) =Θ[Filter.atTop] (fun n : ℝ => n ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound (8 * Real.exp 4) ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with n hn
    simp only [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (sq_nonneg n), one_mul]
    apply (opx_le_iff (sq_nonneg _)).2
    intro S _ hs _
    calc
      volume.real S ≤ volume.real (Icc 0 n ×ˢ Icc 0 n) :=
        measureReal_mono hs (isCompact_Icc.prod isCompact_Icc).measure_ne_top
      _ = n ^ 2 := by
        rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
        simp [Real.volume_Icc, hn, pow_two]
  · filter_upwards [planar_lower hP hne] with n h
    rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (sq_nonneg _)]
    have hb := h.trans (indexed_le_planar n P)
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < 8 * Real.exp 4 by positivity)).mp hb

end MetaMathlibExt
