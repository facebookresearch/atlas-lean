/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Finite covers of compact null sets

Choose a small open neighbourhood of the set and pack disjoint small balls in it. Balls with
three times that radius cover the set, and dilation controls the total cost.
-/

public section

open Set Metric MeasureTheory Module

namespace CompactNullCover

private theorem thin_centers {X : Type*} [PseudoMetricSpace X] (T : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset X, P ⊆ T ∧ (↑P : Set X).PairwiseDisjoint (fun p => ball p r) ∧
      ∀ t ∈ T, ∃ p ∈ P, dist t p < 2 * r := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨P, hPT, hdis, hcov⟩ := ih
    by_cases near : ∃ p ∈ P, dist a p < 2 * r
    · exact ⟨P, hPT.trans (Finset.subset_insert ..), hdis, fun t ht =>
        (Finset.mem_insert.mp ht).elim (fun e => e ▸ near) (hcov t)⟩
    · refine ⟨insert a P, Finset.insert_subset_insert _ hPT, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hdis, fun p hp _ => ball_disjoint_ball ?_⟩
        have hdist : 2 * r ≤ dist a p := le_of_not_gt (fun h => near ⟨p, hp, h⟩)
        linarith
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨t, Finset.mem_insert_self .., by simpa using (by linarith : 0 < 2 * r)⟩
        · obtain ⟨p, hp, htp⟩ := hcov t ht
          exact ⟨p, Finset.mem_insert_of_mem hp, htp⟩

/-- **Small total volume of a finite ball cover.** Let $E$ be a finite-dimensional real normed
space with its Borel measurable sets and let $\mu$ be an additive Haar measure on $E$. If $K$ is
compact and $\mu(K)=0$, then for every $\varepsilon,\delta>0$ there are a radius $0<r<\delta$
and a finite subset $P\subseteq K$ such that the open balls $B(p,r)$ for $p\in P$ cover $K$ and
the sum of their measures is less than $\varepsilon$. The centres may form the empty family when
$K$ is empty.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Proposition
10.3.7, p. 112. The common radius, centres in the set, and finite-dimensional Haar version are
derived here; the source uses Euclidean balls of possibly different radii. -/
theorem exists_ball_cover_sum_measure_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) (hnull : μ K = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (r : ℝ) (P : Finset E), 0 < r ∧ r < δ ∧ ↑P ⊆ K ∧ K ⊆ ⋃ p ∈ P, ball p r ∧
      ∑ p ∈ P, μ.real (ball p r) < ε := by
  classical
  let C : ℝ := 3 ^ finrank ℝ E
  have hC : 0 < C := by positivity
  have hε' := div_pos hε hC
  obtain ⟨O, hKO, ho, hO⟩ := hK.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (ε / C))
    (by rw [hnull]; exact ENNReal.ofReal_pos.mpr hε')
  have hOfin := hO.trans_le le_top
  have hcost : μ.real O < ε / C := by
    simpa [measureReal_def, ENNReal.toReal_ofReal hε'.le] using
      (ENNReal.toReal_lt_toReal (ne_top_of_lt hOfin) ENNReal.ofReal_ne_top).2 hO
  obtain ⟨η, hη, hinO⟩ := hK.exists_thickening_subset_open ho hKO
  let r := min η δ / 4
  have hr : 0 < r := div_pos (lt_min hη hδ) (by norm_num)
  have hηr : r ≤ η := by dsimp [r]; linarith [min_le_left η δ]
  have hδr : 3 * r < δ := by dsimp [r]; linarith [min_le_right η δ]
  obtain ⟨T, hTK, hTf, hKT⟩ := hK.finite_cover_balls hr
  obtain ⟨P, hPT, hd, hP⟩ := thin_centers hTf.toFinset hr
  have hPK : ↑P ⊆ K := fun x hx => hTK (hTf.mem_toFinset.mp (hPT hx))
  refine ⟨3 * r, P, by positivity, hδr, hPK, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hKT hx)
    obtain ⟨p, hp, htp⟩ := hP t (hTf.mem_toFinset.mpr ht)
    exact mem_iUnion₂.mpr ⟨p, hp, (dist_triangle x t p).trans_lt (by linarith [mem_ball.mp hxt])⟩
  · have hin : (⋃ p ∈ P, ball p r) ⊆ O := by
      refine iUnion₂_subset fun p hp => ?_
      exact (ball_subset_ball hηr).trans ((ball_subset_thickening (hPK hp) η).trans hinO)
    have hs : ∑ p ∈ P, μ.real (ball p r) ≤ μ.real O := by
      rw [← measureReal_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)
        (fun _ _ => measure_ball_lt_top.ne)]
      exact measureReal_mono hin hOfin.ne
    have hm (p : E) : μ.real (ball p (3 * r)) = C * μ.real (ball p r) := by
      rw [measureReal_def, Measure.addHaar_ball_mul_of_pos μ p (by norm_num : (0 : ℝ) < 3),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, Measure.addHaar_real_ball_center μ p]
      rfl
    simp_rw [hm]
    rw [← Finset.mul_sum]
    exact (lt_div_iff₀ hC).mp (hs.trans_lt hcost) |> fun h => by simpa [mul_comm] using h

/-- **Finite Euclidean ball cover with small radius sum.** If $K\subseteq\mathbb R^n$ is compact
and Lebesgue null, then for all $\varepsilon,\delta>0$ it is covered by finitely many open
Euclidean balls with a common radius $0<r<\delta$ and centres in $K$, with $N r^n<\varepsilon$
for $N$ the number of centres. The empty family is allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Proposition
10.3.7, p. 112. The source allows different radii and does not require centres in $K$; the
uniform centred form is derived here. -/
theorem exists_euclidean_ball_cover_card_mul_pow_lt {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hnull : volume K = 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (r : ℝ) (P : Finset (EuclideanSpace ℝ (Fin n))), 0 < r ∧ r < δ ∧ ↑P ⊆ K ∧
      K ⊆ ⋃ p ∈ P, ball p r ∧ (P.card : ℝ) * r ^ n < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  let C := volume.real (ball (0 : E) 1)
  have hC : 0 < C := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  obtain ⟨r, P, hr, hδr, hp, hc, hsum⟩ := exists_ball_cover_sum_measure_lt volume hK hnull
    (mul_pos hε hC) hδ
  refine ⟨r, P, hr, hδr, hp, hc, ?_⟩
  have hm (p : E) : volume.real (ball p r) = r ^ n * C := by
    simp [C, E, measureReal_def, Measure.addHaar_ball_of_pos volume p hr,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
  simp_rw [hm] at hsum
  simpa [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_lt_mul_iff_left₀ hC] using hsum

/-- **Small open cube cover of a compact null set.** Let $K$ be compact and Lebesgue null in
$n$ real coordinates. For any $\varepsilon,\delta>0$, one can choose $0<r<\delta$ and a finite
set of centres $P\subseteq K$ such that the open cubes $\prod_i(p_i-r,p_i+r)$ cover $K$ and
$|P|(2r)^n<\varepsilon$. The latter quantity is the sum of the volumes of these cubes, not the
volume of their union. The empty family is allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Proposition
10.3.7, p. 112. This common-side cube version is derived here; the source supplies finite open
rectangle covers of small total volume. -/
theorem exists_cube_cover_card_mul_pow_lt {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hnull : volume K = 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (r : ℝ) (P : Finset (Fin n → ℝ)), 0 < r ∧ r < δ ∧ ↑P ⊆ K ∧
      K ⊆ ⋃ p ∈ P, univ.pi (fun i => Ioo (p i - r) (p i + r)) ∧
      (P.card : ℝ) * (2 * r) ^ n < ε := by
  obtain ⟨r, P, hr, hδr, hp, hc, hsum⟩ := exists_ball_cover_sum_measure_lt volume hK hnull hε hδ
  refine ⟨r, P, hr, hδr, hp, ?_, ?_⟩
  · simpa only [ball_pi _ hr, Real.ball_eq_Ioo] using hc
  · simpa [measureReal_def, Real.volume_pi_ball _ hr, hr.le, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2 * r) n)] using hsum

/-- **Finite rectangle and ball coverings of a compact null set.** Let $K\subseteq\mathbb R^n$
be compact and of measure zero. Given $\varepsilon>0$, there is a finite cover of $K$ by open
rectangles such that the sum of their volumes is less than $\varepsilon$. Here a rectangle is a
product of open intervals, and its volume is the product of their lengths. Given also $\delta>0$,
there is a finite cover of $K$ by open Euclidean balls with positive radii $r_j<\delta$ such that
$\sum_j r_j^n<\varepsilon$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Proposition
10.3.7, p. 112. Measure zero is expressed using Lebesgue volume. -/
theorem exists_finite_rectangle_and_ball_covers {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hnull : volume K = 0) :
    (∀ ε > 0, ∃ (k : ℕ) (l u : Fin k → Fin n → ℝ), (∀ j i, l j i < u j i) ∧
      K ⊆ ⋃ j, {x | ∀ i, x i ∈ Ioo (l j i) (u j i)} ∧
      ∑ j, ∏ i, (u j i - l j i) < ε) ∧
    (∀ ε > 0, ∀ δ > 0, ∃ (k : ℕ) (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
      (∀ j, 0 < r j ∧ r j < δ) ∧ K ⊆ ⋃ j, ball (c j) (r j) ∧ ∑ j, (r j) ^ n < ε) := by
  classical
  constructor
  · intro ε hε
    let S := WithLp.ofLp '' K
    have hS : IsCompact S := hK.image (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
    have hz : volume S = 0 := by
      rw [← (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        hS.measurableSet.nullMeasurableSet]
      simpa [S, Set.preimage_image_eq _ (WithLp.ofLp_injective 2)] using hnull
    obtain ⟨r, P, hr, _, _, hcov, hsum⟩ := exists_cube_cover_card_mul_pow_lt hS hz hε one_pos
    let e := Fintype.equivFin (↥P)
    refine ⟨Fintype.card (↥P), fun j i => (e.symm j).val i - r,
      fun j i => (e.symm j).val i + r, fun _ _ => by linarith, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hx))
      refine mem_iUnion.mpr ⟨e ⟨p, hp⟩, ?_⟩
      simpa [Set.mem_pi] using hxp
    · simpa [show ∀ a : ℝ, a + r - (a - r) = 2 * r by intro; ring] using hsum
  · intro ε hε δ hδ
    obtain ⟨r, P, hr, hrd, _, hcov, hsum⟩ :=
      exists_euclidean_ball_cover_card_mul_pow_lt hK hnull hε hδ
    let e := Fintype.equivFin (↥P)
    refine ⟨Fintype.card (↥P), fun j => (e.symm j).val, fun _ => r, fun _ => ⟨hr, hrd⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨e ⟨p, hp⟩, by simpa using hxp⟩
    · simpa using hsum

end CompactNullCover
