/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Increments

/-!
# A maximal estimate for one time cell

On disjoint first-crossing events, control the increment remaining up to the right endpoint
by its conditional second moment. A fourth moment at the endpoint then controls the entire
cell. The finite-time bound extends to all times by right continuity.
-/

open MeasureTheory Filter Set Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ+} {w σ ρ : ℝ}
    (e : Evolution m n w σ ρ P) (Y : Configuration m n → ℝ) {s t u ε C : ℝ}

private def hit (s ε u : ℝ) := {ω | ε < |Y (e.X u ω) - Y (e.X s ω)|}

private lemma hit_meas (hsu : s ≤ u) (hut : u ≤ t) : MeasurableSet[e.past t] (hit e Y s ε u) := by
  have hm (v : ℝ) (hv : v ≤ t) : Measurable[e.past t] (fun ω => Y (e.X v ω)) :=
    (measurable_of_countable Y).comp ((e.adapted v).mono (e.past.mono hv) le_rfl)
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hm u hut).sub (hm s (hsu.trans hut))))

private lemma hit_dense (hst : s ≤ t) :
    {ω | ∃ u ∈ Icc s t, ε < |Y (e.X u ω) - Y (e.X s ω)|} =
      ⋃ q : ℚ, hit e Y s ε (min t (max s (q : ℝ))) := by
  ext ω
  simp only [hit, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hsu, hut⟩, hu⟩
    have hc : ContinuousWithinAt (fun v => |Y (e.X v ω) - Y (e.X s ω)|) (Ioi u) u :=
      ((e.rc ω).continuous_comp (g := fun x => |Y x - Y (e.X s ω)|)
        continuous_of_discreteTopology) u
    obtain ⟨v, huv, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc (Ioi_mem_nhds hu))
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show u < v from huv)
    refine ⟨q, ?_⟩
    rw [max_eq_right (hsu.trans hq.le)]
    rcases hut.eq_or_lt with rfl | hlt
    · rwa [min_eq_left hq.le]
    exact h ⟨lt_min hlt hq, (min_le_right _ _).trans_lt hq'⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩, hq⟩

variable [IsProbabilityMeasure P]

private lemma integrable_diff (s t : ℝ) (a : ℕ) :
    Integrable (fun ω => (Y (e.X t ω) - Y (e.X s ω)) ^ a) P := by
  let F := fun p : Configuration m n × Configuration m n => (Y p.1 - Y p.2) ^ a
  obtain ⟨K, hK⟩ := (Set.finite_range (fun x => ‖F x‖)).bddAbove
  have hm := (measurable_of_countable F).comp ((e.measurable_at t).prodMk (e.measurable_at s))
  exact Integrable.of_bound hm.aestronglyMeasurable K
    (Eventually.of_forall fun ω => hK (mem_range_self (e.X t ω, e.X s ω)))

private lemma cross_ineq {x y z ε : ℝ} (hε : 0 < ε) (h : ε < |y - x|) :
    ε ^ 4 ≤ 16 * (z - x) ^ 4 + 4 * ε ^ 2 * (z - y) ^ 2 := by
  rcases le_or_gt ε (2 * |z - x|) with hx | hx
  · have hh := pow_le_pow_left₀ hε.le hx 4
    rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (z - x) ^ 4)] at hh
    linarith [show 0 ≤ 4 * ε ^ 2 * (z - y) ^ 2 by positivity]
  · have hy : ε ≤ 2 * |z - y| := by
      have ha := abs_sub_le y z x
      rw [abs_sub_comm y z] at ha
      linarith
    have hh := pow_le_pow_left₀ hε.le hy 2
    rw [mul_pow, sq_abs] at hh
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε), show 0 ≤ (z - x) ^ 4 by positivity]

variable (hC : 0 ≤ C)
    (h : ∀ x y, accelerated w σ ρ (fun z => (Y z - Y y) ^ 2) x ≤ C ∧
      accelerated w σ ρ (fun z => (Y z - Y y) ^ 4) x ≤ C * ((Y x - Y y) ^ 2 + ((m : ℝ)⁻¹) ^ 2))
    (hs : 0 ≤ s) (hε : 0 < ε) (hsmall : 8 * C * (t - s) ≤ ε ^ 2)

include hC h hs hε hsmall in
private lemma crossed (hu : u ∈ Icc s t) {B : Set Ω} (hm : MeasurableSet[e.past u] B)
    (hb : B ⊆ hit e Y s ε u) :
    ε ^ 4 * P.real B ≤ 32 * ∫ ω in B, (Y (e.X t ω) - Y (e.X s ω)) ^ 4 ∂P := by
  have hi := ((integrable_diff e Y s t 4).const_mul 16).integrableOn (s := B)
  have hj := ((integrable_diff e Y u t 2).const_mul (4 * ε ^ 2)).integrableOn (s := B)
  have he := setIntegral_mono_on (integrable_const (ε ^ 4)) (hi.fun_add hj)
    (show MeasurableSet B from e.past.le _ _ hm)
    (fun ω hω => cross_ineq (z := Y (e.X t ω)) hε (hb hω))
  rw [setIntegral_const, smul_eq_mul, integral_add hi hj, integral_const_mul,
    integral_const_mul] at he
  have hrem := (e.increment_bounds Y hC h (hs.trans hu.1) hu.2 hm).1
  have hl : 8 * C * (t - u) ≤ ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hu.1) (by positivity)).trans hsmall
  linarith only [he, mul_le_mul_of_nonneg_left hrem (sq_nonneg ε),
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ε ^ 2 * P.real B)]

include hC h hs hε hsmall in
private lemma finite_cross (L : Finset ℝ) (hL : ∀ u ∈ L, u ∈ Icc s t) :
    ε ^ 4 * P.real (⋃ u ∈ L, hit e Y s ε u) ≤
      32 * ∫ ω in ⋃ u ∈ L, hit e Y s ε u, (Y (e.X t ω) - Y (e.X s ω)) ^ 4 ∂P := by
  induction L using Finset.induction_on_max with
  | empty => simp
  | insert u L hu ih =>
    have ht := hL u (Finset.mem_insert_self _ _)
    have hL' (v) (hv : v ∈ L) := hL v (Finset.mem_insert_of_mem hv)
    let B := ⋃ v ∈ L, hit e Y s ε v
    have hB : MeasurableSet[e.past u] B := MeasurableSet.biUnion L.countable_toSet
      (fun v hv => hit_meas e Y (hL' v hv).1 (hu v hv).le)
    have hB' : MeasurableSet B := e.past.le _ _ hB
    have hc := crossed e Y hC h hs hε hsmall ht
      ((hit_meas e Y (ε := ε) ht.1 le_rfl).diff hB) sdiff_subset
    have hi := integrable_diff e Y s t 4
    rw [Finset.set_biUnion_insert, ← sdiff_union_self,
      measureReal_union disjoint_sdiff_left hB' (measure_ne_top P _) (measure_ne_top P B),
      setIntegral_union disjoint_sdiff_left hB' hi.integrableOn hi.integrableOn, mul_add, mul_add]
    exact add_le_add hc (ih hL')

include hC h hs hε hsmall in
/-- On a cell `[s,t]` with `0 ≤ s ≤ t`, `ε > 0` and `8 C (t-s) ≤ ε²`, for a probability
law and nonnegative `C` bounding the centered generators as in `Evolution.increment_bounds`,
the chance of exceeding `ε` from the left endpoint at any time is bounded by
`32 C (C (t-s) + m⁻²) (t-s) / ε⁴`. -/
public theorem Evolution.maximal (hst : s ≤ t) :
    P.real {ω | ∃ u ∈ Icc s t, ε < |Y (e.X u ω) - Y (e.X s ω)|} ≤
      32 * C * (C * (t - s) + ((m : ℝ)⁻¹) ^ 2) * (t - s) / ε ^ 4 := by
  classical
  let r := fun q : ℚ => min t (max s (q : ℝ))
  let S := fun l : Finset ℚ => ⋃ u ∈ l.image r, hit e Y s ε u
  have hmono : Monotone S := by
    intro a b hab ω hω
    simp only [S, mem_iUnion] at hω ⊢
    obtain ⟨u, hu, hω⟩ := hω
    exact ⟨u, Finset.image_mono r hab hu, hω⟩
  have heq : (⋃ l, S l) = ⋃ q : ℚ, hit e Y s ε (r q) := by
    ext ω
    simp only [S, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨l, u, ⟨q, _, rfl⟩, hu⟩
      exact ⟨q, hu⟩
    · rintro ⟨q, hq⟩
      exact ⟨{q}, r q, ⟨q, by simp, rfl⟩, hq⟩
  rw [hit_dense e Y hst, ← heq]
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ l, S l))).comp
    (tendsto_measure_iUnion_atTop hmono)
  refine le_of_tendsto hlim (Eventually.of_forall fun l => ?_)
  change P.real (S l) ≤ _
  rw [le_div_iff₀ (by positivity : 0 < ε ^ 4), mul_comm (P.real _)]
  have hl : ∀ u ∈ l.image r, u ∈ Icc s t := by
    intro u hu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩
  refine (finite_cross e Y hC h hs hε hsmall _ hl).trans ?_
  have hend := (e.increment_bounds Y hC h hs hst MeasurableSet.univ).2
  rw [setIntegral_univ, probReal_univ, mul_one] at hend
  have hi := setIntegral_le_integral (s := S l) (integrable_diff e Y s t 4)
    (Eventually.of_forall fun _ => by dsimp; positivity)
  exact (mul_le_mul_of_nonneg_left (hi.trans hend) (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring)

end Domains.Biology.PopulationGenetics.TwoScaleSelection
