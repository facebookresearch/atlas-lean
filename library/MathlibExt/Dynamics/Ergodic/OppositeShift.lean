/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Dynamics.Ergodic.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A diagonal estimate for opposite shifts

If a relation transfers one iterate from either coordinate to the other, simultaneous iteration
advances its second coordinate at twice the speed. Compare two generic points with nearby
columns of the relation. Their columns stay nearby throughout the orbit.
-/

open MeasureTheory Set Filter Topology
open scoped symmDiff ENNReal

namespace MathlibExt.Dynamics.Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {R : X → X → Prop}

private theorem generic_indicator (hT : Ergodic T μ) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T (U.indicator 1) n x) atTop (𝓝 (μ.real U)) := by
  rw [← integral_indicator_one hU]
  exact BirkhoffWanted.birkhoff_pointwise_ergodic hT ((integrable_const _).indicator hU)

omit [IsProbabilityMeasure μ] in
private theorem compare_visits {D H S : Set X} {x y : X}
    (hD : Tendsto (fun n => birkhoffAverage ℝ T (D.indicator 1) n x) atTop (𝓝 (μ.real D)))
    (hH : Tendsto (fun n => birkhoffAverage ℝ T (H.indicator 1) n y) atTop (𝓝 (μ.real H)))
    (hS : Tendsto (fun n => birkhoffAverage ℝ T (S.indicator 1) n y) atTop (𝓝 (μ.real S)))
    (h : ∀ j : ℕ, T^[j] x ∈ D → T^[j] y ∈ H ∨ T^[2 * j] y ∈ S) :
    μ.real D ≤ μ.real H + 2 * μ.real S := by
  classical
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  refine le_of_tendsto_of_tendsto' hD (hH.add ((hS.comp ht).const_mul 2)) fun n => ?_
  let f (j : ℕ) : ℝ := S.indicator 1 (T^[j] y)
  have hsum : birkhoffSum T (D.indicator (1 : X → ℝ)) n x ≤
      birkhoffSum T (H.indicator 1) n y + birkhoffSum T (S.indicator 1) (2 * n) y := by
    unfold birkhoffSum
    calc
      _ ≤ ∑ j ∈ Finset.range n, (H.indicator 1 (T^[j] y) + f (2 * j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [f, indicator_apply, Pi.one_apply]
        specialize h j
        split_ifs <;> norm_num
        tauto
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        apply add_le_add le_rfl
        apply Finset.sum_le_sum_of_injOn (fun j => 2 * j)
        · exact (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)).injOn
        · rintro _ hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          simp only [Finset.mem_range] at *
          omega
        · exact fun _ _ => le_rfl
        · intro a _ _
          simp only [indicator_apply, Pi.one_apply]
          split <;> norm_num
  simp only [Function.comp_apply, birkhoffAverage, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_inv_rev]
  convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n : ℝ)⁻¹ by positivity) using 1
  ring

private theorem close_pair [IsSeparable μ] (C : X → Set X) (hC : ∀ y, MeasurableSet (C y))
    {ε : ℝ} (hε : 0 < ε) {P : X → X → Prop} (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, P x y) :
    ∃ x y, P x y ∧ μ.real (C x ∆ C y) < ε := by
  obtain ⟨A, hA, hd⟩ := exists_countable_measureDense μ
  have := hA.to_subtype
  let B (a : A) := {x | μ.real (C x ∆ a.val) < ε / 2}
  have hB : ∃ a, μ (B a) ≠ 0 := by
    by_contra! h
    have hu : (⋃ a, B a) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨a, ha, he⟩ := hd.approx _ (hC x) (measure_ne_top _ _) _ (half_pos hε)
      exact mem_iUnion.2 ⟨⟨a, ha⟩, ENNReal.toReal_lt_of_lt_ofReal he⟩
    simpa [hu] using measure_iUnion_null h
  obtain ⟨a, ha⟩ := hB
  obtain ⟨x, hx, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ha (ae_restrict_of_ae hp)
  obtain ⟨y, hy, hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ha (ae_restrict_of_ae hy)
  refine ⟨x, y, hxy, lt_of_le_of_lt (measureReal_symmDiff_le (t := a.val) _) ?_⟩
  rw [symmDiff_comm a.val, ← add_halves ε]
  exact add_lt_add hx hy

private theorem positive_defect (hT : Ergodic T μ)
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ n : ℕ, T^[n] x ∈ U \ {z | R z (T^[n] y)} →
      0 < μ.real (U \ {z | R z (T^[n] y)}) := by
  have hm : Measurable fun y => μ.real (U \ {z | R z y}) :=
    (measurable_measure_prodMk_right (μ := μ) ((hU.preimage measurable_fst).diff hR)).ennreal_toReal
  have hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ U \ {z | R z y} → 0 < μ.real (U \ {z | R z y}) := by
    apply (Measure.ae_ae_comm _).2
    · refine ae_of_all _ fun y => ?_
      by_cases h : μ (U \ {z | R z y}) = 0
      · have he : ∀ᵐ x ∂μ, x ∉ U \ {z | R z y} := by
          simpa only [ae_iff, not_not, ofPred_mem_eq] using h
        exact he.mono fun _ hx hx' => (hx hx').elim
      · exact ae_of_all _ fun _ _ => ENNReal.toReal_pos h (measure_ne_top _ _)
    · exact MeasurableSet.imp ((hU.preimage measurable_fst).diff hR)
        (measurableSet_lt measurable_const (hm.comp measurable_snd))
  simp only [ae_all_iff]
  intro n
  have hn := (hT.toMeasurePreserving.iterate n).quasiMeasurePreserving
  exact (hn.ae hp).mono fun _ hy => hn.ae hy

omit [MeasurableSpace X] in
private theorem transfer_iterate (hr : ∀ x y, R (T x) y ↔ R x (T y))
    (n : ℕ) (x y : X) : R (T^[n] x) y ↔ R x (T^[n] y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hr, ih, Function.iterate_succ_apply]

private theorem small_defects {ι : Type*} [Finite ι] (q : ι → X → ℝ)
    (hq : ∀ i, Measurable (q i)) {d : ℝ} (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∃ H : Set X, MeasurableSet H ∧ μ.real H < d ∧
      ∀ i y, 0 < q i y → q i y < ε → y ∈ H := by
  obtain ⟨u, hu, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let H (n : ℕ) := ⋃ i, q i ⁻¹' Ioo 0 (u n)
  have hm (n) : MeasurableSet (H n) := .iUnion fun i => measurableSet_Ioo.preimage (hq i)
  have ha : Antitone H := fun _ _ h => iUnion_mono fun i =>
    preimage_mono (Ioo_subset_Ioo_right (hu.antitone h))
  have he : (⋂ n, H n) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have hav : ∀ᶠ n in atTop, ∀ i, q i y ∉ Ioo 0 (u n) := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : 0 < q i y
      · exact (ht.eventually_lt_const hi).mono fun n hn h => hn.not_ge h.2.le
      · exact Eventually.of_forall fun n h => hi h.1
    obtain ⟨n, hn⟩ := hav.exists
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hy n)
    exact hn i hi
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const (ENNReal.ofReal_pos.2 hd)).exists
  exact ⟨u n, hp n, H n, hm n, ENNReal.toReal_lt_of_lt_ofReal hn,
    fun i y h h' => mem_iUnion.2 ⟨i, h, h'⟩⟩

variable [IsSeparable μ]

private theorem finite_diagonal_le {ι : Type*} [Finite ι] (hT : Ergodic T μ)
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) (hr : ∀ x y, R (T x) y ↔ R x (T y))
    {r : ℝ} (hb : ∀ᵐ x ∂μ, μ.real {y | R x y} ≤ r)
    (U B : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) (hB : ∀ i, MeasurableSet (B i))
    (hs : ∀ i, ∀ x ∈ U i, ∀ y ∈ B i, R x y) : μ.real (⋃ i, U i ∩ B i) ≤ 2 * r := by
  let D := ⋃ i, U i ∩ B i
  let C (y) := {x | R x y}
  have hC (y) : MeasurableSet (C y) := hR.preimage measurable_prodMk_right
  have hD : MeasurableSet D := .iUnion fun i => (hU i).inter (hB i)
  by_contra! h
  let q (i) (y) := μ.real (U i \ C y)
  have hq (i) : Measurable (q i) := (measurable_measure_prodMk_right (μ := μ)
    (((hU i).preimage measurable_fst).diff hR)).ennreal_toReal
  obtain ⟨ε, hε, H, hm, hsmall, hH⟩ := small_defects (μ := μ) q hq (sub_pos.2 h)
  -- The second point is generic for the row of the first, not for every row at once.
  have hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ i n, T^[n] x ∈ U i \ C (T^[n] y) → 0 < q i (T^[n] y) := by
    simp only [ae_all_iff]
    intro i
    simpa only [ae_all_iff] using positive_defect hT hR (hU i)
  have hg : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∀ i n, T^[n] x ∈ U i \ C (T^[n] y) → 0 < q i (T^[n] y)) ∧
      ¬ (∀ n, T^[n] x ∈ D → T^[n] y ∈ H ∨ R x (T^[2 * n] y)) := by
    filter_upwards [hp, hb, generic_indicator hT hD] with x hpx hx hdx
    filter_upwards [hpx, generic_indicator hT hm, generic_indicator hT
      (show MeasurableSet {y | R x y} from hR.preimage measurable_prodMk_left)] with y hpy hy hs'
    refine ⟨hpy, fun hv => ?_⟩
    linarith [compare_visits hdx hy hs' hv]
  obtain ⟨x, y, ⟨hp', hg'⟩, hxy⟩ := close_pair C hC hε hg
  apply hg'
  intro n hn
  obtain ⟨i, hi, hi'⟩ := mem_iUnion.1 hn
  by_cases he : R (T^[n] x) (T^[n] y)
  · right
    rwa [two_mul, Function.iterate_add_apply, ← transfer_iterate hr]
  left
  apply hH i _ (hp' i n ⟨hi, he⟩)
  have hc (z : X) : C (T^[n] z) = T^[n] ⁻¹' C z := by
    ext a
    exact (transfer_iterate hr n a z).symm
  have hsub : U i \ C (T^[n] y) ⊆ C (T^[n] x) ∆ C (T^[n] y) :=
    fun a ha => Or.inl ⟨hs i a ha.1 _ hi', ha.2⟩
  apply lt_of_le_of_lt (measureReal_mono hsub)
  rwa [hc, hc, ← preimage_symmDiff, (hT.toMeasurePreserving.iterate n).measureReal_preimage
    ((hC x).symmDiff (hC y)).nullMeasurableSet]

/-- **Diagonal bound for opposite shifts.** Let `T` preserve a separable probability measure
and be ergodic. If `R` is a countable union of measurable rectangles, `R (T x) y ↔ R x (T y)`,
and almost every row has measure at most `r`, the set of `x` with `R x x` has measure at most
`2 * r`. The factor two comes from counting visits at even times, not from ergodicity of `T²`. -/
public theorem measureReal_diagonal_le_two_mul {ι : Type*} [Countable ι] (hT : Ergodic T μ)
    (U B : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) (hB : ∀ i, MeasurableSet (B i))
    (hrect : ∀ x y, R x y ↔ ∃ i, x ∈ U i ∧ y ∈ B i)
    (hr : ∀ x y, R (T x) y ↔ R x (T y)) {r : ℝ} (hb : ∀ᵐ x ∂μ, μ.real {y | R x y} ≤ r) :
    μ.real {x | R x x} ≤ 2 * r := by
  classical
  have hm : MeasurableSet {p : X × X | R p.1 p.2} := by
    rw [show {p : X × X | R p.1 p.2} = ⋃ i, U i ×ˢ B i by ext; simp [hrect]]
    exact .iUnion fun i => (hU i).prod (hB i)
  let D (F : Finset ι) := ⋃ i : F, U i ∩ B i
  have hD : Monotone D := by
    intro F G h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨i, h i.property⟩, hi⟩
  have he : {x | R x x} = ⋃ F, D F := by
    ext x
    rw [mem_ofPred, hrect, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨{i}, mem_iUnion.2 ⟨⟨i, by simp⟩, hi⟩⟩
    · rintro ⟨F, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨i, hi⟩
  rw [he]
  apply le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop hD))
  intro F
  exact finite_diagonal_le hT hm hr hb (fun i : F => U i) (fun i => B i)
    (fun i => hU i) (fun i => hB i) fun i x hx y hy => (hrect x y).2 ⟨i, hx, hy⟩

end MathlibExt.Dynamics.Ergodic
