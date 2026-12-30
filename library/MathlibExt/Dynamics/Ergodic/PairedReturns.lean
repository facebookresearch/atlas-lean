/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.Dynamics.Ergodic.OppositeShift

/-!
# Paired returns from a prescribed orbit

At a point `x` approached by arbitrarily late iterates of `s`, the points `y` whose orbits
must then enter a fixed exceptional set form a small row. The opposite-shift estimate bounds
the diagonal of this relation, leaving a point whose own returns avoid the exceptional set.
-/

open MeasureTheory Set Filter Topology TopologicalSpace

namespace MathlibExt.Dynamics.Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem small_missed_block {T : X → X} (hT : Ergodic T μ)
    {E : Set X} (hE : MeasurableSet E) (hp : 0 < μ.real E) :
    ∃ L : ℕ, 2 * μ.real (⋂ j ≤ L, T^[j] ⁻¹' Eᶜ) < μ.real E := by
  let Z (L : ℕ) := ⋂ j ≤ L, T^[j] ⁻¹' Eᶜ
  have hm (L) : MeasurableSet (Z L) := .iInter fun j => .iInter fun _ =>
    hE.compl.preimage (hT.toMeasurePreserving.iterate j).measurable
  have ha : Antitone Z := fun _ _ h _ hx => mem_iInter₂.2 fun j hj =>
    mem_iInter₂.1 hx j (hj.trans h)
  have hzero : μ (⋂ n, Z n) = 0 := by
    have hg : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T (E.indicator 1) n x) atTop
        (𝓝 (μ.real E)) := by
      rw [← integral_indicator_one hE]
      exact BirkhoffWanted.birkhoff_pointwise_ergodic hT ((integrable_const _).indicator hE)
    apply measure_mono_null _ (ae_iff.1 hg)
    intro x hx h
    have he (j : ℕ) : T^[j] x ∉ E := mem_iInter₂.1 (mem_iInter.1 hx j) j le_rfl
    obtain ⟨n, hn⟩ := (h.eventually_const_lt hp).exists
    simp [birkhoffAverage, birkhoffSum, indicator_of_notMem, he] at hn
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [hzero] at hl
  obtain ⟨L, hL⟩ := (hl.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hp))).exists
  exact ⟨L, (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).1 (ENNReal.toReal_lt_of_lt_ofReal hL)⟩

variable [TopologicalSpace X] {T : X ≃ₜ X} {s : X} {Z : Set X}

omit [MeasurableSpace X] in
private def forced (T : X ≃ₜ X) (s : X) (Z : Set X) (x y : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, T^[n] s ∈ U → T^[n] y ∈ Z

omit [MeasurableSpace X] in
private theorem forced_shift (x y : X) : forced T s Z (T x) y ↔ forced T s Z x (T y) := by
  constructor
  · rintro ⟨U, hu, hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    refine ⟨T ⁻¹' U, T.continuous.continuousAt.preimage_mem_nhds hu,
      eventually_atTop.2 ⟨N, fun n h hmem => ?_⟩⟩
    rw [← Function.iterate_succ_apply]
    apply hN (n + 1) (by omega)
    rwa [Function.iterate_succ_apply']
  · rintro ⟨U, hu, hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    refine ⟨T '' U, T.isOpenMap.image_mem_nhds hu, eventually_atTop.2 ⟨N + 1, ?_⟩⟩
    rintro (_ | n) h hmem
    · omega
    rw [Function.iterate_succ_apply'] at hmem
    rw [Function.iterate_succ_apply]
    exact hN n (by omega) (T.injective.mem_set_image.mp hmem)

variable [SecondCountableTopology X] [BorelSpace X]

omit [BorelSpace X] in
private theorem forced_row_le (hT : MeasurePreserving T μ μ) (hZ : MeasurableSet Z)
    {x : X} (hx : MapClusterPt x atTop (fun n => T^[n] s)) :
    μ.real {y | forced T s Z x y} ≤ μ.real Z := by
  obtain ⟨f, hf, ht⟩ := hx.tendsto_subseq
  let S (j : ℕ) := ⋂ k ≥ j, T^[f k] ⁻¹' Z
  have hm : Monotone S := fun _ _ h _ hy => mem_iInter₂.2 fun k hk =>
    mem_iInter₂.1 hy k (h.trans hk)
  have hsub : {y | forced T s Z x y} ⊆ ⋃ j, S j := by
    rintro y ⟨U, hu, hn⟩
    have hy : ∀ᶠ k in atTop, T^[f k] y ∈ Z :=
      (ht.eventually_mem hu).mp (hf.tendsto_atTop.eventually hn)
    obtain ⟨j, hj⟩ := eventually_atTop.1 hy
    exact mem_iUnion.2 ⟨j, mem_iInter₂.2 hj⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun j => ?_
  rw [← (hT.iterate (f j)).measure_preimage hZ.nullMeasurableSet]
  exact measure_mono fun _ hy => mem_iInter₂.1 hy j le_rfl

private theorem forced_diagonal_le (hT : Ergodic T μ) (hZ : MeasurableSet Z)
    (hs : ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n => T^[n] s)) :
    μ.real {x | forced T s Z x x} ≤ 2 * μ.real Z := by
  have := (countable_countableBasis X).to_subtype
  let U (i : countableBasis X × ℕ) : Set X := i.1
  let B (i : countableBasis X × ℕ) := ⋂ n ≥ i.2, ⋂ (_ : T^[n] s ∈ U i), T^[n] ⁻¹' Z
  refine measureReal_diagonal_le_two_mul (R := forced T s Z) hT U B
    (fun i => (isOpen_of_mem_countableBasis i.1.property).measurableSet) ?_ ?_
    forced_shift (hs.mono fun _ hx => forced_row_le hT.toMeasurePreserving hZ hx)
  · exact fun _ => .iInter fun n => .iInter fun _ => .iInter fun _ =>
      hZ.preimage (hT.toMeasurePreserving.iterate n).measurable
  intro x y
  constructor
  · rintro ⟨V, hv, hn⟩
    obtain ⟨W, hw, hx, hsub⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 hv
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    exact ⟨(⟨W, hw⟩, N), hx, mem_iInter₂.2 fun n hn =>
      mem_iInter.2 fun h => hN n hn (hsub h)⟩
  · rintro ⟨i, hx, hy⟩
    exact ⟨U i, (isOpen_of_mem_countableBasis i.1.property).mem_nhds hx,
      eventually_atTop.2 ⟨i.2, fun n hn h => mem_iInter.1 (mem_iInter₂.1 hy n hn) h⟩⟩

/-- **Paired returns.** Let a homeomorphism of a second-countable space preserve an ergodic
Borel probability. If almost every point is a cluster point of the forward orbit of `s`, any
measurable set `E` of positive measure contains a point `y` with a fixed nonnegative offset `t`
such that every neighborhood of `y` contains arbitrarily late iterates `T^[n] s` for which
`T^[n + t] y` belongs to `E`. -/
public theorem exists_paired_returns (hT : Ergodic T μ)
    (hs : ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n => T^[n] s))
    {E : Set X} (hE : MeasurableSet E) (hp : 0 < μ.real E) :
    ∃ y ∈ E, ∃ t : ℕ, ∀ U ∈ 𝓝 y, ∃ᶠ n in atTop, T^[n] s ∈ U ∧ T^[n + t] y ∈ E := by
  obtain ⟨L, hL⟩ := small_missed_block hT hE hp
  let Z := ⋂ j ≤ L, T^[j] ⁻¹' Eᶜ
  have hm : MeasurableSet Z := .iInter fun j => .iInter fun _ =>
    hE.compl.preimage (hT.toMeasurePreserving.iterate j).measurable
  by_contra! h
  refine hL.not_ge ((measureReal_mono ?_).trans (forced_diagonal_le hT hm hs))
  intro y hy
  choose U hu hn using h y hy
  have hv : (⋂ i ≤ L, U i) ∈ 𝓝 y :=
    (biInter_mem (finite_Iic L)).2 fun i _ => hu i
  refine ⟨_, hv, ?_⟩
  have ha := (eventually_all_finite (finite_Iic L)).2 fun i _ => hn i
  filter_upwards [ha] with n h' hmem
  refine mem_iInter₂.2 fun i hi => ?_
  change T^[i] (T^[n] y) ∉ E
  rw [← Function.iterate_add_apply, add_comm i n]
  exact h' i hi (mem_iInter₂.1 hmem i hi)

end MathlibExt.Dynamics.Ergodic
