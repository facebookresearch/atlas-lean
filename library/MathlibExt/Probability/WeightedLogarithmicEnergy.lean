/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LogarithmicPotential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weighted logarithmic energy

For an admissible external field on a closed subset of the complex plane of positive
logarithmic capacity, the weighted energy of a Borel probability takes values in $(-∞, +∞]$.
If the field has finite integral against that probability, the energy splits into the
logarithmic energy and the field integral.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace WantedExt.Probability.WeightedLogarithmicEnergy

public noncomputable def extendedIntegral {α : Type*} [MeasurableSpace α]
    (f : α → EReal) (μ : Measure α) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ) : EReal)

public noncomputable def logarithmicEnergy (μ : Measure ℂ) : EReal :=
  extendedIntegral
    (WantedExt.Probability.LogarithmicPotential.logarithmicPotential μ) μ

public def HasPositiveLogarithmicCapacity (S : Set ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S ∧
    ∃ μ : ProbabilityMeasure ℂ, (μ : Measure ℂ) K = 1 ∧
      ⊥ < logarithmicEnergy (μ : Measure ℂ) ∧ logarithmicEnergy (μ : Measure ℂ) < ⊤

public def IsAdmissibleExternalField (S : Set ℂ) (V : S → EReal) : Prop :=
  (∀ x, V x ≠ ⊥) ∧ LowerSemicontinuous V ∧
    HasPositiveLogarithmicCapacity (Subtype.val '' {x : S | V x < ⊤}) ∧
    (¬ Bornology.IsBounded S →
      Tendsto (fun x : S => V x - ((2 * Real.log ‖(x : ℂ)‖ : ℝ) : EReal))
        (comap (fun x : S => ‖(x : ℂ)‖) atTop) (𝓝 (⊤ : EReal)))

public noncomputable def logarithmicKernel (x y : ℂ) : EReal :=
  -ENNReal.log (ENNReal.ofReal ‖x - y‖)

public noncomputable def weightedLogarithmicKernel (S : Set ℂ) (V : S → EReal)
    (x y : S) : EReal :=
  logarithmicKernel (x : ℂ) (y : ℂ) +
    ((1 / 2 : ℝ) : EReal) * (V x + V y)

/-- An equilibrium measure for a weighted energy functional is a Borel probability
measure attaining its infimum over all Borel probabilities on $S$. -/
public def IsEquilibriumMeasure (S : Set ℂ) (I : ProbabilityMeasure S → EReal)
    (μ : ProbabilityMeasure S) : Prop :=
  I μ = ⨅ ν : ProbabilityMeasure S, I ν

private lemma field_bound {S : Set ℂ} (hS : IsClosed S) (hcap : HasPositiveLogarithmicCapacity S)
    {V : S → EReal} (hV : IsAdmissibleExternalField S V) :
    ∃ b : ℝ, ∀ x : S, ((b + 2 * Real.log (max 1 ‖(x : ℂ)‖) : ℝ) : EReal) ≤ V x := by
  obtain ⟨K, _, hK, μ, hμ, _⟩ := hcap
  obtain ⟨z, hz⟩ := MeasureTheory.nonempty_of_measure_ne_zero (hμ ▸ one_ne_zero)
  have ht : ∃ r : ℝ, ∀ x : S, r < ‖(x : ℂ)‖ → ((2 * Real.log ‖(x : ℂ)‖ : ℝ) : EReal) ≤ V x := by
    by_cases hs : Bornology.IsBounded S
    · obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs
      exact ⟨r, fun x hx => (hx.not_ge (by simpa [Metric.mem_closedBall] using hr x.2)).elim⟩
    obtain ⟨r, hr⟩ := eventually_atTop.mp (eventually_comap.mp
      ((hV.2.2.2 hs).eventually (lt_mem_nhds (show (0 : EReal) < ⊤ by simp))))
    exact ⟨r, fun x hx => (EReal.sub_pos.mp (hr _ hx.le x rfl)).le⟩
  obtain ⟨r, hr⟩ := ht
  let R := max 1 (max r ‖z‖)
  have hR : 1 ≤ R := le_max_left _ _
  have hc := hS.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 R)
  have hzR : ‖z‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨a, _, ha⟩ := (hV.2.1.lowerSemicontinuousOn _).exists_isMinOn
    ⟨⟨z, hK hz⟩, by simpa [Set.mem_preimage, Metric.mem_closedBall] using hzR⟩ hc
  refine ⟨min 0 ((V a).toReal - 2 * Real.log R), fun x => ?_⟩
  rcases le_or_gt ‖(x : ℂ)‖ R with hx | hx
  · have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖(x : ℂ)‖))
      (max_le hR hx)
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) ((EReal.coe_toReal_le (hV.1 a)).trans
      (ha (show x ∈ _ by simpa [Set.mem_preimage, Metric.mem_closedBall] using hx)))
    linarith [min_le_right (0 : ℝ) ((V a).toReal - 2 * Real.log R)]
  · rw [max_eq_right (hR.trans hx.le)]
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hr x (lt_of_le_of_lt
      ((le_max_left _ _).trans (le_max_right _ _)) hx))
    exact add_le_of_nonpos_left (min_le_left _ _)

private lemma kernel_bound {S : Set ℂ} {V : S → EReal} {b : ℝ}
    (hb : ∀ x : S, ((b + 2 * Real.log (max 1 ‖(x : ℂ)‖) : ℝ) : EReal) ≤ V x) (x y : S) :
    ((b - Real.log 2 : ℝ) : EReal) ≤ weightedLogarithmicKernel S V x y := by
  let X := max 1 ‖(x : ℂ)‖
  let Y := max 1 ‖(y : ℂ)‖
  have hx : 1 ≤ X := le_max_left _ _
  have hy : 1 ≤ Y := le_max_left _ _
  have hxy : ‖(x : ℂ) - y‖ ≤ 2 * (X * Y) := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ : ‖(x : ℂ)‖ ≤ X * Y := (le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans hx) hy)
    have h₂ : ‖(y : ℂ)‖ ≤ X * Y := (le_max_right _ _).trans (le_mul_of_one_le_left
      (zero_le_one.trans hy) hx)
    linarith
  have hl := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hxy)
  rw [ENNReal.log_ofReal_of_pos (show 0 < 2 * (X * Y) by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  have half : (0 : EReal) ≤ ↑(1 / 2 : ℝ) := by positivity
  refine le_trans ?_ (add_le_add (EReal.neg_le_neg_iff.mpr hl)
    (mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb y)) half))
  simp only [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  dsimp [X, Y]
  exact le_of_eq (by ring)

private lemma parts_sub (p n : ℝ≥0∞) (hn : n ≠ ∞) :
    let z : EReal := p - (n : EReal)
    z.toENNReal + n = p + (-z).toENNReal ∧ (-z).toENNReal ≤ n := by
  dsimp
  rw [EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _))
      (.inr (EReal.coe_ennreal_eq_top_iff.not.mpr hn)), add_comm (-(p : EReal)),
    ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
    EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe, EReal.toENNReal_coe]
  exact ⟨by rw [tsub_add_eq_max, add_tsub_eq_max], tsub_le_self⟩

private lemma integral_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p n : α → ℝ≥0∞} (hp : Measurable p) (hn : Measurable n) (hfin : (∫⁻ x, n x ∂μ) < ∞)
    {f : α → EReal} (he : ∀ᵐ x ∂μ, f x = (p x : EReal) - n x) :
    (∫⁻ x, (-f x).toENNReal ∂μ) < ∞ ∧
      extendedIntegral f μ = ((∫⁻ x, p x ∂μ) : EReal) - (∫⁻ x, n x ∂μ) := by
  have h : ∀ᵐ x ∂μ, (f x).toENNReal + n x = p x + (-f x).toENNReal ∧
      (-f x).toENNReal ≤ n x := by
    filter_upwards [he, ae_lt_top hn hfin.ne] with x hx nx
    rw [hx]
    exact parts_sub _ _ nx.ne
  have hf := (lintegral_mono_ae (h.mono fun _ hx => hx.2)).trans_lt hfin
  refine ⟨hf, ?_⟩
  have e := lintegral_congr_ae (h.mono fun _ hx => hx.1)
  rw [lintegral_add_right _ hn, lintegral_add_left hp] at e
  have e' := congrArg (fun u : ℝ≥0∞ => (u : EReal)) e
  simp only [EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal hf.ne,
    ← EReal.coe_ennreal_toReal hfin.ne] at e'
  unfold extendedIntegral
  rw [← EReal.coe_ennreal_toReal hf.ne, ← EReal.coe_ennreal_toReal hfin.ne,
    ← @EReal.add_sub_cancel_right (_ - _) (∫⁻ x, n x ∂μ).toReal,
    show ∀ a b c : EReal, a - b + c = a + c - b from fun _ _ _ => add_right_comm _ _ _,
    e', EReal.add_sub_cancel_right]

private lemma kernel_measurable {S : Set ℂ} :
    Measurable (fun p : S × S => logarithmicKernel (p.1 : ℂ) p.2) := by
  unfold logarithmicKernel
  fun_prop

private lemma energy_prod {S : Set ℂ} (μ : Measure S) [IsProbabilityMeasure μ]
    (hn : (∫⁻ p : S × S, (-logarithmicKernel (p.1 : ℂ) p.2).toENNReal ∂μ.prod μ) < ∞) :
    logarithmicEnergy (μ.map Subtype.val) =
      extendedIntegral (fun p : S × S => logarithmicKernel (p.1 : ℂ) p.2) (μ.prod μ) := by
  let ν := μ.map (Subtype.val : S → ℂ)
  have : IsFiniteMeasure ν := μ.isFiniteMeasure_map _
  let L := fun p : ℂ × ℂ => ENNReal.log (ENNReal.ofReal ‖p.1 - p.2‖)
  have hL : Measurable L := by unfold L; fun_prop
  have transfer (f : ℂ × ℂ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂ν) =
        ∫⁻ p : S × S, f (p.1, p.2) ∂μ.prod μ := by
    rw [lintegral_prod _ (by fun_prop),
      lintegral_map hf.lintegral_prod_right' measurable_subtype_coe]
    exact lintegral_congr fun x => lintegral_map (hf.comp (measurable_const.prodMk measurable_id))
      measurable_subtype_coe
  simp only [logarithmicKernel, neg_neg] at hn ⊢
  have hp := transfer _ hL.neg.ereal_toENNReal
  have hm := transfer _ hL.ereal_toENNReal
  refine (integral_sub (μ := ν)
    (f := WantedExt.Probability.LogarithmicPotential.logarithmicPotential ν)
    (hL.neg.ereal_toENNReal.lintegral_prod_right' (ν := ν)) hL.ereal_toENNReal.lintegral_prod_right'
    (hm.trans_lt hn) (ae_of_all _ fun _ => rfl)).2.trans ?_
  rw [hp, hm]
  simp only [extendedIntegral, L, Pi.neg_apply, neg_neg]

private noncomputable def pairAverage {α : Type*} (f : α → ℝ≥0∞) (p : α × α) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * (f p.1 + f p.2)

private lemma average_measurable {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (hf : Measurable f) : Measurable (pairAverage f) := by
  unfold pairAverage
  fun_prop

private lemma average_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, pairAverage f p ∂μ.prod μ) = ∫⁻ x, f x ∂μ := by
  unfold pairAverage
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (show Measurable
      (fun p : α × α => f p.1) from hf.comp measurable_fst),
    measurePreserving_fst.lintegral_comp hf, measurePreserving_snd.lintegral_comp hf,
    mul_add, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma part_diff (z : EReal) : (z.toENNReal : EReal) - (-z).toENNReal = z := by
  rcases le_total 0 z with hz | hz
  · rw [EReal.coe_toENNReal hz, EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr hz),
      EReal.coe_ennreal_zero, sub_zero]
  · rw [EReal.toENNReal_of_nonpos hz, EReal.coe_ennreal_zero,
      EReal.coe_toENNReal (by simpa using hz), zero_sub, neg_neg]

private lemma sum_diff (a b c d : ℝ≥0∞) :
    ((a + b : ℝ≥0∞) : EReal) - (c + d : ℝ≥0∞) =
      ((a : EReal) - c) + ((b : EReal) - d) := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add]
  exact EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_ne_bot _))

private lemma field_average {S : Set ℂ} (V : S → EReal) (p : S × S) :
    ((pairAverage (fun x => (V x).toENNReal) p : ℝ≥0∞) : EReal) -
      pairAverage (fun x => (-V x).toENNReal) p = ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) := by
  unfold pairAverage
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
    max_eq_left (by norm_num), ← EReal.mul_sub_of_nonneg_of_ne_top (by positivity)
      (EReal.coe_ne_top _), sum_diff, part_diff, part_diff]

private lemma cancel_diff (z : EReal) {p n : ℝ≥0∞} (hp : p < ∞) (hn : n < ∞) :
    z + ((p : EReal) - n) + ((n : EReal) - p) = z := by
  rw [add_assoc, ← EReal.coe_ennreal_toReal hp.ne, ← EReal.coe_ennreal_toReal hn.ne,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, sub_add_sub_cancel,
    sub_self, EReal.coe_zero, add_zero]

private lemma integral_shift {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → EReal} (hf : Measurable f) {c : ℝ} (hc : c ≤ 0)
    (hl : ∀ x, (c : EReal) ≤ f x) :
    (∫⁻ x, (-f x).toENNReal ∂μ) < ∞ ∧
      extendedIntegral f μ = ((∫⁻ x, (f x - c).toENNReal ∂μ) : EReal) + c := by
  have h := integral_sub (μ := μ) (f := f) (p := fun x => (f x - c).toENNReal)
    (n := fun _ => ENNReal.ofReal (-c)) (by simp only [sub_eq_add_neg]; fun_prop)
    measurable_const (by simp) (ae_of_all _ fun x => by
      rw [EReal.coe_toENNReal ((EReal.sub_nonneg (.inr (EReal.coe_ne_top _))
        (.inr (EReal.coe_ne_bot _))).mpr (hl x)), EReal.coe_ennreal_ofReal,
        max_eq_left (neg_nonneg.mpr hc), EReal.coe_neg, sub_eq_add_neg _ (-_), neg_neg,
        EReal.sub_add_cancel])
  simpa only [lintegral_const, measure_univ, mul_one, EReal.coe_ennreal_ofReal,
    max_eq_left (neg_nonneg.mpr hc), EReal.coe_neg, sub_eq_add_neg, neg_neg] using h

private lemma weighted_measurable {S : Set ℂ} {V : S → EReal} (hv : Measurable V) :
    Measurable (fun p : S × S => weightedLogarithmicKernel S V p.1 p.2) := by
  unfold weightedLogarithmicKernel
  exact kernel_measurable.add
    (measurable_const.mul ((hv.comp measurable_fst).add (hv.comp measurable_snd)))

private lemma split_energy {S : Set ℂ} (μ : Measure S) [IsProbabilityMeasure μ]
    {V : S → EReal} (hv : Measurable V) (hn : (∫⁻ x, (-V x).toENNReal ∂μ) < ∞)
    (ht : extendedIntegral V μ < ⊤)
    (hw : (∫⁻ p : S × S, (-weightedLogarithmicKernel S V p.1 p.2).toENNReal ∂μ.prod μ) < ∞) :
    logarithmicEnergy (μ.map Subtype.val) =
      extendedIntegral (fun p : S × S => logarithmicKernel (p.1 : ℂ) p.2) (μ.prod μ) ∧
    extendedIntegral (fun p : S × S => weightedLogarithmicKernel S V p.1 p.2) (μ.prod μ) =
      logarithmicEnergy (μ.map Subtype.val) + extendedIntegral V μ := by
  let W := fun p : S × S => weightedLogarithmicKernel S V p.1 p.2
  have hm : Measurable W := weighted_measurable hv
  have hp : (∫⁻ x, (V x).toENNReal ∂μ) < ∞ := by
    by_contra! he
    unfold extendedIntegral at ht
    rw [top_unique he, EReal.coe_ennreal_top, EReal.top_sub
      (EReal.coe_ennreal_eq_top_iff.not.mpr hn.ne)] at ht
    exact lt_irrefl _ ht
  have hvn : Measurable (fun x => (-V x).toENNReal) := hv.neg.ereal_toENNReal
  have hP := average_measurable hv.ereal_toENNReal
  have hN := average_measurable hvn
  have hPe := average_integral μ hv.ereal_toENNReal
  have hNe := average_integral μ hvn
  obtain ⟨hK, he⟩ := integral_sub (μ := μ.prod μ)
    (f := fun p : S × S => logarithmicKernel (p.1 : ℂ) p.2)
    (p := fun p => (W p).toENNReal + pairAverage (fun x => (-V x).toENNReal) p)
    (n := fun p => (-W p).toENNReal + pairAverage (fun x => (V x).toENNReal) p)
    (hm.ereal_toENNReal.add hN) (hm.neg.ereal_toENNReal.add hP)
    (by rw [lintegral_add_right _ hP, hPe]; exact ENNReal.add_lt_top.mpr ⟨hw, hp⟩)
    (by
      filter_upwards [ae_lt_top hP (hPe.trans_lt hp).ne, ae_lt_top hN (hNe.trans_lt hn).ne]
        with p h₁ h₂
      rw [sum_diff, part_diff]
      unfold W weightedLogarithmicKernel
      rw [← field_average V p, cancel_diff _ h₁ h₂])
  have e := energy_prod μ hK
  refine ⟨e, ?_⟩
  rw [lintegral_add_right _ hN, lintegral_add_right _ hP, hPe, hNe, sum_diff] at he
  rw [e, he]
  exact (cancel_diff _ hn hp).symm

/-- **Weighted logarithmic energy** on a closed set `S ⊆ ℂ` of positive logarithmic
capacity with an admissible external field `V : S → (-∞, +∞]`.
The returned functional is defined on every Borel probability on `S` by
`I_V(μ) = ∫∫ (log |x - y|⁻¹ + (V(x) + V(y))/2) dμ(x) dμ(y)`.
Its type records a real lower bound for the symmetrized kernel, finiteness of its
negative-part integral, and values in `(-∞, +∞]`. The positive-part-minus-negative-part
formula is therefore unambiguous and agrees with the shifted nonnegative integral.
When `∫ V dμ < +∞`, it equals `∫ Uμ dμ + ∫ V dμ`, where `Uμ` is the existing
logarithmic potential of the pushforward to `ℂ`; `∫ Uμ dμ` equals the double
logarithmic integral. The logarithmic kernel is `+∞` on the diagonal.

Positive logarithmic capacity is expressed by the compact finite-energy probability
criterion. Admissibility means lower semicontinuity, exclusion of `-∞`, positive
capacity of the finite locus, and `V(x) - 2 log |x| → +∞` at norm infinity when `S`
is unbounded. For the returned functional `I`, `IsEquilibriumMeasure S I μ` defines
an equilibrium measure by attainment of the infimum. No existence or uniqueness
of an equilibrium measure is asserted.

Sources: E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Springer
(1997), Chapter I, §I.1, Definition 1.1 and equation (1.4), with `Q = V/2`,
https://doi.org/10.1007/978-3-662-03329-6; S. Serfaty, *Coulomb Gases and Ginzburg–Landau
Vortices*, EMS (2015), Chapter 2, §2.1, https://doi.org/10.4171/152. -/
public noncomputable def weightedLogarithmicEnergy (S : Set ℂ)
    (hS : IsClosed S) (hcap : HasPositiveLogarithmicCapacity S) (V : S → EReal)
    (hV : IsAdmissibleExternalField S V) :
    { I : ProbabilityMeasure S → EReal //
      ∃ c : ℝ, (∀ x y : S, (c : EReal) ≤ weightedLogarithmicKernel S V x y) ∧
        ∀ μ : ProbabilityMeasure S,
          I μ = extendedIntegral
            (fun p : S × S => weightedLogarithmicKernel S V p.1 p.2)
            ((μ : Measure S).prod (μ : Measure S)) ∧
          (∫⁻ p : S × S, (-weightedLogarithmicKernel S V p.1 p.2).toENNReal
            ∂((μ : Measure S).prod (μ : Measure S))) < ⊤ ∧
          I μ ≠ ⊥ ∧
          I μ =
            ((∫⁻ p : S × S,
              (weightedLogarithmicKernel S V p.1 p.2 - (c : EReal)).toENNReal
              ∂((μ : Measure S).prod (μ : Measure S))) : EReal) + (c : EReal) ∧
          (extendedIntegral V (μ : Measure S) < ⊤ →
            logarithmicEnergy ((μ : Measure S).map Subtype.val) =
              extendedIntegral (fun p : S × S => logarithmicKernel (p.1 : ℂ) (p.2 : ℂ))
                ((μ : Measure S).prod (μ : Measure S)) ∧
            I μ = logarithmicEnergy ((μ : Measure S).map Subtype.val) +
              extendedIntegral V (μ : Measure S)) } := by
  let W := fun p : S × S => weightedLogarithmicKernel S V p.1 p.2
  refine ⟨fun μ => extendedIntegral W ((μ : Measure S).prod (μ : Measure S)), ?_⟩
  obtain ⟨b, hb⟩ := field_bound hS hcap hV
  let c := min 0 (b - Real.log 2)
  have hc (x y : S) : (c : EReal) ≤ weightedLogarithmicKernel S V x y :=
    (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans (kernel_bound hb x y)
  refine ⟨c, hc, fun μ => ?_⟩
  have hm := hV.2.1.measurable
  obtain ⟨hn, he⟩ := integral_shift ((μ : Measure S).prod (μ : Measure S))
    (weighted_measurable hm) (min_le_left _ _) (fun p => hc p.1 p.2)
  refine ⟨rfl, hn, ?_, he, fun ht => split_energy (μ : Measure S) hm ?_ ht hn⟩
  · exact ne_of_eq_of_ne he (EReal.add_ne_bot_iff.mpr
      ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩)
  · have hl (x : S) : (b : EReal) ≤ V x := (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_nonneg (le_max_left _ _))))).trans (hb x)
    refine (lintegral_mono (fun x => EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.mpr (hl x)))).trans_lt ?_
    simp [← EReal.coe_neg]

end WantedExt.Probability.WeightedLogarithmicEnergy
