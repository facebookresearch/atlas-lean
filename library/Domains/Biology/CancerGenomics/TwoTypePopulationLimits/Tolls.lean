/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Schedule
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import MathlibExt.Probability.Reliability.TruncatedLifetime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Data.Vector.Basic

/-!
# Errors in the division and death counts

At a fixed horizon, resampling the deeper cell leaves both cells' birth data and the other
cell's error unchanged. The conditional mean is zero even when the two cells share a lineage.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal unitInterval

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {b d q t : ℝ} {s : ℕ → ℝ≥0∞}

/-- A root is scheduled and every division along the word takes place. -/
@[expose] public def Born (s : ℕ → ℝ≥0∞) (b d : ℝ) (c : Cell) (w : Ω) : Prop :=
  s c.1 ≠ ⊤ ∧ IsBorn (c.1 + 1) b d w c.1 c.2

/-- Potential birth time relative to the common time origin, for an extended root schedule. -/
@[expose] public def start (s : ℕ → ℝ≥0∞) (b d : ℝ) (c : Cell) (w : Ω) : ℝ :=
  (s c.1).toReal + birthTime b d w c.1 c.2

/-- A cell contributes at a horizon if it has been born by then. -/
@[expose] public def eligible (s : ℕ → ℝ≥0∞) (b d t : ℝ) (c : Cell) (w : Ω) : Prop :=
  Born s b d c w ∧ start s b d c w ≤ t

/-- The division rate for `true`, and the death rate for `false`. -/
@[expose] public def rate (b d : ℝ) (k : Bool) : ℝ := if k then b else d

/-- The mark is a division for `true` or a nondivision for `false`. -/
@[expose] public def marked (b d : ℝ) (k : Bool) (v : I) : Prop :=
  if k then (v : ℝ) < b / (b + d) else ¬(v : ℝ) < b / (b + d)

open Classical in
/-- For an eligible cell, the selected event indicator minus its rate times exposure. -/
@[expose] public def charge (b d : ℝ) (k : Bool) (u : ℝ) (y : CellNoise) : ℝ :=
  let x := -log (y.1 : ℝ) / (b + d)
  (if x ≤ u ∧ marked b d k y.2.1 then 1 else 0) - rate b d k * min x u

open Classical in
/-- The contribution of a potential cell to the count error, zero before birth. -/
@[expose] public def toll (s : ℕ → ℝ≥0∞) (b d : ℝ) (k : Bool) (t : ℝ) (c : Cell) (w : Ω) : ℝ :=
  if eligible s b d t c w then charge b d k (t - start s b d c w) (w c) else 0

open Classical in
/-- Discounted birth weight of an actual cell, zero if it is never born. -/
@[expose] public def weight (s : ℕ → ℝ≥0∞) (b d q : ℝ) (c : Cell) (w : Ω) : ℝ :=
  if Born s b d c w then exp (-(q * start s b d c w)) else 0

/-- Replacing one coordinate by an independent sample preserves the forest law. -/
public theorem refresh (c : Cell) :
    MeasurePreserving (fun z : Ω × CellNoise ↦ Function.update z.1 c z.2)
      ((P).prod (cellLaw 0)) P := by
  let A := Measure.infinitePi fun _ : Bool ↦ P
  let T := fun v : Bool → Ω ↦ (v false, v true c)
  let j := fun i : Cell ↦ (decide (i = c), i)
  let F := fun v : Bool × Cell → CellNoise ↦ fun i ↦ v (j i)
  let U := fun z : Ω × CellNoise ↦ Function.update z.1 c z.2
  have hj : Function.Injective j := fun _ _ h ↦ congrArg Prod.snd h
  have he : MeasurePreserving (fun w : Ω ↦ w c) P (cellLaw 0) :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  have ht : MeasurePreserving T A ((P).prod (cellLaw 0)) :=
    ((MeasurePreserving.id P).prod he).comp (f := fun v : Bool → Ω ↦ (v false, v true))
      ⟨by fun_prop, Measure.infinitePi_map_eval_prod («P» := fun _ : Bool ↦ P) (by decide)⟩
  have hu : Measurable U := measurable_update'
  have eq : U ∘ T = F ∘ (MeasurableEquiv.curry Bool Cell CellNoise).symm := by
    funext v i
    change Function.update (v false) c (v true c) i = v (decide (i = c)) i
    by_cases h : i = c <;> simp [h]
  refine ⟨hu, ?_⟩
  change Measure.map U _ = _
  rw [← ht.map_eq, Measure.map_map hu ht.measurable, eq,
    ← Measure.map_map (by unfold F; fun_prop)
      (MeasurableEquiv.curry Bool Cell CellNoise).symm.measurable]
  exact (congrArg (Measure.map F) (Measure.infinitePi_map_curry_symm
    (fun _ : Bool ↦ fun _ : Cell ↦ cellLaw 0))).trans
    (Measure.map_infinitePi_infinitePi_of_inj («P» := fun _ : Bool × Cell ↦ cellLaw 0) hj)

/-- Updating a cell at least as deep as `a` leaves `a`'s birth data unchanged. -/
public theorem refresh_birth (s : ℕ → ℝ≥0∞) (b d : ℝ) (a c : Cell) (w : Ω) (y : CellNoise)
    (h : a.2.length ≤ c.2.length) :
    Born s b d a (Function.update w c y) = Born s b d a w ∧
    start s b d a (Function.update w c y) = start s b d a w := by
  obtain ⟨i, p⟩ := a
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons x p ih =>
    change (x :: p).length ≤ c.2.length at h
    have hp : (i, p) ≠ c := by rintro rfl; simp at h
    obtain ⟨h₁, h₂⟩ := ih (le_trans (Nat.le_succ _) h)
    simp only [Born, start, IsBorn, birthTime, ← and_assoc, ← add_assoc, Divides, lifetime,
      Function.update_of_ne hp] at h₁ h₂ ⊢
    rw [h₁, h₂]
    simp

private theorem refresh_mean (c : Cell) {f : Ω → ℝ} (hf : Integrable f P) :
    (∫ w, f w ∂P) = ∫ w, ∫ y, f (Function.update w c y) ∂cellLaw 0 ∂P := by
  have hm := refresh c
  have hl : HasLaw (fun z : Ω × CellNoise ↦ Function.update z.1 c z.2) P
      ((P).prod (cellLaw 0)) := ⟨hm.measurable.aemeasurable, hm.map_eq⟩
  rw [← hl.integral_comp hf.aestronglyMeasurable,
    integral_prod _ (hm.integrable_comp_of_integrable hf)]
  rfl

/-- The probability of a given mark for nonnegative rates with positive sum. -/
public theorem mark_prob (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (k : Bool) :
    volume.real {v : I | marked b d k v} = rate b d k / (b + d) := by
  let p : I := ⟨b / (b + d), div_nonneg hb hg.le, (div_le_one hg).mpr (by linarith)⟩
  have hp : volume.real (Iio p) = b / (b + d) := by
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal p.2.1]
  cases k with
  | true => exact hp
  | false =>
    change volume.real (Iio p)ᶜ = d / (b + d)
    rw [measureReal_compl measurableSet_Iio, probReal_univ, hp]
    field_simp
    ring

private theorem exposure_mean (hg : 0 < b + d) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v : I, min (-log (v : ℝ) / (b + d)) u) = (1 - exp (-((b + d) * u))) / (b + d) := by
  have hn (v : I) : 0 ≤ -log (v : ℝ) / (b + d) :=
    div_nonneg (neg_nonneg.mpr (log_nonpos v.2.1 v.2.2)) hg.le
  rw [integral_min_eq_intervalIntegral_meas_lt volume (measurable_negLog _).aemeasurable
    (Eventually.of_forall hn) hu]
  trans ∫ x in (0 : ℝ)..u, exp (-(b + d) * x)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro x hx
    have hs : MeasurableSet {v : I | -log (v : ℝ) / (b + d) ≤ x} :=
      measurableSet_le (measurable_negLog _) measurable_const
    simp only [← not_le, ← compl_ofPred, measureReal_compl hs, probReal_univ,
      measureReal_le_of_hasLaw_expMeasure hg (hasLaw_negLog hg) hx.1, sub_sub_cancel, neg_mul]
  · rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hg.ne'), integral_exp,
      mul_zero, exp_zero, smul_eq_mul, neg_mul, inv_neg]
    ring

private theorem charge_mean (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (k : Bool)
    {u : ℝ} (hu : 0 ≤ u) : (∫ y, charge b d k u y ∂cellLaw 0) = 0 := by
  let A := {v : I | -log (v : ℝ) / (b + d) ≤ u}
  let B := {v : I | marked b d k v}
  let L := fun v : I ↦ min (-log (v : ℝ) / (b + d)) u
  let S := A ×ˢ (B ×ˢ (univ : Set ℕ))
  have hA : MeasurableSet A := measurableSet_le (measurable_negLog _) measurable_const
  have hB : MeasurableSet B := by
    apply measurableSet_setOfPred.mpr
    change Measurable fun v ↦ marked b d k v
    cases k <;> simp only [marked, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hS : MeasurableSet S := hA.prod (hB.prod .univ)
  have hL : Integrable (fun y : CellNoise ↦ L y.1) (cellLaw 0) := by
    refine Integrable.of_mem_Icc 0 u (by unfold L; fun_prop) (Eventually.of_forall fun y ↦ ?_)
    exact ⟨le_min (div_nonneg (neg_nonneg.mpr (log_nonpos y.1.2.1 y.1.2.2)) hg.le) hu,
      min_le_right _ _⟩
  have he : charge b d k u = fun y ↦ S.indicator (1 : CellNoise → ℝ) y - rate b d k * L y.1 := by
    ext y
    classical
    simp [charge, indicator, S, A, B, L]
  have hI : Integrable (S.indicator (1 : CellNoise → ℝ)) (cellLaw 0) :=
    (integrable_const 1).indicator hS
  rw [he, integral_sub hI (hL.const_mul (rate b d k)),
    integral_indicator_one hS, integral_const_mul]
  unfold cellLaw S
  rw [integral_fun_fst L, probReal_univ, one_smul, show (∫ v, L v) = _ from exposure_mean hg hu,
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one]
  rw [show volume.real A = _ from measureReal_le_of_hasLaw_expMeasure hg (hasLaw_negLog hg) hu,
    show volume.real B = _ from mark_prob hb hd hg k]
  ring

/-- Joint measurability of a cell's contribution in schedule, forest and horizon. -/
public theorem toll_measurable (b d : ℝ) (k : Bool) (c : Cell) :
    Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦ toll z.1.1 b d k z.2 c z.1.2 := by
  have hs : Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦ start z.1.1 b d c z.1.2 :=
    ((measurable_pi_apply c.1).comp measurable_fst.fst).ennreal_toReal.add
      ((measurable_birth b d c.1 c.2).comp measurable_fst.snd)
  have hm : Measurable (marked b d k) := by
    change Measurable fun v ↦ marked b d k v
    cases k <;> simp only [marked, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hB : Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦ Born z.1.1 b d c z.1.2 := by
    unfold Born
    exact Measurable.and (by fun_prop) ((measurable_born _ _ _ _ _).comp measurable_fst.snd)
  unfold toll charge
  refine Measurable.ite (hB.and (hs.le' measurable_snd)).setOf ?_ measurable_const
  refine Measurable.sub (Measurable.ite ?_ measurable_const measurable_const) (by fun_prop)
  exact ((Measurable.le' (by fun_prop) (measurable_snd.sub hs)).and
    (hm.comp (by fun_prop))).setOf

private theorem charge_bound (hg : 0 < b + d) (k : Bool) {u : ℝ} (hu : 0 ≤ u) (y : CellNoise) :
    |charge b d k u y| ≤ 1 + |rate b d k| * u := by
  have hx := div_nonneg (neg_nonneg.mpr (log_nonpos y.1.2.1 y.1.2.2)) hg.le
  unfold charge
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  · rw [abs_mul, abs_of_nonneg (le_min hx hu)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)

/-- With positive total rate, each contribution at a fixed nonnegative time is in `L²`. -/
public theorem toll_memLp (s : ℕ → ℝ≥0∞) (hg : 0 < b + d) (k : Bool) (ht : 0 ≤ t) (c : Cell) :
    MemLp (toll s b d k t c) 2 P := by
  have hm : Measurable (toll s b d k t c) :=
    (toll_measurable b d k c).comp (f := fun w ↦ ((s, w), t)) (by fun_prop)
  refine MemLp.of_bound hm.aestronglyMeasurable (1 + |rate b d k| * t)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, toll]
  split_ifs with h
  · have h₀ : 0 ≤ start s b d c w := add_nonneg ENNReal.toReal_nonneg (birthTime_nonneg hg _ _ _)
    exact (charge_bound hg k (sub_nonneg.mpr h.2) _).trans
      (by gcongr; exact sub_le_self _ h₀)
  · rw [abs_zero]; positivity

private theorem toll_centered (s : ℕ → ℝ≥0∞) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d)
    (k : Bool) (t : ℝ) (c : Cell) (w : Ω) :
    (∫ y, toll s b d k t c (Function.update w c y) ∂cellLaw 0) = 0 := by
  classical
  have hr := fun y ↦ refresh_birth s b d c c w y le_rfl
  simp only [toll, eligible, fun y ↦ (hr y).1, fun y ↦ (hr y).2, Function.update_self]
  by_cases h : Born s b d c w ∧ start s b d c w ≤ t
  · simp only [h]
    exact charge_mean hb hd hg k (sub_nonneg.mpr h.2)
  · simp [h]

/-- For nonnegative rates with positive sum and nonnegative time the event error is centered. -/
public theorem toll_mean (s : ℕ → ℝ≥0∞) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d)
    (k : Bool) (ht : 0 ≤ t) (c : Cell) : (∫ w, toll s b d k t c w ∂P) = 0 := by
  rw [refresh_mean c ((toll_memLp s hg k ht c).integrable (by norm_num))]
  simp only [toll_centered s hb hd hg, integral_zero]

/-- For nonnegative rates with positive sum and nonnegative time, contributions from distinct
cells are orthogonal. This includes every strict ancestor and descendant pair. -/
public theorem toll_orthogonal (s : ℕ → ℝ≥0∞) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d)
    (k : Bool) (ht : 0 ≤ t) (c a : Cell) (hne : c ≠ a) :
    (∫ w, toll s b d k t c w * toll s b d k t a w ∂P) = 0 := by
  wlog h : a.2.length ≤ c.2.length generalizing a c
  · simp_rw [mul_comm (toll s b d k t c _)]
    exact this a c hne.symm (le_of_not_ge h)
  have hi : Integrable (fun w ↦ toll s b d k t c w * toll s b d k t a w) P :=
    (toll_memLp s hg k ht c).integrable_mul (toll_memLp s hg k ht a)
  have he (w : Ω) (y : CellNoise) :
      toll s b d k t a (Function.update w c y) = toll s b d k t a w := by
    obtain ⟨h₁, h₂⟩ := refresh_birth s b d a c w y h
    have he : eligible s b d t a (Function.update w c y) = eligible s b d t a w := by
      rw [eligible, eligible, h₁, h₂]
    by_cases ht' : eligible s b d t a w <;>
      simp [toll, he, ht', h₂, Function.update_of_ne hne.symm]
  rw [refresh_mean c hi]
  simp only [he, integral_mul_const, toll_centered s hb hd hg, zero_mul, integral_zero]

/-- The discounted weight is integrable for positive discount and positive total rate. -/
public theorem weight_integrable (s : ℕ → ℝ≥0∞) (hg : 0 < b + d) (hq : 0 < q) (c : Cell) :
    Integrable (weight s b d q c) P := by
  have hh : Measurable (Born s b d c) := measurable_const.and (measurable_born _ _ _ _ _)
  have hm : Measurable (start s b d c) := measurable_const.add (measurable_birth _ _ _ _)
  refine Integrable.of_mem_Icc 0 1 (Measurable.aemeasurable ?_) (Eventually.of_forall fun w ↦ ?_)
  · unfold weight
    exact Measurable.ite hh.setOf (by fun_prop) measurable_const
  · unfold weight
    split_ifs
    · exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le
        (add_nonneg ENNReal.toReal_nonneg (birthTime_nonneg hg _ _ _))))⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- At nonnegative times and positive total rate, the absolute error is dominated by a
multiple of the discounted birth weight at any positive discount. -/
public theorem toll_bound (s : ℕ → ℝ≥0∞) (hg : 0 < b + d) (hq : 0 < q) (k : Bool) (ht : 0 ≤ t)
    (c : Cell) (w : Ω) :
    ‖toll s b d k t c w‖ ≤ ((1 + |rate b d k| * t) * exp (q * t)) * weight s b d q c w := by
  rw [norm_eq_abs, toll, weight]
  split_ifs with h h₁
  · have h₀ : 0 ≤ start s b d c w := add_nonneg ENNReal.toReal_nonneg (birthTime_nonneg hg _ _ _)
    rw [mul_assoc, ← exp_add]
    apply (charge_bound hg k (sub_nonneg.mpr h.2) _).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ?_))
    · gcongr; exact sub_le_self _ h₀
    · linarith [mul_le_mul_of_nonneg_left h.2 hq.le]
  · exact (h₁ h.1).elim
  · rw [abs_zero]; positivity
  · simp

private theorem toll_sq (hg : 0 < b + d) (hq : 0 < q) (k : Bool) (c : Cell) (w : Ω) :
    toll s b d k t c w ^ 2 ≤ (1 + 2 * |rate b d k| / q) ^ 2 * exp (q * t) *
      weight s b d q c w := by
  rw [toll, weight]
  split_ifs with h h₁
  · let u := t - start s b d c w
    have hu : 0 ≤ u := sub_nonneg.mpr h.2
    have hl : q * u / 2 ≤ exp (q * u / 2) := by linarith [add_one_le_exp (q * u / 2)]
    have h₀ : 1 ≤ exp (q * u / 2) := one_le_exp_iff.mpr (by positivity)
    have h₂ : 1 + |rate b d k| * u ≤ (1 + 2 * |rate b d k| / q) * exp (q * u / 2) := by
      rw [add_mul, one_mul]
      refine add_le_add h₀ ?_
      calc
        _ = (2 * |rate b d k| / q) * (q * u / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    have hh := pow_le_pow_left₀ (abs_nonneg _) ((charge_bound hg k hu (w c)).trans h₂) 2
    rw [sq_abs, mul_pow, pow_two (exp _), ← exp_add, add_halves] at hh
    rw [mul_assoc, ← exp_add, ← sub_eq_add_neg, ← mul_sub]
    exact hh
  · exact (h₁ h.1).elim
  · simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true]; positivity
  · simp

/-- At a nonnegative horizon and for nonnegative rates with positive sum, a bound `K` on the
sum of expected weights at discount `q > 0` bounds the second moment of the finite error sum. -/
public theorem toll_second (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (k : Bool) (ht : 0 ≤ t) (F : Finset Cell) {K : ℝ}
    (hK : ∑ c ∈ F, ∫ w, weight s b d q c w ∂P ≤ K) :
    (∫ w, (∑ c ∈ F, toll s b d k t c w) ^ 2 ∂P) ≤
      (1 + 2 * |rate b d k| / q) ^ 2 * exp (q * t) * K := by
  have hi (c a : Cell) : Integrable (fun w ↦ toll s b d k t c w * toll s b d k t a w) P :=
    (toll_memLp s hg k ht c).integrable_mul (toll_memLp s hg k ht a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by positivity))
  simp_rw [pow_two (∑ _ ∈ _, _), Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun c _ ↦ integrable_finsetSum F fun a _ ↦ hi c a)]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  rw [integral_finsetSum _ (fun a _ ↦ hi c a), Finset.sum_eq_single_of_mem c hc]
  · simp_rw [← pow_two, ← integral_const_mul]
    exact integral_mono (toll_memLp s hg k ht c).integrable_sq
      ((weight_integrable s hg hq c).const_mul _) (fun w ↦ toll_sq hg hq k c w)
  · exact fun a _ h ↦ toll_orthogonal s hb hd hg k ht c a h.symm

/-- Root weight, with no contribution from indices that are never reached. -/
@[expose] public def rootWeight (s : ℕ → ℝ≥0∞) (q : ℝ) (i : ℕ) : ℝ :=
  if s i ≠ ⊤ then exp (-(q * (s i).toReal)) else 0

private theorem division_discount (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q) :
    (∫ y : CellNoise, (if (y.2.1 : ℝ) < b / (b + d) then
      exp (-(q * (-log (y.1 : ℝ) / (b + d)))) else 0) ∂cellLaw 0) = b / (b + d + q) := by
  let f := fun v : I ↦ exp (-(q * (-log (v : ℝ) / (b + d))))
  let B := {v : I | (v : ℝ) < b / (b + d)}
  let g := fun z : I × ℕ ↦ B.indicator (1 : I → ℝ) z.1
  have hf : (∫ v, f v) = (b + d) / (b + d + q) := by
    exact ((hasLaw_negLog hg).integral_comp (f := fun x ↦ exp (-(q * x)))
      (by fun_prop)).trans ((DriftDivisionThreshold.extinctionThreshold_expMeasure hg).1 q hq.le)
  have he : (∫ y : CellNoise, (if (y.2.1 : ℝ) < b / (b + d) then f y.1 else 0) ∂cellLaw 0) =
      ∫ y : CellNoise, f y.1 * g y.2 ∂cellLaw 0 := by
    apply integral_congr_ae
    filter_upwards with y
    simp [g, B, indicator]
  rw [he, cellLaw, integral_prod_mul f g, hf]
  have hB : MeasurableSet B := measurableSet_lt measurable_subtype_coe measurable_const
  unfold g
  rw [integral_fun_fst (B.indicator (1 : I → ℝ)), probReal_univ, one_smul,
    integral_indicator_one hB, show volume.real B = b / (b + d) from mark_prob hb hd hg true]
  field_simp

private theorem weight_mean (s : ℕ → ℝ≥0∞) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d)
    (hq : 0 < q) (i : ℕ) (p : List Bool) :
    (∫ w, weight s b d q (i, p) w ∂P) = rootWeight s q i * (b / (b + d + q)) ^ p.length := by
  induction p with
  | nil => simp [weight, Born, start, IsBorn, birthTime, rootWeight]
  | cons x p ih =>
    let c := (i, p)
    let g := fun y : CellNoise ↦ if (y.2.1 : ℝ) < b / (b + d) then
      exp (-(q * (-log (y.1 : ℝ) / (b + d)))) else 0
    have he (w : Ω) (y : CellNoise) : weight s b d q (i, x :: p) (Function.update w c y) =
        weight s b d q c w * g y := by
      have hr := refresh_birth s b d c c w y le_rfl
      have h₁ : Born s b d (i, x :: p) (Function.update w c y) ↔
          Born s b d c w ∧ (y.2.1 : ℝ) < b / (b + d) := by
        rw [← hr.1]
        simp [Born, IsBorn, Divides, c, and_assoc]
      have h₂ : start s b d (i, x :: p) (Function.update w c y) =
          start s b d c w + -log (y.1 : ℝ) / (b + d) := by
        rw [← hr.2]
        simp [start, birthTime, lifetime, c, add_assoc]
      classical
      by_cases h : Born s b d c w <;> by_cases h' : (y.2.1 : ℝ) < b / (b + d) <;>
        simp [weight, h₁, h₂, g, h, h', mul_add, exp_add, mul_comm]
    rw [refresh_mean c (weight_integrable s hg hq (i, x :: p))]
    simp_rw [he, integral_const_mul, show (∫ y, g y ∂cellLaw 0) = _ from
      division_discount hb hd hg hq, integral_mul_const, List.length_cons, pow_succ]
    rw [show (∫ w, weight s b d q c w ∂P) = _ from ih, mul_assoc]

private theorem summable_words {r : ℝ} (hr : 0 ≤ r) (hr' : 2 * r < 1) :
    Summable fun p : List Bool ↦ r ^ p.length := by
  let S (n : ℕ) := {p : List Bool | p.length = n}
  let e (n : ℕ) : S n ≃ (Fin n → Bool) := Equiv.vectorEquivFin Bool n
  have hp (p : List Bool) : ∃! n, p ∈ S n := ⟨p.length, rfl, fun _ h ↦ Eq.symm h⟩
  refine (summable_partition (fun p ↦ pow_nonneg hr p.length) hp).mpr ⟨?_, ?_⟩
  · intro n
    exact (e n).symm.summable_iff.mp (hasSum_fintype _).summable
  · refine (summable_geometric_of_lt_one (by positivity) hr').congr fun n ↦ ?_
    rw [← (e n).symm.tsum_eq (fun p ↦ r ^ p.val.length), tsum_fintype]
    have h (v : Fin n → Bool) : ((e n).symm v).val.length = n := ((e n).symm v).property
    simp [h, mul_pow]

/-- With nonnegative rates of positive sum, a positive discount larger than the growth rate
and summable root weights imply summable expected birth weights over the entire forest. -/
public theorem summable_weight (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) :
    Summable fun c ↦ ∫ w, weight s b d q c w ∂P := by
  have hr : 0 ≤ b / (b + d + q) := by positivity
  have hr' : 2 * (b / (b + d + q)) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  have hn : 0 ≤ rootWeight s q := by
    intro i
    simp only [rootWeight, Pi.zero_apply]
    split <;> positivity
  exact (hs.mul_of_nonneg (summable_words hr hr') hn (fun _ ↦ pow_nonneg hr _)).congr
    fun c ↦ (weight_mean s hb hd hg hq c.1 c.2).symm

/-- For nonnegative rates of positive sum and a positive discount strictly above the growth
rate with summable root weights, one exponential bound holds for every finite truncation and
all nonnegative times. -/
public theorem uniform_second (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (k : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ F : Finset Cell,
      (∫ w, (∑ c ∈ F, toll s b d k t c w) ^ 2 ∂P) ≤ C * exp (q * t) := by
  let K := ∑' c, ∫ w, weight s b d q c w ∂P
  have hn (c : Cell) : 0 ≤ ∫ w, weight s b d q c w ∂P := by
    apply integral_nonneg
    intro w
    unfold weight
    split <;> positivity
  refine ⟨(1 + 2 * |rate b d k| / q) ^ 2 * K,
    mul_nonneg (sq_nonneg _) (tsum_nonneg hn), fun t ht F ↦ ?_⟩
  rw [mul_right_comm]
  exact toll_second hb hd hg hq k ht F
    ((summable_weight hb hd hg hq hl hs).sum_le_tsum F fun c _ ↦ hn c)

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
