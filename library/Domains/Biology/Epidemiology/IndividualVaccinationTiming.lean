/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Individual vaccination timing with a given cumulative risk

For a given risk curve, the unbounded-rate classification is Appendix C, Theorem 2.
The bounded result is a **right-derivative variant** of Theorem 1: equation (21) asks
for differentiability, whereas the stopped CDF can have different left and right derivatives.
In the favorable bounded case, both the residual-risk crossing and the minimizing law in
this right-derivative class are unique.

Laguzet and Turinici, *Individual vaccination as Nash equilibrium in a SIR model*,
Bull. Math. Biol. 77 (2015), 1955–1984, doi:10.1007/s11538-015-0111-7;
arXiv:2410.03567, §1.1, equations (3)–(4), and Appendix C, Theorems 1–2.
Only the individual's undiscounted decision is considered. The risk curve is an input,
not a population model. A subprobability measure on nonnegative finite times specifies
when the individual plans to vaccinate if still susceptible. Its missing mass means never.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.IndividualVaccinationTiming

/-- An exogenous cumulative risk `F : ℝ≥0 → ℝ` is continuous and strictly increasing,
starts at `F 0 = 0`, and tends to the eventual risk `q < 1` at infinity (Appendix C, (26)). -/
structure Risk where
  F : ℝ≥0 → ℝ
  q : ℝ
  initial : F 0 = 0
  continuous : Continuous F
  increasing : StrictMono F
  limit : Tendsto F atTop (𝓝 q)
  below_one : q < 1

private lemma risk_bounds (R : Risk) (t : ℝ≥0) : 0 ≤ R.F t ∧ R.F t ≤ R.q :=
  ⟨R.initial ▸ R.increasing.monotone (show 0 ≤ t from bot_le),
    R.increasing.monotone.ge_of_tendsto R.limit t⟩

/-- `v - i*q + (i-v)*F t`, the excess cost of scheduling at `t` rather than never,
for infection cost `i`, vaccination cost `v`, cumulative risk `F` and its limit `q` (4). -/
def excess (R : Risk) (i v : ℝ) (t : ℝ≥0) : ℝ := v - i * R.q + (i - v) * R.F t

/-- `i*q + ∫ t, excess R i v t ∂μ`, the expected cost (4) for a finite-time law of
mass at most one; missing mass means never. For any measure with nonintegrable excess,
the totalized Bochner integral is zero, so the definition returns `i*q`. -/
noncomputable def cost (R : Risk) (i v : ℝ) (μ : Measure ℝ≥0) : ℝ :=
  i * R.q + ∫ t, excess R i v t ∂μ

/-- One may schedule no more than unit mass; there is no bound on the instantaneous rate. -/
def Admissible (μ : Measure ℝ≥0) : Prop := μ univ ≤ 1

private lemma finite_of_admissible {μ : Measure ℝ≥0} (h : Admissible μ) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt h ENNReal.one_lt_top⟩

private lemma integrable_risk (R : Risk) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable R.F μ := by
  apply (integrable_const (1 : ℝ)).mono' R.continuous.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (risk_bounds R t).1]
  exact (risk_bounds R t).2.trans R.below_one.le

private lemma integrable_excess (R : Risk) (i v : ℝ) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (excess R i v) μ :=
  (integrable_const _).add ((integrable_risk R μ).const_mul _)

private lemma cost_expand (R : Risk) (i v : ℝ) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    cost R i v μ = i * R.q + μ.real univ * (v - i * R.q) + (i - v) * ∫ t, R.F t ∂μ := by
  unfold cost excess
  rw [integral_add (integrable_const _) ((integrable_risk R μ).const_mul _), integral_const,
    integral_const_mul, smul_eq_mul, add_assoc]

/-- An immediate atom with coefficient `a` is admissible exactly when `a ≤ 1`. -/
theorem admissible_immediate_iff (a : ℝ≥0∞) :
    Admissible (a • Measure.dirac (0 : ℝ≥0)) ↔ a ≤ 1 := by simp [Admissible]

@[simp] private lemma cost_atom (R : Risk) (i v : ℝ) (a : ℝ≥0∞) :
    cost R i v (a • Measure.dirac (0 : ℝ≥0)) = i * R.q + a.toReal * (v - i * R.q) := by
  simp [cost, integral_smul_measure, excess, R.initial]

private lemma supported_at_zero (R : Risk) {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (h : ∫ t, R.F t ∂μ = 0) : μ = μ {0} • Measure.dirac 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun t ↦ (risk_bounds R t).1)
    (integrable_risk R μ)).mp h
  have hs : ∀ᵐ t ∂μ, t ∈ ({0} : Finset ℝ≥0) := by
    filter_upwards [hz] with t ht
    exact Finset.mem_singleton.mpr (R.increasing.injective (ht.trans R.initial.symm))
  simpa using Measure.ae_mem_finset_iff.mp hs

/-- If `0 < i` and `i*q < v`, never vaccinating costs strictly less in (4) than any law `μ`
of mass at most one with `μ ≠ 0` (Appendix C, Theorem 2a). This includes `i ≤ v`. -/
theorem never_unique (R : Risk) {i v : ℝ} (hi : 0 < i) (h : i * R.q < v)
    {μ : Measure ℝ≥0} (hm : Admissible μ) (hne : μ ≠ 0) :
    cost R i v 0 < cost R i v μ := by
  let := finite_of_admissible hm
  have hp (t : ℝ≥0) : 0 < excess R i v t := by
    obtain ⟨h0, hq⟩ := risk_bounds R t
    unfold excess
    rcases le_total v i with hv | hv
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv) h0]
    · nlinarith [mul_pos hi (sub_pos.mpr R.below_one),
        mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hq.trans R.below_one.le))]
  have hs : Function.support (excess R i v) = univ := by ext t; simp [(hp t).ne']
  have hpos := (integral_pos_iff_support_of_nonneg (fun t ↦ (hp t).le)
    (integrable_excess R i v μ)).2 (by simpa [hs, pos_iff_ne_zero] using hne)
  simpa [cost] using hpos

/-- If `0 < i` and `i*q = v`, never vaccinating costs no more than any law `μ` of mass
at most one. Its cost equals that of `μ` exactly when `μ = a • δ₀`, `0 ≤ a ≤ 1` (Theorem 2c). -/
theorem tie_cost (R : Risk) {i v : ℝ} (hi : 0 < i) (h : i * R.q = v)
    {μ : Measure ℝ≥0} (hm : Admissible μ) :
    cost R i v 0 ≤ cost R i v μ ∧
      (cost R i v μ = cost R i v 0 ↔
        ∃ a : ℝ≥0∞, a ≤ 1 ∧ μ = a • Measure.dirac 0) := by
  let := finite_of_admissible hm
  have hd : 0 < i - v := by nlinarith [mul_pos hi (sub_pos.mpr R.below_one)]
  have hn : 0 ≤ ∫ t, R.F t ∂μ := integral_nonneg (fun t ↦ (risk_bounds R t).1)
  have he : cost R i v μ = i * R.q + (i - v) * ∫ t, R.F t ∂μ := by
    rw [cost_expand, h]; ring
  have hz : cost R i v 0 = i * R.q := by simp [cost]
  refine ⟨by rw [hz, he]; linarith [mul_nonneg hd.le hn], ?_⟩
  constructor
  · intro hh
    rw [he, hz] at hh
    have hprod : (i - v) * (∫ t, R.F t ∂μ) = 0 := by linarith
    exact ⟨μ {0}, (measure_mono (subset_univ _)).trans hm,
      supported_at_zero R ((mul_eq_zero.mp hprod).resolve_left hd.ne')⟩
  · rintro ⟨a, -, rfl⟩
    simp [cost_atom, hz, h]

/-- If `0 < i` and `v < i*q`, the unit atom `δ₀` at zero costs strictly less in (4) than any
law `μ` of mass at most one with `μ ≠ δ₀` (Appendix C, Theorem 2b). Both delaying and
leaving some mass unscheduled cost strictly more. -/
theorem immediate_unique (R : Risk) {i v : ℝ} (hi : 0 < i) (h : v < i * R.q)
    {μ : Measure ℝ≥0} (hm : Admissible μ) (hne : μ ≠ Measure.dirac 0) :
    cost R i v (Measure.dirac 0) < cost R i v μ := by
  let := finite_of_admissible hm
  have hd : 0 < i - v := by nlinarith [mul_pos hi (sub_pos.mpr R.below_one)]
  have hn : 0 ≤ ∫ t, R.F t ∂μ := integral_nonneg (fun t ↦ (risk_bounds R t).1)
  have hm' : μ.real univ ≤ 1 := by simpa [Measure.real] using ENNReal.toReal_mono (by simp) hm
  have hx : cost R i v (Measure.dirac 0) = v := by simp [cost, excess, R.initial]
  rw [hx, cost_expand]
  by_contra! hle
  have hloss := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr h.le)
  have hp : (i - v) * (∫ t, R.F t ∂μ) = 0 := by nlinarith [mul_nonneg hd.le hn]
  have hm1 : μ.real univ = 1 := by
    by_contra hh
    nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hm' hh)) (sub_pos.mpr h)]
  have hs := supported_at_zero R ((mul_eq_zero.mp hp).resolve_left hd.ne')
  have hm2 : μ univ = 1 := by rw [← ofReal_measureReal, hm1]; simp
  have hmass : μ {0} = 1 := by
    have htotal := congrArg (fun ν : Measure ℝ≥0 ↦ ν univ) hs
    simpa [hm2] using htotal.symm
  exact hne (by simpa [hmass] using hs)

/-- If `0 < i` and either `i ≤ v` or both `v < i` and `q ≤ v/i`, never vaccinating costs
no more than any law of mass at most one, even without a capacity bound (Theorem 1a–b). -/
theorem never_minimizes (R : Risk) {i v : ℝ} (hi : 0 < i)
    (h : i ≤ v ∨ (v < i ∧ R.q ≤ v / i)) {μ : Measure ℝ≥0} (hm : Admissible μ) :
    cost R i v 0 ≤ cost R i v μ := by
  have hh : i * R.q ≤ v := by
    rcases h with h | ⟨-, h⟩
    · nlinarith [mul_pos hi (sub_pos.mpr R.below_one)]
    · simpa [mul_comm] using (le_div_iff₀ hi).mp h
  rcases hh.lt_or_eq with hlt | heq
  · rcases eq_or_ne μ 0 with rfl | hne
    · exact le_rfl
    · exact (never_unique R hi hlt hm hne).le
  · exact (tie_cost R hi heq hm).1

/-- For `0 < i` and a finite-time law `μ` of mass at most one, `μ` minimizes (4) over
all such laws exactly in these cases: `i*q < v` and `μ = 0`; `v < i*q` and `μ = δ₀`;
or `i*q = v` and `μ = a • δ₀` for some `0 ≤ a ≤ 1`. Missing mass means never (Theorem 2). -/
theorem unbounded_optima (R : Risk) {i v : ℝ} (hi : 0 < i) {μ : Measure ℝ≥0}
    (hm : Admissible μ) : (∀ ν, Admissible ν → cost R i v μ ≤ cost R i v ν) ↔
      (i * R.q < v ∧ μ = 0) ∨ (v < i * R.q ∧ μ = Measure.dirac 0) ∨
      (i * R.q = v ∧ ∃ a : ℝ≥0∞, a ≤ 1 ∧ μ = a • Measure.dirac 0) := by
  have hz : Admissible 0 := by simp [Admissible]
  have hd : Admissible (Measure.dirac 0) := by simp [Admissible]
  constructor
  · intro hmin
    rcases lt_trichotomy (i * R.q) v with h | h | h
    · exact Or.inl ⟨h, by_contra fun hh ↦ (never_unique R hi h hm hh).not_ge (hmin _ hz)⟩
    · exact Or.inr (Or.inr ⟨h, (tie_cost R hi h hm).2.mp
        (le_antisymm (hmin _ hz) (tie_cost R hi h hm).1)⟩)
    · exact Or.inr (Or.inl ⟨h, by_contra fun hh ↦ (immediate_unique R hi h hm hh).not_ge
        (hmin _ hd)⟩)
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, ha⟩) ν hn
    · rcases eq_or_ne ν 0 with rfl | hne
      · exact le_rfl
      · exact (never_unique R hi h hn hne).le
    · rcases eq_or_ne ν (Measure.dirac 0) with rfl | hne
      · exact le_rfl
      · exact (immediate_unique R hi h hn hne).le
    · rw [(tie_cost R hi h hm).2.mpr ha]
      exact (tie_cost R hi h hn).1

/-- `(q - F t) / (1 - F t)`, the remaining risk conditional on avoiding the event
through `t` (23). The denominator is positive because `F t ≤ q < 1`. -/
noncomputable def residual (R : Risk) (t : ℝ≥0) : ℝ := (R.q - R.F t) / (1 - R.F t)

private lemma residual_eq_iff (R : Risk) {i v : ℝ} (hi : 0 < i) (t : ℝ≥0) :
    residual R t = v / i ↔ excess R i v t = 0 := by
  unfold residual excess
  rw [div_eq_div_iff (sub_pos.mpr ((risk_bounds R t).2.trans_lt R.below_one)).ne' hi.ne']
  constructor <;> intro h <;> linarith

/-- For `0 < i`, `0 < v` and `v < i*q`, there is a unique `θ > 0` at which the residual
risk `(q - F θ)/(1 - F θ)` equals `v/i`. Excess cost is negative precisely before `θ` and
positive precisely after `θ` (23). -/
theorem exists_unique_cutoff (R : Risk) {i v : ℝ} (hi : 0 < i) (hv : 0 < v)
    (h : v < i * R.q) : ∃ θ : ℝ≥0, 0 < θ ∧ residual R θ = v / i ∧
      (∀ t, residual R t = v / i ↔ t = θ) ∧
      (∀ t, excess R i v t < 0 ↔ t < θ) ∧ (∀ t, 0 < excess R i v t ↔ θ < t) := by
  have hd : 0 < i - v := by nlinarith [mul_pos hi (sub_pos.mpr R.below_one)]
  have hs : StrictMono (excess R i v) := fun _ _ hh ↦
    add_lt_add_right (mul_lt_mul_of_pos_left (R.increasing hh) hd) _
  have hc : Continuous (excess R i v) := continuous_const.add (continuous_const.mul R.continuous)
  have hlim : Tendsto (excess R i v) atTop (𝓝 (v - i * R.q + (i - v) * R.q)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul R.limit)
  have h0 : excess R i v 0 < 0 := by simpa [excess, R.initial] using sub_neg.mpr h
  have hp : 0 < v - i * R.q + (i - v) * R.q := by nlinarith [mul_pos hv (sub_pos.mpr R.below_one)]
  obtain ⟨b, hb⟩ := (hlim.eventually_const_lt hp).exists
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := b) bot_le hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, hb.le⟩)
  refine ⟨θ, hs.lt_iff_lt.mp (hθ ▸ h0 : excess R i v 0 < excess R i v θ),
    (residual_eq_iff R hi θ).2 hθ, ?_, ?_, ?_⟩
  · intro t; rw [residual_eq_iff R hi, ← hθ, hs.injective.eq_iff]
  · intro t; rw [← hθ, hs.lt_iff_lt]
  · intro t; rw [← hθ, hs.lt_iff_lt]

private lemma cdf_right_limit (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ≥0) :
    Tendsto (fun y ↦ μ (Iic y)) (𝓝[>] x) (𝓝 (μ (Iic x))) := by
  have hi : (⋂ y > x, Iic y) = Iic x := by
    ext z
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro h
      by_contra! hx
      obtain ⟨y, hy, hy'⟩ := exists_between hx
      exact hy'.not_ge (h y hy)
    · exact fun h y hy ↦ h.trans hy.le
  rw [← hi]
  exact tendsto_measure_biInter_gt (fun _ _ ↦ measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ h ↦ Iic_subset_Iic.mpr h) ((exists_gt x).imp fun _ h ↦ ⟨h, measure_ne_top _ _⟩)

-- For t < y < θ choose a level strictly between -g y and -g t where the masses agree.
-- Its superlevel set lies between [0,t] and [0,y]; then take y down to t.
private lemma cdf_eq_before_of_level_eq {g : ℝ≥0 → ℝ} (hg : StrictMono g) {θ : ℝ≥0}
    (hθ : g θ = 0) {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hdom : ∀ t < θ, μ (Iic t) ≤ ν (Iic t))
    (he : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      μ {t | s ≤ max (-g t) 0} = ν {t | s ≤ max (-g t) 0}) :
    ∀ t < θ, μ (Iic t) = ν (Iic t) := by
  intro t ht
  apply le_antisymm (hdom t ht)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (cdf_right_limit μ t)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with y hty hyθ
  have hy : 0 < -g y := neg_pos.mpr ((hg hyθ).trans_eq hθ)
  let I := Ioo (-g y) (-g t)
  have hI : 0 < volume I := (Measure.measure_Ioo_pos _).2 (neg_lt_neg (hg hty))
  have hall := (ae_restrict_iff' measurableSet_Ioi).mp he
  have hp : ∀ᵐ s ∂volume.restrict I, 0 < s →
      μ {x | s ≤ max (-g x) 0} = ν {x | s ≤ max (-g x) 0} := ae_restrict_of_ae hall
  obtain ⟨s, hs, eqs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI.ne' hp
  have hspos := hy.trans hs.1
  calc
    ν (Iic t) ≤ ν {x | s ≤ max (-g x) 0} := measure_mono fun x hx ↦
      (hs.2.le.trans (neg_le_neg (hg.monotone hx))).trans (le_max_left _ _)
    _ = μ {x | s ≤ max (-g x) 0} := (eqs hspos).symm
    _ ≤ μ (Iic y) := measure_mono fun x hx ↦ by
      change s ≤ max (-g x) 0 at hx
      have h := (le_max_iff.mp hx).resolve_right hspos.not_ge
      exact (hg.lt_iff_lt.mp (show g x < g y by linarith [hs.1])).le

private lemma front_loaded_comparison (R : Risk) {i v : ℝ} {θ : ℝ≥0} (hvi : v < i)
    (hθ : excess R i v θ = 0) {μ ν : Measure ℝ≥0} (hm : Admissible μ) (hn : Admissible ν)
    (hdom : ∀ t < θ, μ (Iic t) ≤ ν (Iic t)) (hstop : ∀ᵐ t ∂ν, t ≤ θ) :
    cost R i v ν ≤ cost R i v μ ∧ (cost R i v μ ≤ cost R i v ν →
      (∀ᵐ t ∂μ, t ≤ θ) ∧ ∀ t < θ, μ (Iic t) = ν (Iic t)) := by
  let := finite_of_admissible hm
  let := finite_of_admissible hn
  let g := excess R i v
  let B := fun t ↦ max (-g t) 0
  have hB (t : ℝ≥0) : 0 ≤ B t := le_max_right _ _
  have hgi : StrictMono g := fun _ _ hh ↦
    add_lt_add_right (mul_lt_mul_of_pos_left (R.increasing hh) (sub_pos.mpr hvi)) _
  have hc : Continuous g := continuous_const.add (continuous_const.mul R.continuous)
  have hint (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] : Integrable B ρ :=
    (integrable_excess R i v ρ).neg.sup (integrable_zero _ _ _)
  have hlevel (s : ℝ) (hs : 0 < s) : μ {t | s ≤ B t} ≤ ν {t | s ≤ B t} := by
    have he : {t | s ≤ B t} = {t | g t ≤ -s} := by
      ext t
      change s ≤ max (-g t) 0 ↔ g t ≤ -s
      rw [le_max_iff, or_iff_left hs.not_ge]
      constructor <;> intro hh <;> linarith
    rw [he]
    by_cases h0 : g 0 ≤ -s
    · obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := θ)
        bot_le hc.continuousOn (show -s ∈ Icc _ _ from
          ⟨h0, by change -s ≤ excess R i v θ; linarith⟩)
      have hset : {t | g t ≤ -s} = Iic x := by ext t; rw [← hx]; exact hgi.le_iff_le
      rw [hset]
      apply hdom
      apply hgi.lt_iff_lt.mp
      change g x < excess R i v θ
      linarith
    · have hset : {t | g t ≤ -s} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact h0 ((hgi.monotone (show 0 ≤ t from bot_le)).trans ht)
      simp [hset]
  have hcav (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] :
      ENNReal.ofReal (∫ t, B t ∂ρ) = ∫⁻ s in Ioi (0 : ℝ), ρ {t | s ≤ B t} := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint ρ) (Eventually.of_forall hB)]
    exact lintegral_eq_lintegral_meas_le ρ (Eventually.of_forall hB) (hint ρ).aemeasurable
  have hbenefit : ∫ t, B t ∂μ ≤ ∫ t, B t ∂ν := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hB)).mp
    rw [hcav, hcav]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hlevel s hs)
  have heq : ∫ t, g t ∂ν = -(∫ t, B t ∂ν) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hstop] with t ht
    have ht' : g t ≤ 0 := (hgi.monotone ht).trans hθ.le
    simp [B, max_eq_left (neg_nonneg.mpr ht')]
  have hle : -(∫ t, B t ∂μ) ≤ ∫ t, g t ∂μ := by
    rw [← integral_neg]
    exact integral_mono (hint μ).neg (integrable_excess R i v μ)
      (fun t ↦ neg_le.mp (le_max_left (-g t) 0))
  constructor
  · unfold cost
    change _ + (∫ t, g t ∂ν) ≤ _ + (∫ t, g t ∂μ)
    linarith
  intro hh
  change _ + (∫ t, g t ∂μ) ≤ _ + (∫ t, g t ∂ν) at hh
  have hbe : (∫ t, B t ∂μ) = ∫ t, B t ∂ν := by linarith
  constructor
  · have heqμ : (fun t ↦ -B t) =ᵐ[μ] g := by
      apply (integral_eq_iff_of_ae_le (hint μ).neg (integrable_excess R i v μ)
        (Eventually.of_forall (fun t ↦ neg_le.mp (le_max_left (-g t) 0)))).mp
      change (∫ t, -B t ∂μ) = ∫ t, g t ∂μ
      rw [integral_neg]; linarith
    filter_upwards [heqμ] with t ht
    apply hgi.le_iff_le.mp
    change g t ≤ excess R i v θ
    rw [hθ, ← ht]
    exact neg_nonpos.mpr (hB t)
  · apply cdf_eq_before_of_level_eq hgi hθ hdom
    apply ae_eq_of_ae_le_of_lintegral_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hlevel s hs)
    · rw [← hcav]; exact ENNReal.ofReal_ne_top
    · exact (show Antitone (fun s : ℝ ↦ ν {t | s ≤ B t}) from
        fun _ _ h ↦ measure_mono fun _ ht ↦ h.trans ht).measurable.aemeasurable
    · rw [← hcav, ← hcav, hbe]

/-- Let `v < i`, so that the excess cost `excess R i v` is continuous and strictly
increasing, and let it vanish at `θ`. Assume `Admissible μ` and `Admissible ν` (mass at most
one), `μ (Iic t) ≤ ν (Iic t)` for every `t < θ`, and `t ≤ θ` for `ν`-almost every `t`. Then
`cost R i v ν ≤ cost R i v μ`: a law `ν` which puts at least as much mass as `μ` in every
initial interval before `θ` and none after `θ` has no greater cost. The competitor `μ` may
put mass after `θ`. -/
theorem cost_le_of_front_loaded (R : Risk) {i v : ℝ} {θ : ℝ≥0} (hvi : v < i)
    (hθ : excess R i v θ = 0) {μ ν : Measure ℝ≥0} (hm : Admissible μ) (hn : Admissible ν)
    (hdom : ∀ t < θ, μ (Iic t) ≤ ν (Iic t)) (hstop : ∀ᵐ t ∂ν, t ≤ θ) :
    cost R i v ν ≤ cost R i v μ := by
  exact (front_loaded_comparison R hvi hθ hm hn hdom hstop).1

/-- CDF on the real clock. On nonnegative times this is the mass in `[0,t]`; before
zero it vanishes, so that an unbounded law may have an atom at zero. -/
noncomputable def scheduledBy (μ : Measure ℝ≥0) (t : ℝ) : ℝ :=
  if 0 ≤ t then μ.real (Iic t.toNNReal) else 0

/-- Right-derivative variant of (21): `μ univ ≤ 1`, `μ {0} = 0`, and the CDF `C` is
continuous on `{t | 0 ≤ t ∧ 0 < S t}`. At each such `t` its right derivative `d` exists
and satisfies `d ≤ (u/S t)*(1-C t)`. Unlike ordinary differentiability, this permits a corner. -/
def BoundedLaw (u : ℝ) (S : ℝ → ℝ) (μ : Measure ℝ≥0) : Prop :=
  Admissible μ ∧ μ {0} = 0 ∧
  ContinuousOn (scheduledBy μ) {x | 0 ≤ x ∧ 0 < S x} ∧
  ∀ x, 0 ≤ x → 0 < S x → ∃ d, HasDerivWithinAt (scheduledBy μ) d (Ici x) x ∧
    d ≤ u / S x * (1 - scheduledBy μ x)

/-- For `0 ≤ u` and any `S : ℝ → ℝ`, no scheduled vaccination satisfies the finite-capacity
bound, including at zero: the zero law is right-derivative admissible, `BoundedLaw u S 0`. -/
theorem bounded_zero {u : ℝ} (hu : 0 ≤ u) (S : ℝ → ℝ) : BoundedLaw u S 0 := by
  have hz : scheduledBy 0 = fun _ ↦ 0 := by funext t; simp [scheduledBy]
  refine ⟨by simp [Admissible], by simp, ?_, ?_⟩
  · rw [hz]; exact continuousOn_const
  · intro x _ hx
    rw [hz]
    exact ⟨0, hasDerivWithinAt_const x (Ici x) (0 : ℝ), by simpa using div_nonneg hu hx.le⟩

private lemma cdf_comparison {f b k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) (h0 : f 0 ≤ b 0)
    (hsub : ∀ x ∈ Ico 0 T, ∃ d, HasDerivWithinAt f d (Ici x) x ∧ d ≤ k x * (1 - f x))
    (hsat : ∀ x ∈ Ico 0 T, HasDerivWithinAt b (k x * (1 - b x)) (Ici x) x)
    (hk : ∀ x ∈ Ico 0 T, 0 ≤ k x) : f T ≤ b T := by
  suffices H : ∀ ε > 0, f T ≤ b T + ε * T by
    by_contra! hh
    have he : 0 < (f T - b T) / (T + 1) := div_pos (sub_pos.mpr hh) (by linarith)
    have hh' := H _ he
    have heq := div_mul_cancel₀ (f T - b T) (show T + 1 ≠ 0 by linarith)
    nlinarith
  intro ε hε
  choose d hd hle using hsub
  let D (x : ℝ) := if hx : x ∈ Ico 0 T then d x hx else 0
  apply image_le_of_deriv_right_lt_deriv_boundary' (f' := D) (B := fun x ↦ b x + ε * x)
    (B' := fun x ↦ k x * (1 - b x) + ε) hf _ (by simpa)
    (hb.add (continuousOn_const.mul continuousOn_id)) _ _ (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
  · intro x hx
    simpa only [D, dite_eq_left hx] using hd x hx
  · intro x hx
    simpa only [Pi.add_def, mul_one, id_eq] using
      (hsat x hx).add ((hasDerivWithinAt_id x (Ici x)).const_mul ε)
  · intro x hx heq
    simp only [D, dite_eq_left hx]
    have hbx : b x ≤ f x := by rw [heq]; linarith [mul_nonneg hε.le hx.1]
    linarith [(hle x hx).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hbx 1) (hk x hx))]

/-- Exogenous finite capacity: a rate `u` and a susceptible fraction `S` with `0 < u`,
`0 < S 0`, `0 ≤ S x` for `x ≥ 0`, and `0 < S y → 0 < S x` for `0 ≤ x ≤ y` (positivity of
`S` is an initial interval). The remaining fraction `survival` represents `exp (-∫ u/S)`:
`survival 0 = 1`, `survival` is continuous on `ℝ` and antitone and nonnegative on `[0, ∞)`,
and `0 < survival x ↔ 0 < S x` for `x ≥ 0`. Where `x ≥ 0` and `S x > 0`, it satisfies the
right-derivative law: its derivative within `[x, ∞)` at `x` is `-(u/S x)*survival x`. So
the scalar linear ODE holds up to depletion, and `survival` tends continuously to zero there
(the divergent cumulative capacity in Appendix C). No vaccination law, optimizer, or
expected-cost inequality is an input. -/
structure Capacity where
  u : ℝ
  positive : 0 < u
  S : ℝ → ℝ
  initial_pos : 0 < S 0
  earlier : ∀ {x y}, 0 ≤ x → x ≤ y → 0 < S y → 0 < S x
  nonneg : ∀ x, 0 ≤ x → 0 ≤ S x
  survival : ℝ → ℝ
  initial : survival 0 = 1
  continuous : Continuous survival
  decreasing : AntitoneOn survival (Ici 0)
  remaining : ∀ x, 0 ≤ x → 0 ≤ survival x
  live : ∀ x, 0 ≤ x → (0 < survival x ↔ 0 < S x)
  ode : ∀ x, 0 ≤ x → 0 < S x → HasDerivWithinAt survival
    (-(u / S x) * survival x) (Ici x) x

/-- The stopped Stieltjes CDF has value `1 - K.survival (min t θ)` at time `t ≥ 0`.
It uses full capacity up to `θ` and holds the scheduled fraction constant thereafter. -/
noncomputable def profile (K : Capacity) (θ : ℝ≥0) : StieltjesFunction ℝ≥0 where
  toFun t := 1 - K.survival (min (t : ℝ) (θ : ℝ))
  mono' := fun a b hab ↦ sub_le_sub_left (K.decreasing
    (le_min a.coe_nonneg θ.coe_nonneg) (le_min b.coe_nonneg θ.coe_nonneg)
    (min_le_min_right _ (show (a : ℝ) ≤ b from hab))) _
  right_continuous' _ := ((continuous_const.sub (K.continuous.comp
    (NNReal.continuous_coe.min continuous_const))).continuousAt).continuousWithinAt

/-- The Stieltjes law of the maximal-rate, stopped schedule, not an optimizer by definition. -/
noncomputable def stopped (K : Capacity) (θ : ℝ≥0) : Measure ℝ≥0 := (profile K θ).measure

private lemma profile_tendsto_atBot (K : Capacity) (θ : ℝ≥0) :
    Tendsto (profile K θ) atBot (𝓝 0) := by
  have hzero : profile K θ 0 = 0 := by
    change 1 - K.survival (min ((0 : ℝ≥0) : ℝ) θ) = 0
    rw [NNReal.coe_zero, min_eq_left θ.coe_nonneg, K.initial, sub_self]
  rw [atBot_eq_pure_of_isBot (isBot_bot : IsBot (0 : ℝ≥0)), ← hzero]
  exact tendsto_pure_nhds _ _

private lemma stopped_Iic (K : Capacity) (θ t : ℝ≥0) :
    stopped K θ (Iic t) = ENNReal.ofReal (1 - K.survival (min (t : ℝ) θ)) := by
  have h := (profile K θ).measure_Iic (profile_tendsto_atBot K θ) t
  rw [sub_zero] at h
  change (profile K θ).measure (Iic t) = ENNReal.ofReal (profile K θ t)
  exact h

private lemma stopped_univ (K : Capacity) (θ : ℝ≥0) :
    stopped K θ univ = ENNReal.ofReal (1 - K.survival θ) := by
  have hlim : Tendsto (profile K θ) atTop (𝓝 (1 - K.survival θ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop θ] with x hx
    change 1 - K.survival θ = 1 - K.survival (min (x : ℝ) θ)
    rw [min_eq_right (show (θ : ℝ) ≤ x from hx)]
  have h := (profile K θ).measure_univ (profile_tendsto_atBot K θ) hlim
  simpa only [stopped, sub_zero] using h

private lemma stopped_cdf (K : Capacity) (θ : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    scheduledBy (stopped K θ) x = 1 - K.survival (min x θ) := by
  rw [scheduledBy, ite_eq_left hx, Measure.real, stopped_Iic, Real.coe_toNNReal _ hx,
    ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr ((K.decreasing le_rfl (le_min hx θ.coe_nonneg)
    (le_min hx θ.coe_nonneg)).trans_eq K.initial)

/-- Before the cutoff and depletion, the right derivative of the stopped CDF equals
the full rate in (22). This is a statement about the right-derivative bounded model. -/
theorem stopped_saturates (K : Capacity) {θ : ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (ht : x < θ) (hS : 0 < K.S x) : HasDerivWithinAt (scheduledBy (stopped K θ))
      (K.u / K.S x * (1 - scheduledBy (stopped K θ) x)) (Ici x) x := by
  have hd := (K.ode x hx hS).const_sub (1 : ℝ)
  rw [stopped_cdf K θ hx, min_eq_left ht.le, sub_sub_cancel]
  apply (show HasDerivWithinAt (fun y ↦ 1 - K.survival y)
    (K.u / K.S x * K.survival x) (Ici x) x by simpa using hd).congr_of_eventuallyEq_of_mem _ le_rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with y hy hy'
  rw [stopped_cdf K θ (hx.trans hy), min_eq_left (le_of_lt hy')]

/-- The stopped law is admissible for the right-derivative variant of (21), including at
its switch. It need not be two-sided differentiable there. -/
theorem stopped_bounded (K : Capacity) (θ : ℝ≥0) : BoundedLaw K.u K.S (stopped K θ) := by
  have hm : Admissible (stopped K θ) := by
    unfold Admissible
    rw [stopped_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    linarith [K.remaining θ θ.coe_nonneg]
  have hzero := stopped_Iic K θ 0
  have hsing : stopped K θ {0} = 0 := by
    rw [show Iic (0 : ℝ≥0) = {0} from Iic_bot] at hzero
    simpa [min_eq_left θ.coe_nonneg, K.initial] using hzero
  refine ⟨hm, hsing, ?_, ?_⟩
  · apply ((continuous_const.sub (K.continuous.comp
      (continuous_id.min (continuous_const (y := (θ : ℝ)))))).continuousOn).congr
    exact fun t ht ↦ stopped_cdf K θ ht.1
  · intro x hx hS
    by_cases ht : x < θ
    · exact ⟨_, stopped_saturates K hx ht hS, le_rfl⟩
    · have hθx := le_of_not_gt ht
      refine ⟨0, (hasDerivWithinAt_const x (Ici x) (1 - K.survival θ)).congr_of_mem ?_ le_rfl, ?_⟩
      · intro y hy
        rw [stopped_cdf K θ (hx.trans hy), min_eq_right (hθx.trans hy)]
      · rw [stopped_cdf K θ hx, min_eq_right hθx, sub_sub_cancel]
        exact mul_nonneg (div_nonneg K.positive.le hS.le) (K.remaining θ θ.coe_nonneg)

/-- The mass actually scheduled is strictly less than one if the cutoff precedes
depletion. If depletion is at or before the cutoff (including equality), the left
limit at depletion and the mass scheduled by the end are both one; there is no final atom. -/
theorem stopped_endpoints (K : Capacity) (θ : ℝ≥0) :
    (0 < K.S θ → (stopped K θ).real univ = scheduledBy (stopped K θ) θ ∧
      (stopped K θ).real univ < 1) ∧
    (∀ z : ℝ≥0, z ≤ θ → K.S z = 0 →
      Tendsto (scheduledBy (stopped K θ)) (𝓝[<] (z : ℝ)) (𝓝 1) ∧ (stopped K θ).real univ = 1) := by
  have hm : (stopped K θ).real univ = 1 - K.survival θ := by
    rw [Measure.real, stopped_univ, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr ((K.decreasing le_rfl θ.coe_nonneg θ.coe_nonneg).trans_eq K.initial)
  constructor
  · intro hs
    rw [hm, stopped_cdf K θ θ.coe_nonneg, min_self]
    exact ⟨rfl, by linarith [(K.live θ θ.coe_nonneg).2 hs]⟩
  · intro z hz hs
    have hzero : K.survival z = 0 := le_antisymm (not_lt.mp fun hh ↦
      (lt_irrefl 0) (hs ▸ (K.live z z.coe_nonneg).1 hh)) (K.remaining z z.coe_nonneg)
    have hθ : K.survival θ = 0 := le_antisymm
      ((K.decreasing z.coe_nonneg θ.coe_nonneg hz).trans_eq hzero) (K.remaining θ θ.coe_nonneg)
    have hzpos : 0 < (z : ℝ) := by
      rcases z.coe_nonneg.lt_or_eq with hp | heq
      · exact hp
      · exfalso; rw [← heq] at hs; linarith [K.initial_pos]
    refine ⟨?_, by simp [hm, hθ]⟩
    have hlim := ((continuous_const (y := (1 : ℝ))).sub K.continuous).continuousAt (x := (z : ℝ))
    apply Tendsto.congr' _ (show Tendsto (fun y ↦ 1 - K.survival y)
      (𝓝[<] (z : ℝ)) (𝓝 1) by
        simpa [Pi.sub_def, hzero] using hlim.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hzpos)] with y hy hy'
    have hyθ : y ≤ (θ : ℝ) := (le_of_lt hy).trans (show (z : ℝ) ≤ θ from hz)
    simp only [stopped_cdf K θ (le_of_lt hy'), min_eq_left hyθ]

private lemma stopped_dominates (K : Capacity) (θ : ℝ≥0) {μ : Measure ℝ≥0}
    (hm : BoundedLaw K.u K.S μ) {t : ℝ≥0} (ht : t < θ) :
    μ (Iic t) ≤ stopped K θ (Iic t) := by
  by_cases hs : 0 < K.S t
  · let := finite_of_admissible hm.1
    let := finite_of_admissible (stopped_bounded K θ).1
    have live : Icc 0 (t : ℝ) ⊆ {x | 0 ≤ x ∧ 0 < K.S x} :=
      fun x hx ↦ ⟨hx.1, K.earlier hx.1 hx.2 hs⟩
    have hstart : scheduledBy μ 0 = 0 := by
      simp [scheduledBy, Measure.real, show Iic (0 : ℝ≥0) = {0} from Iic_bot, hm.2.1]
    have hh := cdf_comparison (f := scheduledBy μ) (b := scheduledBy (stopped K θ))
      (k := fun x ↦ K.u / K.S x) t.coe_nonneg (hm.2.2.1.mono live)
      ((stopped_bounded K θ).2.2.1.mono live) (by rw [hstart]; simp [scheduledBy])
      (fun x hx ↦ hm.2.2.2 x hx.1 (live (Ico_subset_Icc_self hx)).2)
      (fun x hx ↦ stopped_saturates K hx.1 (hx.2.trans ht) (live (Ico_subset_Icc_self hx)).2)
      (fun _ hx ↦ div_nonneg K.positive.le (live (Ico_subset_Icc_self hx)).2.le)
    have hh' : μ.real (Iic t) ≤ (stopped K θ).real (Iic t) := by simpa [scheduledBy] using hh
    rw [← ofReal_measureReal (μ := μ) (s := Iic t),
      ← ofReal_measureReal (μ := stopped K θ) (s := Iic t)]
    exact ENNReal.ofReal_le_ofReal hh'
  · have hz : K.survival t = 0 := le_antisymm (not_lt.mp fun hh ↦ hs ((K.live t t.coe_nonneg).1 hh))
      (K.remaining t t.coe_nonneg)
    rw [stopped_Iic, min_eq_left (show (t : ℝ) ≤ θ from ht.le), hz, sub_zero, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans hm.1

/-- All scheduled mass is on or before the cutoff. This does not assert unit total mass. -/
theorem stopped_ae_le (K : Capacity) (θ : ℝ≥0) : ∀ᵐ t ∂stopped K θ, t ≤ θ := by
  let := finite_of_admissible (stopped_bounded K θ).1
  apply (ae_mem_iff_measure_eq (s := Iic θ) measurableSet_Iic.nullMeasurableSet).2
  rw [stopped_Iic, min_self, stopped_univ]

-- At the cutoff continuity excludes an extra atom if the pool is positive. Otherwise
-- the mass already tends to one from the left, so the unit-mass bound excludes it.
private lemma stopped_eq_of_optimal (K : Capacity) {θ : ℝ≥0} (hθ : 0 < θ)
    {μ : Measure ℝ≥0} (hm : BoundedLaw K.u K.S μ) (hμ : ∀ᵐ t ∂μ, t ≤ θ)
    (hpre : ∀ t < θ, μ (Iic t) = stopped K θ (Iic t)) : μ = stopped K θ := by
  let := finite_of_admissible hm.1
  let := finite_of_admissible (stopped_bounded K θ).1
  have hθr : 0 < (θ : ℝ) := hθ
  have hleft : scheduledBy μ =ᶠ[𝓝[<] (θ : ℝ)] scheduledBy (stopped K θ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hθr)] with x hlt hx
    have hx' : x.toNNReal < θ := by
      change (x.toNNReal : ℝ) < θ
      rwa [Real.coe_toNNReal _ (le_of_lt hx)]
    simp only [scheduledBy, ite_eq_left (le_of_lt hx), Measure.real, hpre _ hx']
  have hend : scheduledBy μ θ = scheduledBy (stopped K θ) θ := by
    by_cases hs : 0 < K.S θ
    · have hc (ρ : Measure ℝ≥0) (hb : BoundedLaw K.u K.S ρ) :
          Tendsto (scheduledBy ρ) (𝓝[<] (θ : ℝ)) (𝓝 (scheduledBy ρ θ)) := by
        apply (hb.2.2.1 θ ⟨hθr.le, hs⟩).tendsto.mono_left
        apply le_inf nhdsWithin_le_nhds
        apply le_principal_iff.mpr
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hθr)] with x hx hx'
        exact ⟨le_of_lt hx', K.earlier (le_of_lt hx') (le_of_lt hx) hs⟩
      exact tendsto_nhds_unique (hc μ hm) ((hc _ (stopped_bounded K θ)).congr' hleft.symm)
    · have hz := le_antisymm (not_lt.mp hs) (K.nonneg θ θ.coe_nonneg)
      have hlim := ((stopped_endpoints K θ).2 θ le_rfl hz).1.congr' hleft.symm
      have hge : 1 ≤ scheduledBy μ θ := by
        apply le_of_tendsto hlim
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hθr)] with x hx hx'
        simp only [scheduledBy, ite_eq_left (le_of_lt hx'), ite_eq_left θ.coe_nonneg]
        apply measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal (le_of_lt hx)))
      have hle : scheduledBy μ θ ≤ 1 := by
        simp only [scheduledBy, ite_eq_left θ.coe_nonneg, Measure.real]
        simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
          ((measure_mono (subset_univ _)).trans hm.1)
      have hsur : K.survival θ = 0 := le_antisymm
        (not_lt.mp fun hh ↦ hs ((K.live _ θ.coe_nonneg).1 hh)) (K.remaining _ θ.coe_nonneg)
      rw [le_antisymm hle hge, stopped_cdf K θ θ.coe_nonneg, min_self, hsur, sub_zero]
  have he : μ (Iic θ) = stopped K θ (Iic θ) := by
    have hr : μ.real (Iic θ) = (stopped K θ).real (Iic θ) := by simpa [scheduledBy] using hend
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := stopped K θ), hr]
  apply Measure.ext_of_Iic
  intro t
  rcases lt_or_ge t θ with ht | ht
  · exact hpre t ht
  · have eqend (ρ : Measure ℝ≥0) (hs : ∀ᵐ x ∂ρ, x ≤ θ) : ρ (Iic t) = ρ (Iic θ) := by
      apply measure_congr
      filter_upwards [hs] with x hx
      exact iff_of_true (hx.trans ht) hx
    rw [eqend μ hμ, eqend _ (stopped_ae_le K θ), he]

/-- For `0 < i`, `0 < v` and `v < i*q`, the unique residual-risk crossing `θ` is
positive. The stopped law is right-derivative admissible, and a right-derivative admissible
(`BoundedLaw`) measure `μ` minimizes (4) over that class if and only if `μ = stopped K θ`.
This is a variant of Theorem 1c: the CDF can have a corner at `θ`, unlike a law
differentiable in the literal sense of (21). -/
theorem bounded_optimum (R : Risk) (K : Capacity) {i v : ℝ} (hi : 0 < i) (hv : 0 < v)
    (h : v < i * R.q) : ∃ θ : ℝ≥0, 0 < θ ∧ (∀ t, residual R t = v / i ↔ t = θ) ∧
      BoundedLaw K.u K.S (stopped K θ) ∧ ∀ μ, BoundedLaw K.u K.S μ →
        ((∀ ν, BoundedLaw K.u K.S ν → cost R i v μ ≤ cost R i v ν) ↔ μ = stopped K θ) := by
  obtain ⟨θ, hpos, he, huniq, -, -⟩ := exists_unique_cutoff R hi hv h
  have hb := stopped_bounded K θ
  refine ⟨θ, hpos, huniq, hb, fun μ hm ↦ ?_⟩
  have hvi : v < i := by nlinarith [mul_pos hi (sub_pos.mpr R.below_one)]
  have hzero := (residual_eq_iff R hi θ).mp he
  constructor
  · intro hmin
    obtain ⟨hs, hpre⟩ := (front_loaded_comparison R hvi hzero hm.1 hb.1
      (fun _ ht ↦ stopped_dominates K θ hm ht) (stopped_ae_le K θ)).2 (hmin _ hb)
    exact stopped_eq_of_optimal K hpos hm hs hpre
  · rintro rfl ν hn
    exact cost_le_of_front_loaded R hvi hzero hn.1 hb.1
      (fun _ ht ↦ stopped_dominates K θ hn ht) (stopped_ae_le K θ)

/-- If `0 < i`, `i*q = v` and `μ` satisfies the right-derivative bound with parameters
`u, S`, then `cost μ = cost 0` if and only if `μ = 0`: the initial atom is forbidden.
`never_minimizes` separately gives the minimum-cost inequality. -/
theorem bounded_tie_unique (R : Risk) {u i v : ℝ} {S : ℝ → ℝ} (hi : 0 < i) (h : i * R.q = v)
    {μ : Measure ℝ≥0} (hm : BoundedLaw u S μ) : cost R i v μ = cost R i v 0 ↔ μ = 0 := by
  refine ⟨fun he ↦ ?_, fun he ↦ he ▸ rfl⟩
  obtain ⟨a, -, ha⟩ := (tie_cost R hi h hm.1).2.mp he
  have ha0 : a = 0 := by
    have hh := hm.2.1
    simpa [ha] using hh
  simpa [ha0] using ha

end Domains.Biology.Epidemiology.IndividualVaccinationTiming
