/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.Distributions.Arcsine
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Brownian last zeros

On either side of the origin, avoiding zero on a deterministic interval amounts to comparing the
starting position with the maximum of the subsequent increments toward zero. Reflection replaces
that maximum by an absolute Gaussian; the resulting planar wedge has the arcsine probability.
-/

open Set MeasureTheory Filter Real
open MathlibExt.Probability.Distributions.StdGaussianHyperplane
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable abbrev G := gaussianReal 0 1

private lemma scaled_gaussian (v : ℝ≥0) : G.map (fun x ↦ √(v : ℝ) * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (Real.sq_sqrt v.2)

-- The two boundary lines of the wedge have zero Gaussian mass.
private lemma ae_off_lines (c s : ℝ) (hs : s ≠ 0) :
    ∀ᵐ z : ℝ × ℝ ∂G.prod G, c * z.1 ≠ s * z.2 ∧ c * z.1 ≠ -(s * z.2) := by
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · refine .of_forall fun x ↦ ?_
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h (y : ℝ) : ∀ᵐ z ∂G, z ≠ y := (gaussianReal 0 1).ae_ne y
    filter_upwards [h (c * x / s), h (-(c * x) / s)] with y h₁ h₂
    constructor <;> intro he
    · exact h₁ ((eq_div_iff hs).2 (by linarith))
    · exact h₂ ((eq_div_iff hs).2 (by linarith))
  · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

private lemma gaussian_comparison {a t : ℝ≥0} (ha : 0 < a) (hat : a < t) :
    ((gaussianReal 0 (t - a)).prod (gaussianReal 0 a)) {z : ℝ × ℝ | |z.1| < |z.2|} =
      ENNReal.ofReal (2 / π * arcsin (√((a : ℝ) / t))) := by
  have ht : 0 < (t : ℝ) := ha.trans hat
  have hu : (a : ℝ) / t < 1 := (div_lt_one ht).2 hat
  let θ := arcsin (√((a : ℝ) / t))
  have hθ : 0 < θ := arcsin_pos.2 (sqrt_pos.2 (div_pos ha ht))
  have hθ' : θ < π / 2 := arcsin_lt_pi_div_two.2 (by simpa using (sqrt_lt_sqrt (by positivity) hu))
  have hs : sin θ = √(a : ℝ) / √(t : ℝ) := by
    rw [← Real.sqrt_div (x := (a : ℝ)) a.2 (t : ℝ)]
    exact sin_arcsin (by linarith [sqrt_nonneg ((a : ℝ) / t)]) (by simpa using sqrt_le_sqrt hu.le)
  have hc : cos θ = √((t - a : ℝ≥0) : ℝ) / √(t : ℝ) := by
    rw [← Real.sqrt_div (NNReal.coe_nonneg (t - a)) (t : ℝ), cos_arcsin,
      Real.sq_sqrt (by positivity), NNReal.coe_sub hat.le]
    congr 1
    field_simp
  rw [← scaled_gaussian (t - a), ← scaled_gaussian a, Measure.map_prod_map G G (by fun_prop)
    (by fun_prop), Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))]
  refine (measure_congr ?_).trans ((gaussianReal_prod_wedge hθ hθ').trans (by congr 1; ring))
  filter_upwards [ae_off_lines (cos θ) (sin θ) (by rw [hs]; positivity)] with z hz
  change (|√((t - a : ℝ≥0) : ℝ) * z.1| < |√(a : ℝ) * z.2|) ↔
    ((0 ≤ cos θ * z.1 - sin θ * z.2) ≠ (0 ≤ cos θ * z.1 + sin θ * z.2))
  have hc' : √((t - a : ℝ≥0) : ℝ) = cos θ * √(t : ℝ) :=
    ((eq_div_iff (sqrt_pos.2 ht).ne').1 hc).symm
  have hs' : √(a : ℝ) = sin θ * √(t : ℝ) := ((eq_div_iff (sqrt_pos.2 ht).ne').1 hs).symm
  rw [hc', hs', mul_right_comm (cos θ), mul_right_comm (sin θ),
    abs_mul _ (√(t : ℝ)), abs_mul _ (√(t : ℝ)),
    mul_lt_mul_iff_left₀ (abs_pos.mpr (sqrt_pos.2 ht).ne')]
  generalize cos θ * z.1 = A at hz ⊢
  generalize sin θ * z.2 = D at hz ⊢
  simp only [ne_eq, eq_iff_iff] at hz ⊢
  rcases le_or_gt 0 A with hx | hx <;> rcases le_or_gt 0 D with hy | hy <;>
    first | rw [abs_of_nonneg hx, abs_of_nonneg hy]; grind
          | rw [abs_of_nonneg hx, abs_of_neg hy]; grind
          | rw [abs_of_neg hx, abs_of_nonneg hy]; grind
          | rw [abs_of_neg hx, abs_of_neg hy]; grind

private abbrev inc (B : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (r : ℝ≥0) (ω : Ω) := B (a + r) ω - B a ω

private noncomputable abbrev peak (V : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ω : Ω) := ⨆ r : Icc 0 d, V r ω

/-- **The maximum of a continuous path on an interval is a measurable functional of the path.** For
every $d \ge 0$ there is a map $F$ from the real functions on $[0, \infty)$ to $\mathbb{R}$,
measurable for the product σ-algebra, such that $F(v) = \max_{0 \le r \le d} v(r)$ for every
continuous $v$.

Source: derived here. -/
public lemma peak_factor (d : ℝ≥0) : ∃ F : (ℝ≥0 → ℝ) → ℝ, Measurable F ∧
    ∀ v : ℝ≥0 → ℝ, Continuous v → F v = ⨆ r : Icc 0 d, v r := by
  have : Nonempty (Icc 0 d) := ⟨⟨0, le_rfl, zero_le⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Icc 0 d)
  refine ⟨fun v ↦ ⨆ k, v (q k), Measurable.iSup fun k ↦ measurable_pi_apply _, fun v hv ↦ ?_⟩
  have hb := (isCompact_Icc.bddAbove_image hv.continuousOn : BddAbove (v '' Icc 0 d))
  have hf : BddAbove (range fun r : Icc 0 d ↦ v r) :=
    hb.mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, r.2, rfl⟩)
  have hq' : BddAbove (range fun k ↦ v (q k)) :=
    hb.mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (q k).2, rfl⟩)
  refine le_antisymm (ciSup_le fun k ↦ le_ciSup hf (q k)) (ciSup_le fun r ↦ ?_)
  exact hq.induction_on r (isClosed_le (hv.comp continuous_subtype_val) continuous_const)
    (fun k ↦ le_ciSup hq' k)

private lemma peak_lt (v : ℝ≥0 → ℝ) (hv : Continuous v) (d : ℝ≥0) (x : ℝ) :
    (⨆ r : Icc 0 d, v r) < x ↔ ∀ r ∈ Icc 0 d, v r < x := by
  change sSup (range fun r : Icc 0 d ↦ v r) < x ↔ _
  rw [show (range fun r : Icc 0 d ↦ v ↑r) = v '' Icc 0 d from Set.range_domRestrict _ _]
  exact isCompact_Icc.sSup_lt_iff_of_continuous (nonempty_Icc.2 zero_le) hv.continuousOn x

private lemma neg_interval_prob (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r))
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) (a d : ℝ≥0) (hd : 0 < d) :
    P {ω | ∀ s ∈ Icc a (a + d), B s ω < 0} =
      P {ω | |inc B a d ω| < -B a ω} := by
  let V := inc B a
  have hV := hB.shift a
  have hVm (s) : Measurable (V s) := (hm _).sub (hm _)
  have hVc (ω) : Continuous (fun s ↦ V s ω) :=
    ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨F, hF, hpeak⟩ := peak_factor d
  have hrepr : peak V d = fun ω ↦ F (fun r ↦ V r ω) := funext fun ω ↦ (hpeak _ (hVc ω)).symm
  have hp : Measurable (peak V d) := hrepr ▸ hF.comp (Measurable.of_eval hVm)
  have hi := (hB.toIsPreBrownianReal.indepFun_shift a).comp hF
    (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a))
  have hind : IndepFun (peak V d) (B a) P := hrepr ▸ hi
  have hind' := (hB.toIsPreBrownianReal.indepFun_shift a).comp
    (show Measurable (fun v : ℝ≥0 → ℝ ↦ |v d|) by fun_prop)
    (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a))
  have : IsProbabilityMeasure P := (hB.hasLaw_eval a).isProbabilityMeasure
  have eqmap : P.map (fun ω ↦ (peak V d ω, B a ω)) = P.map (fun ω ↦ (|V d ω|, B a ω)) := by
    rw [hind.map_prod_eq_prod_map_map hp.aemeasurable (hm a).aemeasurable,
      (show IndepFun (fun ω ↦ |V d ω|) (B a) P from hind').map_prod_eq_prod_map_map
        (show Measurable (fun ω ↦ |V d ω|) by fun_prop).aemeasurable (hm a).aemeasurable,
      MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
        hV hVm hVc hd]
  have he (ω) : (∀ s ∈ Icc a (a + d), B s ω < 0) ↔ peak V d ω < -B a ω := by
    rw [peak_lt _ (hVc ω)]
    constructor
    · intro h r hr
      have := h (a + r) ⟨le_add_of_nonneg_right zero_le, add_le_add_right hr.2 _⟩
      dsimp [V, inc]
      linarith
    · intro h s hs
      have hr : s - a ∈ Icc 0 d := ⟨zero_le, tsub_le_iff_right.mpr (by simpa [add_comm] using hs.2)⟩
      have := h (s - a) hr
      dsimp [V, inc] at this
      rw [add_tsub_cancel_of_le hs.1] at this
      linarith
  have hmset : MeasurableSet {z : ℝ × ℝ | z.1 < -z.2} :=
    measurableSet_lt measurable_fst measurable_snd.neg
  have heq := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {z | z.1 < -z.2}) eqmap
  simp only [Measure.map_apply (hp.prodMk (hm a)) hmset,
    Measure.map_apply ((show Measurable (fun ω ↦ |V d ω|) by fun_prop).prodMk (hm a)) hmset] at heq
  exact (congrArg P (Set.ext fun ω ↦ he ω)).trans heq

private lemma neg_set_meas {V : ℝ≥0 → Ω → ℝ} (hm : ∀ r, Measurable (V r))
    (hc : ∀ ω, Continuous (fun r ↦ V r ω)) {a b : ℝ≥0} (hab : a ≤ b) :
    MeasurableSet {ω | ∀ s ∈ Icc a b, V s ω < 0} := by
  obtain ⟨F, hF, he⟩ := peak_factor (b - a)
  have hm' : Measurable fun ω ↦ F (fun r ↦ V (a + r) ω) := hF.comp (Measurable.of_eval fun r ↦ hm _)
  refine (measurableSet_lt hm' (measurable_const (a := (0 : ℝ)))).congr (Set.ext fun ω ↦ ?_)
  change F _ < 0 ↔ _
  have hv : Continuous (fun r ↦ V (a + r) ω) := (hc ω).comp (continuous_const.add continuous_id)
  rw [he _ hv, peak_lt _ hv]
  constructor
  · intro h s hs
    have := h (s - a) ⟨zero_le, tsub_le_tsub_right hs.2 _⟩
    simpa only [add_tsub_cancel_of_le hs.1] using this
  · intro h r hr
    apply h _ ⟨le_add_of_nonneg_right zero_le, ?_⟩
    simpa only [add_tsub_cancel_of_le hab] using (add_le_add_right hr.2 a)

private lemma nozero_split (v : ℝ≥0 → ℝ) (hv : Continuous v) {a b : ℝ≥0} (hab : a ≤ b) :
    (∀ s ∈ Icc a b, v s ≠ 0) ↔ (∀ s ∈ Icc a b, v s < 0) ∨ (∀ s ∈ Icc a b, -v s < 0) := by
  have h (hn : ∀ s ∈ Icc a b, v s ≠ 0) {i j : ℝ≥0} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b)
      (hl : v i ≤ 0) (hr : 0 ≤ v j) : False := by
    obtain ⟨s, hs, he⟩ := isPreconnected_Icc.intermediate_value hi hj hv.continuousOn ⟨hl, hr⟩
    exact hn s hs he
  constructor
  · intro hn
    rcases lt_or_gt_of_ne (hn a (left_mem_Icc.2 hab)) with ha | ha
    · exact Or.inl fun s hs ↦ lt_of_not_ge (h hn (left_mem_Icc.2 hab) hs ha.le)
    · right
      exact fun s hs ↦ neg_lt_zero.mpr (lt_of_not_ge fun hs' ↦
        h hn hs (left_mem_Icc.2 hab) hs' ha.le)
  · rintro (h | h) s hs
    · exact (h s hs).ne
    · exact (neg_lt_zero.mp (h s hs)).ne'

private lemma nozero_Icc (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r))
    (hc : ∀ ω, Continuous fun r ↦ B r ω) {a t : ℝ≥0} (ha : 0 < a) (hat : a < t) :
    P {ω | ∀ s ∈ Icc a t, B s ω ≠ 0} = ENNReal.ofReal (2 / π * arcsin √((a : ℝ) / t)) := by
  let d := t - a
  have hd : 0 < d := tsub_pos_of_lt hat
  have had : a + d = t := add_tsub_cancel_of_le hat.le
  have hn := neg_interval_prob hB hm hc a d hd
  have hp := neg_interval_prob hB.neg (fun r ↦ (hm r).neg) (fun ω ↦ (hc ω).neg) a d hd
  rw [had] at hn hp
  let Y := inc B a d
  have hy (ω) : |inc (-B) a d ω| = |Y ω| := by dsimp [inc, Y]; rw [neg_sub_neg, abs_sub_comm]
  simp only [hy, Pi.neg_apply, neg_neg] at hp
  have hnm : MeasurableSet {ω | ∀ s ∈ Icc a t, -B s ω < 0} :=
    neg_set_meas (V := -B) (fun r ↦ (hm r).neg) (fun ω ↦ (hc ω).neg) hat.le
  have he : {ω | ∀ s ∈ Icc a t, B s ω ≠ 0} =
      {ω | ∀ s ∈ Icc a t, B s ω < 0} ∪ {ω | ∀ s ∈ Icc a t, -B s ω < 0} :=
    Set.ext (fun ω ↦ nozero_split (fun s ↦ B s ω) (hc ω) hat.le)
  have hdj : Disjoint {ω | ∀ s ∈ Icc a t, B s ω < 0} {ω | ∀ s ∈ Icc a t, -B s ω < 0} := by
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    exact (h₁ a (left_mem_Icc.2 hat.le)).not_gt (neg_lt_zero.mp (h₂ a (left_mem_Icc.2 hat.le)))
  have hcj : Disjoint {ω | |Y ω| < -B a ω} {ω | |Y ω| < B a ω} := by
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    change |Y ω| < _ at h₁ h₂
    linarith [abs_nonneg (Y ω)]
  have hym : Measurable Y := (hm _).sub (hm _)
  have hcm : MeasurableSet {ω | |Y ω| < B a ω} := measurableSet_lt (by fun_prop) (hm _)
  rw [he, measure_union hdj hnm, hn, hp, ← measure_union hcj hcm]
  have he' : {ω | |Y ω| < -B a ω} ∪ {ω | |Y ω| < B a ω} = {ω | |Y ω| < |B a ω|} := by
    ext ω
    change |Y ω| < -B a ω ∨ |Y ω| < B a ω ↔ |Y ω| < |B a ω|
    rw [show |B a ω| = max (B a ω) (-B a ω) from abs_eq_max_neg, lt_max_iff, or_comm]
  rw [he']
  have : IsProbabilityMeasure P := (hB.hasLaw_eval a).isProbabilityMeasure
  have hind : IndepFun Y (B a) P := (hB.toIsPreBrownianReal.indepFun_shift a).comp
    (measurable_pi_apply d) (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a))
  have hl := (indepFun_iff_hasLaw_prodMk_prod
    ((hB.shift a).hasLaw_eval d) (hB.hasLaw_eval a)).1 hind
  exact (hl.measure_eq (p := fun z ↦ |z.1| < |z.2|)
    (measurableSet_lt (by fun_prop) (by fun_prop))).trans
    (gaussian_comparison ha hat)

/-- **Last zero before a fixed horizon.** For a real path $B$ on nonnegative times, $g_t$ is the
supremum of its zero times in $[0,t]$, taken as zero if there are none.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§7.4, Example 7.4.3, p. 374](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=382),
for Brownian paths starting at zero. -/
public noncomputable def lastZeroBefore (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sSup (Icc 0 t ∩ {s | B s ω = 0})

omit [MeasurableSpace Ω] in
private lemma lastZero_le (t : ℝ≥0) (ω : Ω) : lastZeroBefore B t ω ≤ t :=
  csSup_le' fun _ hs ↦ hs.1.2

omit [MeasurableSpace Ω] in
private lemma lastZero_lt_iff (hc : ∀ ω, Continuous fun r ↦ B r ω) (t : ℝ≥0) {a : ℝ≥0}
    (ha : 0 < a) (ω : Ω) : lastZeroBefore B t ω < a ↔ ∀ r ∈ Icc a t, B r ω ≠ 0 := by
  let Z := Icc 0 t ∩ {s | B s ω = 0}
  have hb : BddAbove Z := ⟨t, fun _ hs ↦ hs.1.2⟩
  change sSup Z < a ↔ _
  constructor
  · intro h r hr hr0
    exact h.not_ge (hr.1.trans (le_csSup hb (show r ∈ Z from ⟨⟨zero_le, hr.2⟩, hr0⟩)))
  · intro h
    rcases Z.eq_empty_or_nonempty with hz | hz
    · simpa [hz] using ha
    have hcompact : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq (hc ω) continuous_const)
    have hm := hcompact.sSup_mem hz
    exact lt_of_not_ge fun hh ↦ h _ ⟨hh, hm.1.2⟩ hm.2

private lemma measurable_lastZero (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous fun r ↦ B r ω)
    (t : ℝ≥0) : Measurable (lastZeroBefore B t) := by
  apply measurable_of_Iio
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  by_cases h : a ≤ t
  · refine ((neg_set_meas hm hc h).union (neg_set_meas (V := -B) (fun s ↦ (hm s).neg)
      (fun ω ↦ (hc ω).neg) h)).congr (Set.ext fun ω ↦ ?_)
    exact ((lastZero_lt_iff hc t (pos_iff_ne_zero.2 ha) ω).trans
      (nozero_split _ (hc ω) h)).symm
  · have he : lastZeroBefore B t ⁻¹' Iio a = univ := eq_univ_iff_forall.mpr
      fun ω ↦ (lastZero_le t ω).trans_lt (lt_of_not_ge h)
    rw [he]; exact MeasurableSet.univ

private lemma eval_ne_zero (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, B t ω ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht.ne'
  exact (hB.hasLaw_eval t).ae_iff (by fun_prop) |>.2 ((gaussianReal 0 t).ae_ne 0)

/-- **Lévy's arcsine law for the last zero.** Let $B$ be standard real Brownian motion with
continuous paths. At every deterministic time $t>0$, its last zero in $[0,t]$, divided by $t$,
has the standard arcsine distribution.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 7.4.3, (7.4.7), p. 374](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=382).
The example takes $t=1$; the statement here allows every deterministic $t>0$. -/
public theorem IsBrownianReal.hasLaw_lastZero_div (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (hc : ∀ ω, Continuous fun r ↦ B r ω) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (fun ω ↦ (lastZeroBefore B t ω : ℝ) / t) arcsineMeasure P := by
  let g (ω : Ω) : ℝ := (lastZeroBefore B t ω : ℝ) / t
  have hg : Measurable g := (measurable_subtype_coe.comp (measurable_lastZero hm hc t)).div_const _
  have : IsProbabilityMeasure P := (hB.hasLaw_eval t).isProbabilityMeasure
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have : NullSingletonClass arcsineMeasure := ⟨fun x ↦ arcsineMeasure_absolutelyContinuous.1
    (measure_singleton x)⟩
  have hdist (x : ℝ) : P.map g (Iio x) = arcsineMeasure (Iio x) := by
    rw [Measure.map_apply hg measurableSet_Iio, measure_congr (Iio_ae_eq_Iic (μ := arcsineMeasure)),
      ← ofReal_cdf, cdf_arcsineMeasure]
    by_cases hx : x ≤ 0
    · have he : g ⁻¹' Iio x = ∅ := eq_empty_iff_forall_notMem.mpr (fun ω ↦
        not_lt_of_ge (hx.trans (div_nonneg (lastZeroBefore B t ω).2 t.2)))
      simp [he, hx]
    have hx0 := lt_of_not_ge hx
    rcases lt_or_ge x 1 with hx1 | hx1
    · let a : ℝ≥0 := ⟨x * t, mul_nonneg hx0.le t.2⟩
      have ha : 0 < a := mul_pos hx0 ht
      have hat : a < t := (mul_lt_of_lt_one_left (by exact_mod_cast ht) hx1 : x * (t : ℝ) < t)
      have he : g ⁻¹' Iio x = {ω | ∀ r ∈ Icc a t, B r ω ≠ 0} := by
        ext ω
        exact ((div_lt_iff₀ (show (0 : ℝ) < t from ht)).trans (lastZero_lt_iff hc t ha ω))
      rw [he, nozero_Icc hB hm hc ha hat, ite_eq_right hx, ite_eq_left hx1]
      have htR : (t : ℝ) ≠ 0 := (show 0 < (t : ℝ) from ht).ne'
      rw [show (a : ℝ) / t = x from mul_div_cancel_right₀ x htR]
    · have hev : ∀ᵐ ω ∂P, g ω < x := by
        filter_upwards [eval_ne_zero hB ht] with ω hω
        apply lt_of_lt_of_le _ hx1
        apply (div_lt_one (show (0 : ℝ) < t from ht)).2
        exact (lastZero_lt_iff hc t ht ω).2 (by simpa using hω)
      rw [ite_eq_right hx, ite_eq_right hx1.not_gt, ENNReal.ofReal_one]
      exact (mem_ae_iff_prob_eq_one (hg measurableSet_Iio)).1 hev
  refine ⟨hg.aemeasurable, Measure.ext_of_Ici _ _ (fun x ↦ ?_)⟩
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_compl measurableSet_Iio (measure_ne_top _ _), hdist, measure_univ, measure_univ]

/-- **Probability of a zero-free interval.** For standard real Brownian motion with continuous
paths and deterministic $0<a<b$, the chance of avoiding zero throughout $(a,b)$ is
$(2/\pi)\arcsin\sqrt{a/b}$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§7.4, Exercise 7.4.4, p. 375](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=383).
The exercise gives the complementary hitting probability on the closed interval. -/
public theorem IsBrownianReal.measure_noZero_Ioo (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (hc : ∀ ω, Continuous fun r ↦ B r ω) {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) : P {ω | ∀ s ∈ Ioo a b, B s ω ≠ 0} =
      ENNReal.ofReal (2 / π * arcsin √((a : ℝ) / b)) := by
  refine (measure_congr ?_).trans (nozero_Icc hB hm hc ha hab)
  filter_upwards [eval_ne_zero hB ha, eval_ne_zero hB (ha.trans hab)] with ω h₁ h₂
  constructor
  · intro h s hs
    rcases hs.1.eq_or_lt with rfl | h₃
    · exact h₁
    rcases hs.2.eq_or_lt with rfl | h₄
    · exact h₂
    exact h s ⟨h₃, h₄⟩
  · exact fun h s hs ↦ h s ⟨hs.1.le, hs.2.le⟩

/-- **Distribution function of the last Brownian zero.** For a standard real Brownian motion
with continuous paths, a horizon $t>0$, and $0\le u\le1$, the probability that the last zero
by time $t$ is no later than $ut$ is $(2/\pi)\arcsin\sqrt u$. This is the integral of
$1/(\pi\sqrt{x(1 - x)})$ from $0$ to $u$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 7.4.3, (7.4.7), p. 374](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=382).
The example gives the distribution function at unit horizon. -/
public theorem IsBrownianReal.lastZero_cdf (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (hc : ∀ ω, Continuous fun r ↦ B r ω) {t : ℝ≥0} (ht : 0 < t)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    P.real {ω | (lastZeroBefore B t ω : ℝ) ≤ u * t} = 2 / π * arcsin √u ∧
      2 / π * arcsin √u = ∫ x in (0 : ℝ)..u, 1 / (π * √(x * (1 - x))) := by
  have hl := hB.hasLaw_lastZero_div hm hc ht
  have hf : cdf arcsineMeasure u = 2 / π * arcsin √u := by
    rw [cdf_arcsineMeasure]
    rcases hu.1.eq_or_lt with rfl | h₀
    · simp
    rcases hu.2.eq_or_lt with rfl | h₁
    · simp
    · simp [h₀.not_ge, h₁]
  have he : {ω | (lastZeroBefore B t ω : ℝ) ≤ u * t} =
      {ω | (lastZeroBefore B t ω : ℝ) / t ∈ Iic u} := Set.ext fun _ ↦
    (div_le_iff₀ (show 0 < (t : ℝ) from ht)).symm
  refine ⟨?_, ?_⟩
  · rw [he, hl.measureReal_eq (p := fun x ↦ x ∈ Iic u) measurableSet_Iic]
    exact (cdf_eq_real arcsineMeasure u).symm.trans hf
  · rw [← hf, cdf_eq_real, measureReal_def, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo]
    have hA : arcsineMeasure (Iic u) = arcsineMeasure (Ioo 0 u) := by
      have : NullSingletonClass arcsineMeasure := ⟨fun x ↦ arcsineMeasure_absolutelyContinuous.1
        (measure_singleton x)⟩
      apply measure_congr
      filter_upwards [ae_mem_Ioo_arcsineMeasure, arcsineMeasure.ae_ne u] with x hx hxu
      exact ⟨fun h ↦ ⟨hx.1, lt_of_le_of_ne h hxu⟩, fun h ↦ h.2.le⟩
    rw [hA, arcsineMeasure, withDensity_apply _ measurableSet_Ioo,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
        (show Measurable (fun x : ℝ ↦ 1 / (π * √(x * (1 - x)))) by fun_prop).aestronglyMeasurable]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp [arcsinePDFReal, hx.1, hx.2.trans_le hu.2]

end ProbabilityTheory
