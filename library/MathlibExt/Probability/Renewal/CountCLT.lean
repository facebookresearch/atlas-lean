/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.Process
public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Inversion of a central limit theorem for renewal counts

Use time units in which the linear growth of the epochs has slope one. The two
passage events are complements even when several epochs coincide. Moving thresholds
and the rounding error of at most one are kept explicitly in both directions.
-/

noncomputable section
namespace ProbabilityTheory.RenewalProcess.CountCLT

open MeasureTheory Filter Real Set Topology
open scoped NNReal ENNReal ProbabilityTheory

private abbrev Φ := cdf (gaussianReal 0 1)
private abbrev Z (c u y : ℝ) := (y - u) / (c * √u)
private abbrev B (c x u : ℝ) := u + x * c * √u
private abbrev CLT {I Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (l : Filter I)
    (F : I → Ω → ℝ) := ∀ x : ℝ, Tendsto (fun i ↦ P.real {ω | F i ω ≤ x}) l (𝓝 (Φ x))

private lemma moving {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter I} {F : I → Ω → ℝ} (h : CLT P l F) {f : I → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun i ↦ P.real {ω | F i ω ≤ f i}) l (𝓝 (Φ a)) := by
  have hc := (continuous_cdf_gaussianReal 0 (v := 1) one_ne_zero).continuousAt (x := a)
  rw [tendsto_order]; constructor
  · intro b hb
    obtain ⟨s, hs, hbs⟩ := (hc.tendsto.eventually (eventually_gt_nhds hb)).exists_lt
    filter_upwards [(h s).eventually (eventually_gt_nhds hbs),
      hf.eventually (eventually_gt_nhds hs)]
      with i h₁ h₂ using h₁.trans_le (measureReal_mono fun ω hω ↦ hω.trans h₂.le)
  · intro b hb
    obtain ⟨s, hs, hbs⟩ := (hc.tendsto.eventually (eventually_lt_nhds hb)).exists_gt
    filter_upwards [(h s).eventually (eventually_lt_nhds hbs),
      hf.eventually (eventually_lt_nhds hs)]
      with i h₁ h₂ using lt_of_le_of_lt (measureReal_mono fun ω hω ↦ hω.trans h₂.le) h₁

private lemma index_asymptotics {I : Type*} {l : Filter I} {u v : I → ℝ} {c x : ℝ}
    (hc : 0 < c) (hu : Tendsto u l atTop) (hnear : ∀ᶠ i in l, |v i - B c x (u i)| ≤ 1) :
    Tendsto v l atTop ∧ Tendsto (fun i ↦ Z c (v i) (u i)) l (𝓝 (-x)) ∧
      Tendsto (fun i ↦ 1 / (c * √(v i))) l (𝓝 0) := by
  let e i := v i - B c x (u i)
  have hu₀ := hu.eventually (eventually_gt_atTop 0)
  have hroot := Real.tendsto_sqrt_atTop.comp hu
  have he : Tendsto (fun i ↦ e i / √(u i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hroot :
      Tendsto (fun i ↦ 1 / √(u i)) l (𝓝 0))
    filter_upwards [hnear] with i hi
    simpa only [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] using
      div_le_div_of_nonneg_right hi (Real.sqrt_nonneg (u i))
  have h₁ : Tendsto (fun i ↦ (v i - u i) / √(u i)) l (𝓝 (x * c)) := by
    have hh := (tendsto_const_nhds (x := x * c)).add he
    rw [add_zero] at hh; apply hh.congr'
    filter_upwards [hu₀] with i hi; dsimp [e, B]; field_simp [(Real.sqrt_pos.2 hi).ne']; ring
  have hrat : Tendsto (fun i ↦ v i / u i) l (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add (h₁.div_atTop hroot)
    rw [add_zero] at hh; apply hh.congr'; filter_upwards [hu₀] with i hi
    dsimp only [Function.comp_apply]; rw [div_div, ← sq, Real.sq_sqrt hi.le]
    field_simp; ring
  have hv : Tendsto v l atTop := by
    apply (Tendsto.pos_mul_atTop zero_lt_one hrat hu).congr'
    filter_upwards [hu₀] with i hi; exact div_mul_cancel₀ _ hi.ne'
  have hs : Tendsto (fun i ↦ √(v i) / √(u i)) l (𝓝 1) := by
    simpa only [Real.sqrt_one] using (Real.continuous_sqrt.continuousAt.tendsto.comp hrat).congr'
      (hu₀.mono fun i hi ↦ Real.sqrt_div' _ hi.le)
  refine ⟨hv, ?_, tendsto_const_nhds.div_atTop (Tendsto.pos_mul_atTop hc tendsto_const_nhds
    (Real.tendsto_sqrt_atTop.comp hv))⟩
  have hh := h₁.neg.div ((tendsto_const_nhds (x := c)).mul hs) (by simpa using hc.ne')
  rw [mul_one, neg_div, mul_div_cancel_right₀ _ hc.ne'] at hh
  apply hh.congr'; filter_upwards [hu₀, hv.eventually (eventually_gt_atTop 0)] with i hi hj
  dsimp [Z]; field_simp [(Real.sqrt_pos.2 hi).ne', (Real.sqrt_pos.2 hj).ne']; ring

private lemma z_le {c u a x : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Z c u a ≤ x ↔ a ≤ B c x u := by
  rw [Z, div_le_iff₀ (mul_pos hc (Real.sqrt_pos.2 hu))]; dsimp [B]
  constructor <;> intro h <;> linarith

private lemma dual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ) (C : ℝ → Ω → ℕ) {c : ℝ} (hc : 0 < c)
    (hpass : ∀ u > 0, ∀ n, P.real {ω | C u ω < n} = 1 - P.real {ω | T n ω ≤ u}) :
    CLT P atTop (fun (n : ℕ) ω ↦ Z c n (T n ω)) ↔ CLT P atTop (fun u ω ↦ Z c u (C u ω)) := by
  have refl (x : ℝ) : 1 - Φ (-x) = Φ x := by rw [cdf_gaussianReal_neg]; ring
  constructor
  · intro h x
    let b := B c x
    have hb : Tendsto b atTop atTop :=
      (index_asymptotics (x := x) hc tendsto_id (Eventually.of_forall fun _ : ℝ ↦ by simp [b])).1
    -- The endpoint is included in the count, so use the first integer strictly above it.
    let j (u : ℝ) := ⌊b u⌋₊ + 1
    have hj₁ : ∀ᶠ u in atTop, |(j u : ℝ) - b u| ≤ 1 := by
      filter_upwards [hb.eventually (eventually_ge_atTop 0)] with u hu
      dsimp [j]; rw [Nat.cast_add_one, abs_le]
      constructor <;> linarith [Nat.floor_le hu, Nat.lt_floor_add_one (b u)]
    have hi := index_asymptotics (x := x) hc tendsto_id hj₁
    have hj : Tendsto j atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hb)
    have hmov := moving (P := P) (F := fun u ω ↦ Z c (j u) (T (j u) ω))
      (fun a ↦ (h a).comp hj) hi.2.1
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hmov
    rw [refl] at hlim; apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hb.eventually (eventually_ge_atTop 0)]
      with u hu hbu
    have hjp : 0 < c * √(j u) := mul_pos hc (Real.sqrt_pos.2 (by dsimp [j]; positivity))
    have he : {ω | Z c (j u) (T (j u) ω) ≤ Z c (j u) u} = {ω | T (j u) ω ≤ u} := by
      ext ω; simp only [Set.mem_ofPred_eq, Z, div_le_div_iff_of_pos_right hjp, sub_le_sub_iff_right]
    have hf : {ω | Z c u (C u ω) ≤ x} = {ω | C u ω < j u} := by
      ext ω; simp only [Set.mem_ofPred_eq, z_le hc hu]
      exact (Nat.le_floor_iff hbu).symm.trans Nat.lt_succ_iff.symm
    dsimp only [id_eq]; rw [he, hf, hpass u hu]
  · intro h x
    -- Conversely evaluate the count at the real-valued epoch threshold.
    let u (n : ℕ) := B c x n
    have hi := index_asymptotics (x := x) hc (tendsto_natCast_atTop_atTop (R := ℝ))
      (v := u) (Eventually.of_forall fun _ ↦ by simp [u])
    have hcut : Tendsto (fun n : ℕ ↦ Z c (u n) ((n : ℝ) - 1)) atTop (𝓝 (-x)) := by
      have ht := hi.2.1.sub hi.2.2; rw [sub_zero] at ht
      apply ht.congr; intro n; dsimp [Z]; ring
    have hmov := moving (P := P) (F := fun n ω ↦ Z c (u n) (C (u n) ω))
      (fun a ↦ (h a).comp hi.1) hcut
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hmov
    rw [refl] at hlim; apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hi.1.eventually (eventually_gt_atTop 0)]
      with n hn hu
    have hd := mul_pos hc (Real.sqrt_pos.2 hu)
    have he : {ω | Z c (u n) (C (u n) ω) ≤ Z c (u n) ((n : ℝ) - 1)} = {ω | C (u n) ω < n} := by
      ext ω; simp only [Set.mem_ofPred_eq, Z, div_le_div_iff_of_pos_right hd, sub_le_sub_iff_right]
      rw [le_sub_iff_add_le]; exact_mod_cast Nat.succ_le_iff
    have hf : {ω | Z c n (T n ω) ≤ x} = {ω | T n ω ≤ u n} := by
      ext ω; exact z_le hc (by exact_mod_cast hn)
    rw [he, hf, hpass _ hu]; ring

/-- **Passage between a count and an epoch.** On a path with nonnegative gaps and epochs
$S_n$ tending to infinity, $N(t)<n$ if and only if $t<S_n$ for every $t\ge 0$ and $n\ge 0$.
The count includes every positive-indexed epoch at or before $t$, including ties.

Source: K. Sigman, *Introduction to Renewal Theory II*,
[§1, proof of Theorem 1.1, p. 1](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RT-II.pdf#page=1),
uses the corresponding probability identity. The pathwise statement is verified here. -/
public theorem _root_.ProbabilityTheory.PoissonProcess.count_lt_iff_lt_arrivalTime
    {Ω : Type*} (g : ℕ → Ω → ℝ) (ω : Ω) (hg : ∀ n, 0 ≤ g n ω)
    (hd : Tendsto (fun n ↦ PoissonProcess.arrivalTime g n ω) atTop atTop) (t : ℝ≥0) (n : ℕ) :
    PoissonProcess.count g t ω < n ↔ t < PoissonProcess.arrivalTime g n ω := by
  classical
  obtain ⟨j, _, hj⟩ := hd.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
  rw [PoissonProcess.count_of_gap g t ω hg j hj]
  have hm := PoissonProcess.arrivalTime_mono g ω hg
  exact ⟨fun h ↦ hj.2.trans_le (hm (by omega)),
    fun h ↦ lt_of_not_ge fun hn ↦ h.not_ge ((hm hn).trans hj.1)⟩

/-- **Equivalence of the Gaussian limits for epochs and counts.** Suppose each gap is
almost everywhere measurable and, almost surely, all gaps are nonnegative and the epochs
$S_n$ tend to infinity. Fix $r,s>0$. The epoch fluctuation $(S_n-n/r)/(s\sqrt n)$ has a
standard normal limit if and only if the count fluctuation $(N(t)-rt)/(sr\sqrt{rt})$ does.
Both statements use the CDF at every real threshold; the gaps need not be independent.

Source: K. Sigman, *Introduction to Renewal Theory II*,
[§1, Remark 1, p. 2](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RT-II.pdf#page=2),
for both directions without the renewal assumption. The almost-sure formulation and the exact
$\lfloor b\rfloor+1$ rounding for the closed count threshold are verified here. -/
public theorem _root_.ProbabilityTheory.renewal_epoch_count_clt_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : ℕ → Ω → ℝ) (hg : ∀ n, AEMeasurable (g n) P) (hn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ g n ω)
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n ↦ PoissonProcess.arrivalTime g n ω) atTop atTop)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ x : ℝ, Tendsto (fun n : ℕ ↦ P.real {ω | (PoissonProcess.arrivalTime g n ω - n / r) /
      (s * √n) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x))) ↔
    (∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ((PoissonProcess.count g t ω : ℝ) - r * t) /
      (s * r * √(r * t)) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x))) := by
  let T (n : ℕ) (ω : Ω) := r * PoissonProcess.arrivalTime g n ω
  let C (u : ℝ) := PoissonProcess.count g (u / r).toNNReal
  have ht (u : ℝ) (hu : 0 ≤ u) : ((u / r).toNNReal : ℝ) = u / r :=
    Real.coe_toNNReal _ (div_nonneg hu hr.le)
  have hp (u : ℝ) (hu : 0 < u) (n : ℕ) : P.real {ω | C u ω < n} = 1 - P.real {ω | T n ω ≤ u} := by
    have hE : NullMeasurableSet {ω | T n ω ≤ u} P := nullMeasurableSet_le
      ((Finset.aemeasurable_fun_sum _ fun j _ ↦ hg j).const_mul r) aemeasurable_const
    rw [← probReal_univ (μ := P), ← measureReal_compl₀ hE]; apply measureReal_congr
    filter_upwards [hd, hn] with ω hω hnonneg
    change PoissonProcess.count g (u / r).toNNReal ω < n ↔
      ¬r * PoissonProcess.arrivalTime g n ω ≤ u
    rw [PoissonProcess.count_lt_iff_lt_arrivalTime g ω hnonneg hω _ n, ht u hu.le]
    rw [not_le, div_lt_iff₀ hr, mul_comm r]
  have he (n : ℕ) (ω : Ω) : Z (s * r) n (T n ω) =
      (PoissonProcess.arrivalTime g n ω - n / r) / (s * √n) := by
    dsimp [T, Z]; field_simp
  have hd' := dual P T C (mul_pos hs hr) hp
  simp_rw [CLT, he] at hd'
  constructor
  · intro h x
    have htt : Tendsto (fun t : ℝ≥0 ↦ r * t) atTop atTop :=
      Tendsto.pos_mul_atTop hr tendsto_const_nhds (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have hh := ((hd'.1 h) x).comp htt
    convert hh using 1; funext t; dsimp [C, Z]
    rw [mul_div_cancel_left₀ _ hr.ne', Real.toNNReal_coe]
  · intro h; apply hd'.2; intro x
    have htt : Tendsto (fun u : ℝ ↦ (u / r).toNNReal) atTop atTop :=
      Real.tendsto_toNNReal_atTop_iff.2 (tendsto_id.atTop_div_const hr)
    apply ((h x).comp htt).congr'; filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    dsimp only [Function.comp_apply, C, Z]; rw [ht u hu, show r * (u / r) = u by field_simp]

/-- **Central limit theorem for renewal counts.** For independent, identically distributed
nonnegative gaps of finite positive mean $m$ and finite positive variance $v$, put $r=1/m$.
For every $x\in\mathbb R$, the probability that $(N(t)-rt)/(\sqrt v\,r\sqrt{rt})\le x$
tends to the standard normal distribution function at $x$ as $t$ tends to infinity through
nonnegative real values.

Source: K. Sigman, *Introduction to Renewal Theory II*,
[§1, Theorem 1.1, p. 1](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RT-II.pdf#page=1).
-/
public theorem _root_.ProbabilityTheory.RenewalProcess.count_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : RenewalProcess P) (hv : 0 < Var[p.gap 0; P]) (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ((PoissonProcess.count p.gap t ω : ℝ) - p.rate * t) /
      (√Var[p.gap 0; P] * p.rate * √(p.rate * t)) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h₂ := memLp_two_of_variance_ne_zero (p.measurable_gap 0).aestronglyMeasurable hv.ne'
  let m := ∫ ω, p.gap 0 ω ∂P
  let v := Var[p.gap 0; P]
  let s := √v
  have hm₀ : 0 ≤ m := integral_nonneg (p.gap_nonneg 0)
  have hm := p.meanGap_eq_of_integrable (h₂.integrable (by norm_num))
  have hmp : 0 < m := ENNReal.ofReal_pos.1 (hm ▸ p.meanGap_pos)
  have hr : p.rate = m⁻¹ := by rw [p.rate_eq_inv_toReal_meanGap, hm, ENNReal.toReal_ofReal hm₀]
  have hrp : 0 < p.rate := hr ▸ inv_pos.2 hmp
  have hs : 0 < s := Real.sqrt_pos.2 hv
  apply (renewal_epoch_count_clt_iff p.gap (fun n ↦ (p.measurable_gap n).aemeasurable)
    (ae_of_all _ fun ω n ↦ p.gap_nonneg n ω)
    p.ae_tendsto_arrivalTime hrp hs).1 _ x
  intro a
  let G := gaussianReal 0 v.toNNReal
  let Y (n : ℕ) (ω : Ω) := (√n)⁻¹ * (PoissonProcess.arrivalTime p.gap n ω - n * m)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (MeasurePreserving.id G).hasLaw h₂
    p.indep_gap p.identDistrib_gap
  have hn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have : NullSingletonClass G := nullSingletonClass_gaussianReal hn
  have hb : G (frontier (Iic (a * s))) = 0 := by rw [frontier_Iic, measure_singleton]
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Iic (a * s)) (by change (G.map id) _ = 0; rwa [Measure.map_id])
  change Tendsto (fun n ↦ (P.map (Y n)) (Iic (a * s))) atTop (𝓝 ((G.map id) (Iic (a * s)))) at hh
  rw [Measure.map_id] at hh
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hh
  change Tendsto (fun n ↦ ((P.map (Y n)) (Iic (a * s))).toReal) atTop
    (𝓝 (G.real (Iic (a * s)))) at hlim
  have heq : G.real (Iic (a * s)) = Φ a := by
    rw [← cdf_eq_real]; change cdf (gaussianReal 0 v.toNNReal) _ = _
    rw [cdf_gaussianReal_eq_std _ _ hn, sub_zero, Real.coe_toNNReal _ hv.le]
    change Φ (a * s / s) = Φ a; rw [mul_div_cancel_right₀ _ hs.ne']
  rw [heq] at hlim; apply hlim.congr; intro n
  have hY : AEMeasurable (Y n) P := h.forall_aemeasurable n
  rw [Measure.map_apply_of_aemeasurable hY measurableSet_Iic, measureReal_def]
  congr 2; ext ω; change Y n ω ≤ a * s ↔ _
  rw [hr, div_inv_eq_mul]; dsimp only [Y, Set.mem_ofPred_eq]
  rw [inv_mul_eq_div, mul_comm s, ← div_div, div_le_iff₀ hs]

end ProbabilityTheory.RenewalProcess.CountCLT
