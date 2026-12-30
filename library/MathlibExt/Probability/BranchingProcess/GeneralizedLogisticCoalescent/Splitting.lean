/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Sampling
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Distributions.GammaLIntegral
import MathlibExt.Probability.Process.PoissonProcess

/-!
# Splitting a population at deterministic times

Work with nonnegative tests. The exponential clock in each driving step can be scaled to the
holding rate, or restarted after a fixed time on the event that it has not rung.
-/

public section

open MeasureTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

private lemma lintegral_clock_shift {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, (if x < e then f (e - x) else 0) ∂expMeasure 1 =
      ENNReal.ofReal (Real.exp (-x)) * ∫⁻ e, f e ∂expMeasure 1 := by
  let G := fun e ↦ if x < e then f (e - x) else 0
  have hg : Measurable G := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (hf.comp (measurable_id.sub_const x)) measurable_const
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal _).ennreal_ofReal
  change ∫⁻ e, G e ∂volume.withDensity (exponentialPDF 1) =
    _ * ∫⁻ e, f e ∂volume.withDensity (exponentialPDF 1)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg,
    lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ← (measurePreserving_add_left volume x).lintegral_comp (hd.mul hg),
    ← lintegral_const_mul _ (hd.mul hf)]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with e he
  simp only [Pi.mul_apply, G, add_sub_cancel_left]
  rcases lt_or_gt_of_ne he with hn | hp
  · rw [exponentialPDF_of_neg hn, ite_eq_right (by linarith), mul_zero, zero_mul, mul_zero]
  · rw [ite_eq_left (by linarith), exponentialPDF_of_nonneg (by linarith),
      exponentialPDF_of_nonneg hp.le]
    simp only [one_mul, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

private lemma lintegral_clock_scale {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, f (e / q) ∂expMeasure 1 = ENNReal.ofReal q *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * u))) * f u := by
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal _).ennreal_ofReal
  change ∫⁻ e, f (e / q) ∂volume.withDensity (exponentialPDF 1) = _
  have hm : Measurable (fun e : ℝ ↦ f (e / q)) := hf.comp (measurable_id.div_const q)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hm,
    lintegral_comp_mul_left_of_pos hq, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with u hu
  simp only [Pi.mul_apply, mul_div_cancel_left₀ _ hq.ne']
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [exponentialPDF_of_neg (mul_neg_of_pos_of_neg hq hn), zero_mul,
      indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hn.not_gt)]
  · rw [exponentialPDF_of_nonneg (mul_pos hq hp).le, one_mul, one_mul,
      indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hp)]

/-- Let `q > 0`, `s ≥ 0`, and let `f` be a measurable extended nonnegative function. Under the
unit exponential law of `e`, the integral of `f (e / q - s)` over `s < e / q` equals
`exp (-(q * s))` times the full integral of `f (e / q)`. -/
lemma lintegral_held {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, (if s < e / q then f (e / q - s) else 0) ∂expMeasure 1 =
      ENNReal.ofReal (Real.exp (-(q * s))) * ∫⁻ e, f (e / q) ∂expMeasure 1 := by
  have hm : Measurable (fun e : ℝ ↦ f (e / q)) := hf.comp (measurable_id.div_const q)
  rw [mul_comm q s, ← lintegral_clock_shift (mul_nonneg hs hq.le) hm]
  simp only [sub_div, mul_div_cancel_right₀ _ hq.ne', lt_div_iff₀ hq]

variable (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ))

/-- Fix rates `L` and an initial population `A`. Let `F u B ω` be extended nonnegative and
measurable in `(u, ω)` for each `B`. Its integral under `stepLaw L` at the first wait, updated
population, and remaining steps equals the iterated integral against the exponential density of
rate `holdRate L A` on `u > 0`, the law `jumpPMF L A`, and `stepLaw L`. -/
lemma lintegral_first_wait {F : ℝ → Finset (List ℕ) → Steps → ℝ≥0∞}
    (hF : ∀ B, Measurable fun p : ℝ × Steps ↦ F p.1 B p.2) :
    ∫⁻ ω, F ((ω 0).2 / holdRate L A) ((ω 0).1 A) (ctmcShift 1 ω) ∂stepLaw L =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(holdRate L A * u))) *
        (ENNReal.ofReal (holdRate L A) * ∫⁻ B, ∫⁻ ω, F u B ω ∂stepLaw L
          ∂(jumpPMF L A).toMeasure) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let G := fun B e ↦ ∫⁻ ω, F e B ω ∂stepLaw L
  have hg (B) : Measurable (G B) := (hF B).lintegral_prod_right'
  have hu : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hg
  rw [lintegral_first_step L A (f := fun B e ω ↦ F (e / holdRate L A) B ω)
    (fun B ↦ (hF B).comp ((measurable_fst.div_const _).prodMk measurable_snd))]
  change ∫⁻ B, ∫⁻ e, G B (e / holdRate L A) ∂expMeasure 1 ∂(jumpPMF L A).toMeasure = _
  simp_rw [lintegral_clock_scale (holdRate_pos L A) (hg _)]
  rw [lintegral_const_mul _ (measurable_of_countable _)]
  have hprod : Measurable (Function.uncurry fun B u ↦
      ENNReal.ofReal (Real.exp (-(holdRate L A * u))) * G B u) := by
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg).ennreal_ofReal.mul hu
  rw [lintegral_lintegral_swap hprod.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

namespace Splitting

local notation "Pop" => Finset (List ℕ)

/-- The population at a time after the start, from an arbitrary frontier. Negative arguments
are evaluated at zero. -/
@[expose] noncomputable def atTime (L : ℕ → ℕ → ℝ≥0) (A : Pop) (ω : Steps) (t : ℝ) : Pop :=
  JumpHold.path (holdRate L) A ω t.toNNReal

/-- Fix rates `L` and an initial population `A`. If the real time `s` and driving sequence
`ω` are measurable on a common measurable space, then `x ↦ atTime L A (ω x) (s x)` is measurable,
with negative times evaluated at zero. -/
lemma measurable_atTime {Ω : Type*} [MeasurableSpace Ω] {s : Ω → ℝ} {ω : Ω → Steps}
    (hs : Measurable s) (hω : Measurable ω) :
    Measurable (fun x ↦ atTime L A (ω x) (s x)) :=
  measurable_path L A (measurable_real_toNNReal.comp hs) hω

private noncomputable def afterWait (t u : ℝ) (B : Pop) (ω : Steps) : Pop :=
  if t < u then A else atTime L B ω (t - u)

private lemma measurable_afterWait (t : ℝ) (B : Pop) :
    Measurable (fun p : ℝ × Steps ↦ afterWait L A t p.1 B p.2) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (measurable_atTime L B (measurable_const.sub measurable_fst) measurable_snd)

private lemma atTime_first {ω : Steps} (hω : Tendsto (JumpHold.jumpTime (holdRate L) A ω)
    atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    atTime L A ω t = afterWait L A t ((ω 0).2 / holdRate L A) ((ω 0).1 A) (ctmcShift 1 ω) := by
  obtain ⟨n, hn⟩ := ((hω.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop t).exists
  change t < JumpHold.jumpTime (holdRate L) A ω (n + 1) at hn
  rw [atTime, Real.coe_toNNReal _ ht, ← JumpHold.stateAt_eq_path ht hn,
    JumpHold.stateAt, afterWait]
  split
  · rfl
  next hs =>
    rw [JumpHold.jumpTime_succ_eq] at hn
    have he := sub_nonneg.mpr (le_of_not_gt hs)
    rw [atTime, Real.coe_toNNReal _ he, JumpHold.stateAt_eq_path he (sub_lt_iff_lt_add'.mpr hn)]

/-- Transition applied to a nonnegative test. -/
@[expose] noncomputable def value (L : ℕ → ℕ → ℝ≥0) (A : Pop) (t : ℝ) (f : Pop → ℝ≥0∞) :=
  ∫⁻ ω, f (atTime L A ω t) ∂stepLaw L

/-- For any rates `L`, initial population `A`, and extended nonnegative test `f` on populations,
`value L A t f` is measurable in the real time `t`. -/
lemma measurable_value (f : Pop → ℝ≥0∞) : Measurable fun t ↦ value L A t f := by
  have hm : Measurable (fun p : ℝ × Steps ↦ f (atTime L A p.2 p.1)) :=
    (measurable_of_countable f).comp (measurable_atTime L A measurable_fst measurable_snd)
  exact hm.lintegral_prod_right'

/-- Let `s, t ≥ 0` and suppose the jump times from `A` tend to infinity almost surely
under `stepLaw L`. For a nonnegative test `f`, its integral at `s + t` over paths whose
first jump occurs after `s` equals `exp (−holdRate L A * s) * value L A t f`. -/
theorem held_value (hne : ∀ᵐ ω ∂stepLaw L, Tendsto (JumpHold.jumpTime (holdRate L) A ω)
    atTop atTop) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Pop → ℝ≥0∞) :
    (∫⁻ ω, if s < (ω 0).2 / holdRate L A then f (atTime L A ω (s + t)) else 0 ∂stepLaw L) =
      ENNReal.ofReal (Real.exp (-(holdRate L A * s))) * value L A t f := by
  let q := holdRate L A
  let G := fun B (u : ℝ) ω ↦ f (afterWait L A t u B ω)
  have hg (B) : Measurable (fun p : ℝ × Steps ↦ G B p.1 p.2) :=
    (measurable_of_countable f).comp (measurable_afterWait L A t B)
  have hv : value L A t f = ∫⁻ B, ∫⁻ e, ∫⁻ ω, G B (e / q) ω ∂stepLaw L
      ∂expMeasure 1 ∂(jumpPMF L A).toMeasure := by
    refine Eq.trans ?_ (lintegral_first_step L A (f := fun B e ω ↦ G B (e / q) ω)
      (fun B ↦ (hg B).comp ((measurable_fst.div_const _).prodMk measurable_snd)))
    exact lintegral_congr_ae (hne.mono fun ω hω ↦ congrArg f (atTime_first L A hω ht))
  let H := fun B (e : ℝ) ω ↦ if s < e / q then G B (e / q - s) ω else 0
  have hh (B) : Measurable (fun p : ℝ × Steps ↦ H B p.1 p.2) := by
    have he : Measurable (fun p : ℝ × Steps ↦ p.1 / q) := measurable_fst.div_const _
    exact Measurable.ite (measurableSet_lt measurable_const he)
      ((hg B).comp ((he.sub_const _).prodMk measurable_snd)) measurable_const
  have hw (u : ℝ) (B : Pop) (ω : Steps) :
      afterWait L A (s + t) u B ω = afterWait L A t (u - s) B ω := by
    unfold afterWait
    exact if_congr lt_sub_iff_add_lt'.symm rfl (congrArg (atTime L B ω) (by ring))
  refine Eq.trans ?_ ((lintegral_first_step L A hh).trans ?_)
  · refine lintegral_congr_ae (hne.mono fun ω hω ↦ ?_)
    dsimp only
    rw [atTime_first L A hω (add_nonneg hs ht), hw]
  rw [hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun B ↦ ?_
  have hm : Measurable (fun u ↦ ∫⁻ ω, G B u ω ∂stepLaw L) := (hg B).lintegral_prod_right'
  rw [← lintegral_held (holdRate_pos L A) hs hm]
  refine lintegral_congr fun e ↦ ?_
  unfold H q
  by_cases hw' : s < e / holdRate L A <;> simp [hw']

private lemma jumpTime_add (ω : Steps) (i k : ℕ) :
    JumpHold.jumpTime (holdRate L) A ω (i + k) = JumpHold.jumpTime (holdRate L) A ω i +
      JumpHold.jumpTime (holdRate L) (ctmcJumpChain A ω i) (ctmcShift i ω) k := by
  simp only [JumpHold.jumpTime, Finset.sum_range_add, JumpHold.holdingTime, ctmcJumpChain_shift]
  rfl

/-- For rates `L` and initial population `A`, assume all driving clocks are positive and the
jump times tend to infinity. At any real time `t` at or after jump `i`, the population equals
that obtained by restarting from the chain at index `i` with the steps shifted by `i` and
running for the elapsed time since that jump. -/
lemma atTime_shift {ω : Steps} (hp : ∀ i, 0 < (ω i).2)
    (hne : Tendsto (JumpHold.jumpTime (holdRate L) A ω) atTop atTop)
    {i : ℕ} {t : ℝ} (hi : JumpHold.jumpTime (holdRate L) A ω i ≤ t) :
    atTime L A ω t = atTime L (ctmcJumpChain A ω i) (ctmcShift i ω)
      (t - JumpHold.jumpTime (holdRate L) A ω i) := by
  have hn (j) := (hp j).le
  have ht := (JumpHold.jumpTime_nonneg (holdRate_pos L) hn A i).trans hi
  obtain ⟨j, hj, hj', hj''⟩ := hne.exists_le_lt_succ hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [atTime, atTime, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.mpr hi),
    JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) hn hj' hj'']
  rw [jumpTime_add] at hj'
  rw [Nat.add_assoc, jumpTime_add] at hj''
  rw [JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (ω := ctmcShift i ω)
    (fun n ↦ (hp (i + n)).le) (le_sub_iff_add_le'.mpr hj') (sub_lt_iff_lt_add'.mpr hj''),
    ctmcJumpChain_shift]

private noncomputable def prior {r : ℕ} (u : Fin r → ℝ≥0) (i : ℕ) (ω : Steps) (l : Fin r) :=
  if (u l : ℝ) < JumpHold.jumpTime (holdRate L) A ω i then
    JumpHold.stateAt (holdRate L) i A (u l) ω else ctmcJumpChain A ω i

private lemma measurable_prior {r : ℕ} (u : Fin r → ℝ≥0) (i : ℕ) :
    Measurable[stepPast i] (prior L A u i) := by
  refine @Measurable.of_eval Steps (Fin r) (fun _ ↦ Pop) (stepPast i) _ _ fun l ↦ ?_
  have hm : Measurable[stepPast i] (fun ω : Steps ↦ JumpHold.stateAt (holdRate L) i A (u l) ω) :=
    @measurable_stateAt Steps (stepPast i) (fun _ ↦ A) id L i (fun _ ↦ (u l : ℝ))
      measurable_const measurable_const (fun _ h ↦ measurable_coord_observationFiltration h)
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_jumpTime L A i)) hm
    (measurable_chain A i)

private lemma prior_eq {r : ℕ} (u : Fin r → ℝ≥0) {i : ℕ} {ω : Steps} (hp : ∀ k, 0 < (ω k).2)
    (hu : ∀ l, (u l : ℝ) < JumpHold.jumpTime (holdRate L) A ω (i + 1)) :
    prior L A u i ω = fun l ↦ JumpHold.path (holdRate L) A ω (u l) := by
  funext l
  unfold prior
  split
  · exact JumpHold.stateAt_eq_path (u l).coe_nonneg ‹_›
  next h =>
    exact (JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le)
      (le_of_not_gt h) (hu l)).symm

variable {r : ℕ}

private noncomputable def past (u : Fin r → ℝ≥0) (i : ℕ) (ω : Steps) :=
  (prior L A u i ω, ctmcJumpChain A ω i, JumpHold.jumpTime (holdRate L) A ω i)

private lemma measurable_past (u : Fin r → ℝ≥0) (i : ℕ) : Measurable[stepPast i] (past L A u i) :=
  (measurable_prior L A u i).prodMk ((measurable_chain A i).prodMk (measurable_jumpTime L A i))

private noncomputable def slice (s t : ℝ) (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞)
    (p : (Fin r → Pop) × Pop × ℝ) (ω : Steps) :=
  if p.2.2 ≤ s then
    if s - p.2.2 < (ω 0).2 / holdRate L p.2.1 then
      F p.1 p.2.1 (atTime L p.2.1 ω (s - p.2.2 + t)) else 0
  else 0

private lemma measurable_slice (s t : ℝ) (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞) :
    Measurable (Function.uncurry (slice L s t F)) := by
  let G := fun p : ((Fin r → Pop) × Pop) × ℝ × Steps ↦
    slice L s t F (p.1.1, p.1.2, p.2.1) p.2.2
  have hg : Measurable G := by
    refine measurable_from_prod_countable_right fun p ↦ ?_
    have he : Measurable fun z : ℝ × Steps ↦ (z.2 0).2 / holdRate L p.2 :=
      ((measurable_pi_apply 0).comp measurable_snd).snd.div_const _
    have hd : Measurable fun z : ℝ × Steps ↦ s - z.1 := measurable_const.sub measurable_fst
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (Measurable.ite (measurableSet_lt hd he) ((measurable_of_countable (F p.1 p.2)).comp
        (measurable_atTime L p.2 (hd.add_const t) measurable_snd)) measurable_const)
      measurable_const
  exact hg.comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk
    (measurable_fst.snd.snd.prodMk measurable_snd))

private lemma slice_integral (u : Fin r → ℝ≥0) (i : ℕ) (s t : ℝ)
    (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞) :
    ∫⁻ ω, slice L s t F (past L A u i ω) (ctmcShift i ω) ∂stepLaw L =
      ∫⁻ p, ∫⁻ η, slice L s t F p η ∂stepLaw L ∂(stepLaw L).map (past L A u i) := by
  have hm := measurable_past L A u i
  have hs : Measurable (ctmcShift (ι := Pop) i) := Measurable.of_eval fun k ↦
    measurable_pi_apply (i + k)
  have hf := measurable_slice L s t F
  refine (lintegral_map hf ((hm.mono (stepPast.le i) le_rfl).prodMk hs)).symm.trans ?_
  rw [map_past_shift L hm, lintegral_prod _ hf.aemeasurable]
  rfl

private lemma slice_eq (u : Fin r → ℝ≥0) (i : ℕ) {s t : ℝ} (hu : ∀ k, (u k : ℝ) ≤ s)
    (ht : 0 ≤ t) (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞) {ω : Steps}
    (hp : ∀ k, 0 < (ω k).2) (hne : Tendsto (JumpHold.jumpTime (holdRate L) A ω) atTop atTop) :
    slice L s t F (past L A u i ω) (ctmcShift i ω) =
      if JumpHold.jumpTime (holdRate L) A ω i ≤ s ∧
          s < JumpHold.jumpTime (holdRate L) A ω (i + 1) then
        F (fun k ↦ atTime L A ω (u k)) (atTime L A ω s) (atTime L A ω (s + t)) else 0 := by
  let σ := JumpHold.jumpTime (holdRate L) A ω
  have hi : 0 ≤ σ i := JumpHold.jumpTime_nonneg (holdRate_pos L) (fun k ↦ (hp k).le) _ _
  have he : s - σ i < (ctmcShift i ω 0).2 / holdRate L (ctmcJumpChain A ω i) ↔
      s < σ (i + 1) := by
    rw [sub_lt_iff_lt_add']
    simp [σ, JumpHold.jumpTime, Finset.sum_range_succ, JumpHold.holdingTime, ctmcShift]
  by_cases h : σ i ≤ s ∧ s < σ (i + 1)
  · have hs : 0 ≤ s := hi.trans h.1
    have hw := he.mpr h.2
    unfold σ at h hw
    simp only [slice, past, h, hw, ↓reduceIte, and_self]
    have hx : atTime L A ω s = ctmcJumpChain A ω i := by
      rw [atTime, Real.coe_toNNReal _ hs]
      exact JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) h.1 h.2
    have hy : (fun k ↦ atTime L A ω (u k)) = prior L A u i ω := by
      simp only [atTime, Real.toNNReal_coe]
      exact (prior_eq L A u hp (fun k ↦ (hu k).trans_lt h.2)).symm
    rw [hx, hy, atTime_shift L A hp hne (h.1.trans (le_add_of_nonneg_right ht)),
      add_sub_right_comm]
  · unfold σ at he h
    simp only [slice, past, he]
    split_ifs <;> first | rfl | exact (h (by constructor <;> assumption)).elim

private lemma sum_slices (u : Fin r → ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hu : ∀ k, (u k : ℝ) ≤ s)
    (ht : 0 ≤ t) (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞)
    (hne : ∀ᵐ ω ∂stepLaw L, Tendsto (JumpHold.jumpTime (holdRate L) A ω) atTop atTop) :
    (∫⁻ ω, F (fun k ↦ atTime L A ω (u k)) (atTime L A ω s) (atTime L A ω (s + t)) ∂stepLaw L) =
      ∑' i, ∫⁻ ω, slice L s t F (past L A u i ω) (ctmcShift i ω) ∂stepLaw L := by
  have hm (i) : Measurable fun ω ↦ slice L s t F (past L A u i ω) (ctmcShift i ω) :=
    (measurable_slice L s t F).comp (((measurable_past L A u i).mono (stepPast.le i) le_rfl).prodMk
      (Measurable.of_eval fun k ↦ measurable_pi_apply (i + k)))
  rw [← lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [hne, PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L),
    ae_strictMono_jumpTime L A] with ω hw hp hmono
  obtain ⟨i, _, hi, hi'⟩ := hw.exists_le_lt_succ (a := 0) (x := s)
    (by simpa [JumpHold.jumpTime] using hs)
  rw [tsum_eq_single i, slice_eq L A u i hu ht F hp hw, ite_eq_left (And.intro hi hi')]
  intro j hj
  rw [slice_eq L A u j hu ht F hp hw, ite_eq_right]
  intro he
  rcases lt_or_gt_of_ne hj with h | h
  · exact he.2.not_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans hi)
  · exact hi'.not_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans he.1)

/-- Suppose that from each starting population the jump times tend to infinity almost
surely under `stepLaw L`. For `s, t ≥ 0`, start from `A` and observe the population at
finitely many times in `[0, s]` and at `s`. In the expectation of any nonnegative joint
test, the observation at `s + t` can be integrated using the transition over time `t`
from the population at `s`. -/
theorem markov (hne : ∀ B, ∀ᵐ ω ∂stepLaw L,
    Tendsto (JumpHold.jumpTime (holdRate L) B ω) atTop atTop)
    (u : Fin r → ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hu : ∀ k, (u k : ℝ) ≤ s) (ht : 0 ≤ t)
    (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞) :
    (∫⁻ ω, F (fun k ↦ atTime L A ω (u k)) (atTime L A ω s) (atTime L A ω (s + t)) ∂stepLaw L) =
      ∫⁻ ω, value L (atTime L A ω s) t
        (F (fun k ↦ atTime L A ω (u k)) (atTime L A ω s)) ∂stepLaw L := by
  let G := fun X B (_ : Pop) ↦ value L B t (F X B)
  refine (sum_slices L A u hs hu ht F (hne A)).trans (Eq.trans ?_
    (sum_slices L A u hs hu ht G (hne A)).symm)
  refine tsum_congr fun i ↦ ?_
  rw [slice_integral, slice_integral]
  refine lintegral_congr fun p ↦ ?_
  by_cases h : p.2.2 ≤ s
  · simp only [slice, h, ↓reduceIte]
    rw [held_value L _ (hne _) (sub_nonneg.mpr h) ht (F p.1 p.2.1),
      held_value L _ (hne _) (sub_nonneg.mpr h) ht (G p.1 p.2.1)]
    simp [G, value]
  · simp [slice, h]

end Splitting

end ProbabilityTheory.SizeDependentBranching
