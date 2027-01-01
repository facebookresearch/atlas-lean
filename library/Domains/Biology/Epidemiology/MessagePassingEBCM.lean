/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Stieltjes
import MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolution
import MathlibExt.Probability.Statistics.Survival.CountingProcess

/-!
# Message passing and edge-based non-Markovian SIR

For a degree law of finite positive mean, a susceptible fraction in $[0,1]$, and two
waiting-time densities, the greatest bounded solutions of the two systems exist and agree.
On a probability space carrying the specified independent tree marks, the common trajectories
equal the corresponding cavity and root event probabilities.

## References

* [N. Sherborne, J. C. Miller, K. B. Blyuss and I. Z. Kiss, *Mean-field models for
  non-Markovian epidemics on networks* (§2, Theorem 1)][sherborne2018meanfield].
* [B. Karrer and M. E. J. Newman, *Message passing approach for
  general epidemic models* (Phys. Rev. E 82, 016101)][karrer2010message].
-/

@[expose] public section Model

namespace WantedExt.Biology.MessagePassingEBCMWanted

open MeasureTheory Set
open scoped ENNReal

/-- A probability density for a nonnegative waiting time, extended by zero to negative ages. -/
def IsWaitingDensity (r : ℝ → ℝ) : Prop :=
  Measurable r ∧ Integrable r ∧ (∀ a, 0 ≤ r a) ∧
    (∀ a, a < 0 → r a = 0) ∧ (∫ a, r a) = 1

/-- A degree distribution with finite, positive mean. -/
def IsDegreeLaw (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ Summable p ∧ (∑' k, p k) = 1 ∧
    Summable (fun k : ℕ => (k : ℝ) * p k) ∧ 0 < ∑' k : ℕ, (k : ℝ) * p k

noncomputable def meanDegree (p : ℕ → ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * p k

noncomputable def G₀ (p : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, p k * x ^ k

noncomputable def G₁ (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * p k * x ^ (k - 1)) / meanDegree p

noncomputable def survival (r : ℝ → ℝ) (a : ℝ) : ℝ := ∫ s in Ici a, r s

/-- The hazard rate of `r` at age `a`: `r a / survival r a`, where
`survival r a = ∫ s in Ici a, r s`. -/
noncomputable def hazard (r : ℝ → ℝ) (a : ℝ) : ℝ := r a / survival r a

noncomputable def transmissionDensity (τ q : ℝ → ℝ) (a : ℝ) : ℝ :=
  τ a * survival q a

/-- The message-passing renewal equations with initially susceptible fraction `z`:
`H` is continuous on `[0, ∞)` with `H 0 = 1` and values in `[0, 1]`, and for `t ≥ 0`,
`H t = 1 - ∫ a in 0..t, transmissionDensity τ q a * (1 - z * G₁ p (H (t - a)))`,
`S t = z * G₀ p (H t)`, `R t = ∫ a in 0..t, q a * (1 - S (t - a))`,
and `I t = 1 - S t - R t`. -/
def MPCore (p : ℕ → ℝ) (z : ℝ) (τ q H S I R : ℝ → ℝ) : Prop :=
  ContinuousOn H (Ici 0) ∧ H 0 = 1 ∧
    (∀ t, 0 ≤ t → H t ∈ Icc 0 1) ∧
    ∀ t, 0 ≤ t →
      H t = 1 - ∫ a in (0 : ℝ)..t,
        transmissionDensity τ q a * (1 - z * G₁ p (H (t - a))) ∧
      S t = z * G₀ p (H t) ∧
      R t = ∫ a in (0 : ℝ)..t, q a * (1 - S (t - a)) ∧
      I t = 1 - S t - R t

/-- The greatest bounded message-passing solution: `MPCore` holds, and every other
`MPCore` solution has `H' t ≤ H t` for all `t ≥ 0`. -/
def IsMP (p : ℕ → ℝ) (z : ℝ) (τ q H S I R : ℝ → ℝ) : Prop :=
  MPCore p z τ q H S I R ∧
    ∀ H' S' I' R', MPCore p z τ q H' S' I' R' →
      ∀ t, 0 ≤ t → H' t ≤ H t

/-- The age distribution at time `t`: the image of `B` restricted to `[0, t]` under
`s ↦ t - s`, weighted by the density `w (t - s)`. -/
noncomputable def ageMeasure (w : ℝ → ℝ) (B : Measure ℝ) (t : ℝ) : Measure ℝ :=
  Measure.map (fun s => t - s)
    ((B.restrict (Icc 0 t)).withDensity (fun s => ENNReal.ofReal (w (t - s))))

noncomputable def edgeSurvival (τ q : ℝ → ℝ) (a : ℝ) : ℝ :=
  survival τ a * survival q a

noncomputable def edgeFlux (τ q : ℝ → ℝ) (B : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ a, hazard τ a ∂ageMeasure (edgeSurvival τ q) B t

noncomputable def recoveryFlux (q : ℝ → ℝ) (C : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ a, hazard q a ∂ageMeasure (survival q) C t

/-- EBCM in integrated form. `Θ` is continuous on `[0, ∞)` with `Θ 0 = 1` and values
in `[0, 1]`. The incidence measures `B` and `C` vanish on `(-∞, 0)` with
`B univ ≤ 1` and `C univ ≤ 1`, and the hazards are integrable against the age measures
for almost every `t ≥ 0`. For `t ≥ 0`, the fluxes are interval integrable and
`Θ t = 1 - ∫ s in 0..t, edgeFlux τ q B s`, `B (Icc 0 t) = 1 - z * G₁ p (Θ t)`,
`S t = z * G₀ p (Θ t)`, `C (Icc 0 t) = 1 - S t`,
`I t = (ageMeasure (survival q) C t).real univ`,
and `R t = ∫ s in 0..t, recoveryFlux q C s`. -/
def EBCMCore (p : ℕ → ℝ) (z : ℝ) (τ q Θ S I R : ℝ → ℝ)
    (B C : Measure ℝ) : Prop :=
  ContinuousOn Θ (Ici 0) ∧ Θ 0 = 1 ∧
    (∀ t, 0 ≤ t → Θ t ∈ Icc 0 1) ∧
    B (Iio 0) = 0 ∧ C (Iio 0) = 0 ∧ B univ ≤ 1 ∧ C univ ≤ 1 ∧
    (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      Integrable (hazard τ) (ageMeasure (edgeSurvival τ q) B t) ∧
      Integrable (hazard q) (ageMeasure (survival q) C t)) ∧
    ∀ t, 0 ≤ t →
      IntervalIntegrable (edgeFlux τ q B) volume 0 t ∧
      IntervalIntegrable (recoveryFlux q C) volume 0 t ∧
      Θ t = 1 - ∫ s in (0 : ℝ)..t, edgeFlux τ q B s ∧
      B (Icc 0 t) = ENNReal.ofReal (1 - z * G₁ p (Θ t)) ∧
      S t = z * G₀ p (Θ t) ∧
      C (Icc 0 t) = ENNReal.ofReal (1 - S t) ∧
      I t = (ageMeasure (survival q) C t).real univ ∧
      R t = ∫ s in (0 : ℝ)..t, recoveryFlux q C s

/-- The greatest bounded EBCM solution: `EBCMCore` holds, and every other `EBCMCore`
solution has `Θ' t ≤ Θ t` for all `t ≥ 0`. -/
def IsEBCM (p : ℕ → ℝ) (z : ℝ) (τ q Θ S I R : ℝ → ℝ)
    (B C : Measure ℝ) : Prop :=
  EBCMCore p z τ q Θ S I R B C ∧
    ∀ Θ' S' I' R' B' C', EBCMCore p z τ q Θ' S' I' R' B' C' →
      ∀ t, 0 ≤ t → Θ' t ≤ Θ t

/-- Ulam labels; the parent of `k :: v` is `v`. -/
abbrev Vertex := List ℕ

/-- Vertex marks: offspring number, initial infection, transmission delay, duration. -/
structure TreeMarks (Ω : Type*) where
  offspring : Vertex → Ω → ℕ
  initiallyInfected : Vertex → Ω → Bool
  delay : Vertex → Ω → ℝ
  duration : Vertex → Ω → ℝ

def encodedMark {Ω : Type*} (M : TreeMarks Ω) (i : Vertex × Fin 4) (ω : Ω) : ℝ :=
  match i.2.val with
  | 0 => M.offspring i.1 ω
  | 1 => if M.initiallyInfected i.1 ω then 1 else 0
  | 2 => M.delay i.1 ω
  | _ => M.duration i.1 ω

/-- The rooted marked-tree law: encoded marks are measurable and independent, offspring
follow `p` at the root and the size-biased law `(k + 1) * p (k + 1) / meanDegree p`
elsewhere, each vertex is initially infected with probability `1 - z`, delays have
density `τ` and durations have density `q`. -/
def IsConfigurationTreeLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : TreeMarks Ω) (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ) : Prop :=
  (∀ i, Measurable (encodedMark M i)) ∧
    ProbabilityTheory.iIndepFun (encodedMark M) μ ∧
    (∀ v k, μ {ω | M.offspring v ω = k} = ENNReal.ofReal
      (if v = [] then p k else ((k + 1 : ℕ) : ℝ) * p (k + 1) / meanDegree p)) ∧
    (∀ v, μ {ω | M.initiallyInfected v ω = true} = ENNReal.ofReal (1 - z)) ∧
    (∀ v, Measure.map (M.delay v) μ = volume.withDensity (fun a => ENNReal.ofReal (τ a))) ∧
    (∀ v, Measure.map (M.duration v) μ = volume.withDensity (fun a => ENNReal.ofReal (q a)))

/-- Whether a descendant exists in the subtree rooted at `base`. -/
def present {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (base : Vertex) : Vertex → Prop
  | [] => True
  | k :: v => present M ω base v ∧ k < M.offspring (v ++ base) ω

/-- Passage time along the unique ancestral path, infinite if recovery blocks an edge. -/
noncomputable def passageTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω)
    (base : Vertex) : Vertex → ℝ≥0∞
  | [] => 0
  | k :: v => if M.delay ((k :: v) ++ base) ω < M.duration ((k :: v) ++ base) ω
      then ENNReal.ofReal (M.delay ((k :: v) ++ base) ω) + passageTime M ω base v
      else ⊤

/-- Infection time from all initially infected descendants, via finite ancestral paths. -/
noncomputable def infectionTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω)
    (base : Vertex) : ℝ≥0∞ := by
  classical
  exact ⨅ v : Vertex, if present M ω base v ∧ M.initiallyInfected (v ++ base) ω = true
    then passageTime M ω base v else ⊤

/-- The attempt time of vertex `[0]` into a test node held in the cavity state:
its infection time plus its delay when the delay is below its duration, else `⊤`. -/
noncomputable def cavityAttemptTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) : ℝ≥0∞ :=
  if M.delay [0] ω < M.duration [0] ω
    then infectionTime M ω [0] + ENNReal.ofReal (M.delay [0] ω) else ⊤

end WantedExt.Biology.MessagePassingEBCMWanted

end Model

open MeasureTheory Set Filter Topology ProbabilityTheory
open MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
open scoped ENNReal

namespace WantedExt.Biology.MessagePassingEBCMWanted

variable {p : ℕ → ℝ} {z : ℝ} {τ q : ℝ → ℝ}

private lemma weighted_bounds (hp : IsDegreeLaw p) (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (k : ℝ) * p k * x ^ (k - 1) ∈ Icc 0 ((k : ℝ) * p k) := by
  have hk := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hp.1 k)
  exact ⟨mul_nonneg hk (pow_nonneg hx.1 _), mul_le_of_le_one_right hk (pow_le_one₀ hx.1 hx.2)⟩

private lemma weighted_summable (hp : IsDegreeLaw p) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun k : ℕ => (k : ℝ) * p k * x ^ (k - 1)) :=
  Summable.of_nonneg_of_le (fun k => (weighted_bounds hp k hx).1)
    (fun k => (weighted_bounds hp k hx).2) hp.2.2.2.1

private lemma g₁_bounds (hp : IsDegreeLaw p) {x : ℝ} (hx : x ∈ Icc 0 1) :
    G₁ p x ∈ Icc 0 1 := by
  have hm : 0 < meanDegree p := hp.2.2.2.2
  refine ⟨div_nonneg (tsum_nonneg fun k => (weighted_bounds hp k hx).1) hm.le, ?_⟩
  apply (div_le_one hm).2
  exact (weighted_summable hp hx).tsum_le_tsum (fun k => (weighted_bounds hp k hx).2) hp.2.2.2.1

private lemma g₁_mono (hp : IsDegreeLaw p) : MonotoneOn (G₁ p) (Icc 0 1) := by
  intro x hx y hy hxy
  apply div_le_div_of_nonneg_right _ hp.2.2.2.2.le
  exact (weighted_summable hp hx).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx.1 hxy _) (mul_nonneg (Nat.cast_nonneg _) (hp.1 k)))
    (weighted_summable hp hy)

private lemma g₁_cont (hp : IsDegreeLaw p) : ContinuousOn (G₁ p) (Icc 0 1) := by
  apply ContinuousOn.div_const
  apply continuousOn_tsum (fun k => (continuous_const.mul (continuous_id.pow _)).continuousOn)
    hp.2.2.2.1
  intro k x hx
  change ‖(k : ℝ) * p k * x ^ (k - 1)‖ ≤ (k : ℝ) * p k
  rw [Real.norm_eq_abs, abs_of_nonneg (weighted_bounds hp k hx).1]
  exact (weighted_bounds hp k hx).2

private lemma survival_bounds (hq : IsWaitingDensity q) (a : ℝ) : survival q a ∈ Icc 0 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Ici (fun x _ => hq.2.2.1 x), ?_⟩
  calc survival q a ≤ ∫ s, q s := setIntegral_le_integral hq.2.1 (.of_forall hq.2.2.1)
    _ = 1 := hq.2.2.2.2

private lemma survival_anti (hq : IsWaitingDensity q) : Antitone (survival q) := by
  intro a b hab
  exact setIntegral_mono_set hq.2.1.integrableOn (.of_forall hq.2.2.1)
    (.of_forall (Ici_subset_Ici.mpr hab))

private lemma kernel_bounds (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (a : ℝ) :
    transmissionDensity τ q a ∈ Icc 0 (τ a) :=
  ⟨mul_nonneg (hτ.2.2.1 a) (survival_bounds hq a).1,
    mul_le_of_le_one_right (hτ.2.2.1 a) (survival_bounds hq a).2⟩

private lemma kernel_integrable (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) :
    Integrable (transmissionDensity τ q) := by
  apply hτ.2.1.mono' (hτ.1.mul (survival_anti hq).measurable).aestronglyMeasurable
  exact .of_forall fun a => by
    change ‖transmissionDensity τ q a‖ ≤ τ a
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds hτ hq a).1]
    exact (kernel_bounds hτ hq a).2

private abbrev Valid (f : ℝ → ℝ) := Measurable f ∧ ∀ t, f t ∈ Icc 0 1

-- Extend the renewal source by zero at negative times to use convolution on the whole line.
private noncomputable def signal (p : ℕ → ℝ) (z : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 - z * G₁ p (f s) else 0

private lemma signal_valid (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1) {f : ℝ → ℝ}
    (hf : Valid f) : Valid (signal p z f) := by
  have hG : Measurable (G₁ p) :=
    (Measurable.tsum (fun k : ℕ => (measurable_const (a := (k : ℝ) * p k)).mul
      (measurable_id.pow_const (k - 1)))).div_const _
  have hg := hG.comp hf.1
  refine ⟨Measurable.ite measurableSet_Ici (measurable_const.sub (measurable_const.mul hg))
    measurable_const, fun t => ?_⟩
  unfold signal
  split_ifs
  · have h := g₁_bounds hp (hf.2 t)
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hz.1 h.2).trans hz.2),
      sub_le_self _ (mul_nonneg hz.1 h.1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private noncomputable def step (p : ℕ → ℝ) (z : ℝ) (τ q f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ∫ a, transmissionDensity τ q a * signal p z f (t - a)

private lemma step_integrable_continuous (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {f : ℝ → ℝ} (hf : Valid f) :
    (∀ t : ℝ, Integrable (fun a => transmissionDensity τ q a * signal p z f (t - a))) ∧
      Continuous (step p z τ q f) := by
  have hs := signal_valid hp hz hf
  have hc := integrable_kernel_bounded_signal_convolution_general
    (transmissionDensity τ q) (signal p z f) 1 (kernel_integrable hτ hq) hs.1.aestronglyMeasurable
    (.of_forall fun t => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hs.2 t).1] using (hs.2 t).2)
  exact ⟨hc.1, continuous_const.sub hc.2.2.1.continuous⟩

private lemma step_valid (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {f : ℝ → ℝ} (hf : Valid f) :
    Valid (step p z τ q f) := by
  obtain ⟨hi, hc⟩ := step_integrable_continuous hp hz hτ hq hf
  have hs := signal_valid hp hz hf
  refine ⟨hc.measurable, fun t => ⟨sub_nonneg.mpr ?_, sub_le_self _ ?_⟩⟩
  · rw [← hτ.2.2.2.2]
    exact integral_mono (hi t) hτ.2.1 fun a => (mul_le_of_le_one_right
      (kernel_bounds hτ hq a).1 (hs.2 (t - a)).2).trans (kernel_bounds hτ hq a).2
  · exact integral_nonneg fun a => mul_nonneg (kernel_bounds hτ hq a).1 (hs.2 (t - a)).1

private lemma step_mono (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {f g : ℝ → ℝ}
    (hf : Valid f) (hg : Valid g) (hfg : f ≤ g) : step p z τ q f ≤ step p z τ q g := by
  intro t
  apply sub_le_sub_left
  apply integral_mono ((step_integrable_continuous hp hz hτ hq hg).1 t)
    ((step_integrable_continuous hp hz hτ hq hf).1 t)
  intro a
  apply mul_le_mul_of_nonneg_left _ (kernel_bounds hτ hq a).1
  unfold signal
  split_ifs
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (g₁_mono hp (hf.2 _) (hg.2 _) (hfg _)) hz.1) _
  · exact le_rfl

private lemma step_interval (hτ : IsWaitingDensity τ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    step p z τ q f t = 1 - ∫ a in (0 : ℝ)..t,
      transmissionDensity τ q a * (1 - z * G₁ p (f (t - a))) := by
  unfold step
  congr 1
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc]
  calc
    _ = ∫ a in Icc 0 t, transmissionDensity τ q a * signal p z f (t - a) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      by_cases h : a < 0
      · simp [transmissionDensity, hτ.2.2.2.1 a h]
      · have hat : t < a := lt_of_not_ge fun h' => ha ⟨le_of_not_gt h, h'⟩
        simp [signal, not_le.mpr (sub_neg.mpr hat)]
    _ = _ := setIntegral_congr_fun measurableSet_Icc fun a ha => by
      simp [signal, sub_nonneg.mpr ha.2]

private lemma step_neg (hτ : IsWaitingDensity τ) (f : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    step p z τ q f t = 1 := by
  have hzero (a : ℝ) : transmissionDensity τ q a * signal p z f (t - a) = 0 := by
    by_cases h : a < 0
    · simp [transmissionDensity, hτ.2.2.2.1 a h]
    · simp [signal, not_le.mpr (sub_neg.mpr (ht.trans_le (le_of_not_gt h)))]
  simp [step, hzero]

private lemma step_limit (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Valid (f n)) (hg : Valid g) (hl : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (t : ℝ) : Tendsto (fun n => step p z τ q (f n) t) atTop (𝓝 (step p z τ q g t)) := by
  apply tendsto_const_nhds.sub
  apply tendsto_integral_of_dominated_convergence (transmissionDensity τ q)
  · exact fun n => ((step_integrable_continuous hp hz hτ hq (hf n)).1 t).aestronglyMeasurable
  · exact kernel_integrable hτ hq
  · intro n
    apply Filter.Eventually.of_forall
    intro a
    have hs := (signal_valid hp hz (hf n)).2 (t - a)
    have hk := (kernel_bounds hτ hq a).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk hs.1)]
    exact mul_le_of_le_one_right hk hs.2
  · apply Filter.Eventually.of_forall
    intro a
    apply tendsto_const_nhds.mul
    unfold signal
    split_ifs
    · apply tendsto_const_nhds.sub
      apply tendsto_const_nhds.mul
      exact (g₁_cont hp _ (hg.2 _)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hl _, .of_forall fun n => (hf n).2 _⟩)
    · exact tendsto_const_nhds

-- Iteration starts from one, so every bounded fixed point lies below every iterate.
private noncomputable def upper (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => step p z τ q (upper p z τ q n)

private lemma upper_valid (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (n : ℕ) : Valid (upper p z τ q n) := by
  induction n with
  | zero => exact ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  | succ n ih => exact step_valid hp hz hτ hq ih

private lemma upper_anti (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) : Antitone (upper p z τ q) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact fun t => ((upper_valid hp hz hτ hq 1).2 t).2
  | succ n ih =>
    exact step_mono hp hz hτ hq (upper_valid hp hz hτ hq _) (upper_valid hp hz hτ hq _) ih

private lemma core_extension (hτ : IsWaitingDensity τ) {H S I R : ℝ → ℝ}
    (h : MPCore p z τ q H S I R) : ∃ f, Valid f ∧ EqOn f H (Ici 0) ∧ f = step p z τ q f := by
  let f := (Ici (0 : ℝ)).piecewise H (fun _ => 1)
  have he (t : ℝ) (ht : 0 ≤ t) : f t = H t := piecewise_eq_of_mem _ _ _ ht
  have hn (t : ℝ) (ht : t < 0) : f t = 1 := piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)
  refine ⟨f, ⟨h.1.measurable_piecewise continuousOn_const measurableSet_Ici, fun t => ?_⟩, he, ?_⟩
  · by_cases ht : 0 ≤ t
    · rw [he t ht]
      exact h.2.2.1 t ht
    · rw [hn t (lt_of_not_ge ht)]
      exact ⟨zero_le_one, le_rfl⟩
  · funext t
    by_cases ht : 0 ≤ t
    · rw [he t ht, (h.2.2.2 t ht).1, step_interval hτ f ht]
      congr 1
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le ht] at ha
      simp only [he _ (sub_nonneg.mpr ha.2)]
    · exact (hn t (lt_of_not_ge ht)).trans (step_neg hτ f (lt_of_not_ge ht)).symm

private noncomputable def upperLimit (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨅ n, upper p z τ q n t

private lemma upperLimit_fixed (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) :
    Valid (upperLimit p z τ q) ∧ upperLimit p z τ q = step p z τ q (upperLimit p z τ q) := by
  have hV := upper_valid hp hz hτ hq
  have hb (t : ℝ) : BddBelow (range (fun n => upper p z τ q n t)) :=
    ⟨0, forall_mem_range.mpr fun n => ((hV n).2 t).1⟩
  have hU : Valid (upperLimit p z τ q) := ⟨Measurable.iInf fun n => (hV n).1, fun t =>
    ⟨le_ciInf fun n => ((hV n).2 t).1, ciInf_le (hb t) 0⟩⟩
  have hl (t : ℝ) : Tendsto (fun n => upper p z τ q n t) atTop (𝓝 (upperLimit p z τ q t)) :=
    tendsto_atTop_ciInf (fun _ _ h => upper_anti hp hz hτ hq h t) (hb t)
  refine ⟨hU, funext fun t => ?_⟩
  exact tendsto_nhds_unique ((hl t).comp (tendsto_add_atTop_nat 1))
    (step_limit hp hz hτ hq hV hU hl t)

private lemma upperLimit_mp (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) :
    ∃ S I R, IsMP p z τ q (upperLimit p z τ q) S I R := by
  let U := upperLimit p z τ q
  obtain ⟨hU, hfix⟩ := upperLimit_fixed hp hz hτ hq
  have hF (t : ℝ) (ht : 0 ≤ t) : U t = 1 - ∫ a in (0 : ℝ)..t,
      transmissionDensity τ q a * (1 - z * G₁ p (U (t - a))) :=
    (congrFun hfix t).trans (step_interval hτ U ht)
  let S (t : ℝ) := z * G₀ p (U t)
  let R (t : ℝ) := ∫ a in (0 : ℝ)..t, q a * (1 - S (t - a))
  refine ⟨S, fun t => 1 - S t - R t, R, ⟨?_, ?_, fun t _ => hU.2 t,
    fun t ht => ⟨hF t ht, rfl, rfl, rfl⟩⟩, ?_⟩
  · rw [hfix]
    exact (step_integrable_continuous hp hz hτ hq hU).2.continuousOn
  · simpa using hF 0 le_rfl
  · intro H' S' I' R' hc t ht
    obtain ⟨f, hf, he, hFF⟩ := core_extension hτ hc
    have hle (n : ℕ) : f ≤ upper p z τ q n := by
      induction n with
      | zero => exact fun t => (hf.2 t).2
      | succ n ih => exact hFF ▸ step_mono hp hz hτ hq hf (upper_valid hp hz hτ hq _) ih
    rw [← he ht]
    exact le_ciInf fun n => hle n t

-- The zero-survival set is null under the density law, even for a bounded-support density.
private lemma hazard_cancel {r : ℝ → ℝ} (hr : IsWaitingDensity r) :
    (fun a => survival r a * hazard r a) =ᵐ[volume] r := by
  let m := volume.withDensity (fun a => ENNReal.ofReal (r a))
  have hm {s : Set ℝ} (hs : MeasurableSet s) : m s = ENNReal.ofReal (∫ a in s, r a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hr.2.1.integrableOn (.of_forall hr.2.2.1)]
    exact withDensity_apply _ hs
  have mFin : IsFiniteMeasure m := ⟨by rw [hm MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have ht := ae_measure_Ici_ne_zero m
  filter_upwards [(ae_withDensity_iff (hr.1.ennreal_ofReal)).mp ht] with a ha
  by_cases h : r a = 0
  · simp [hazard, h]
  · have ht' := ha (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (hr.2.2.1 a) (Ne.symm h)))
    have hs : survival r a ≠ 0 := by
      intro hz
      apply ht'
      rw [hm measurableSet_Ici, show (∫ x in Ici a, r x) = 0 from hz, ENNReal.ofReal_zero]
    change survival r a * (r a / survival r a) = r a
    field_simp

private lemma age_integral {w g : ℝ → ℝ} (hw : Measurable w) (hn : ∀ a, 0 ≤ w a)
    (hg : Measurable g) (B : Measure ℝ) (t : ℝ) :
    (∫ a, g a ∂ageMeasure w B t) = ∫ s in Icc 0 t, w (t - s) * g (t - s) ∂B := by
  have hm : Measurable (fun s : ℝ => t - s) := measurable_const.sub measurable_id
  rw [ageMeasure, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun s : ℝ => ENNReal.ofReal (w (t - s))) from (hw.comp hm).ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

private lemma age_integrable_iff {w g : ℝ → ℝ} (hw : Measurable w) (hn : ∀ a, 0 ≤ w a)
    (hg : Measurable g) (B : Measure ℝ) (t : ℝ) :
    Integrable g (ageMeasure w B t) ↔
      IntegrableOn (fun s => w (t - s) * g (t - s)) (Icc 0 t) B := by
  have hm : Measurable (fun s : ℝ => t - s) := measurable_const.sub measurable_id
  rw [ageMeasure, integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
    integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun s : ℝ => ENNReal.ofReal (w (t - s))) from (hw.comp hm).ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), Function.comp_apply, smul_eq_mul, IntegrableOn]

private lemma shift_prod {k : ℝ → ℝ} (hk : Measurable k) (hi : Integrable k)
    (B : Measure ℝ) [IsFiniteMeasure B] :
    Integrable (fun v : ℝ × ℝ => k (v.1 - v.2)) (volume.prod B) := by
  apply (integrable_prod_iff'
    (hk.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun s => hi.comp_sub_right s), ?_⟩
  change Integrable (fun y : ℝ => ∫ x : ℝ, ‖k (x - y)‖) B
  simpa only [sub_eq_add_neg, integral_add_right_eq_self (fun x => ‖k x‖)] using
    (integrable_const (μ := B) (∫ a, ‖k a‖))

-- Exchange the incidence time and age integrals on the region where their sum is at most t.
private lemma cdf_shift (B : Measure ℝ) [IsFiniteMeasure B] {k : ℝ → ℝ} (hk : Measurable k)
    (hi : Integrable k) (t : ℝ) :
    (∫ u in Iic t, ∫ s, k (u - s) ∂B) = ∫ a, k a * B.real (Iic (t - a)) := by
  have h1 : Integrable (fun w : ℝ × ℝ => if w.1 ≤ t then k (w.1 - w.2) else 0) (volume.prod B) :=
    (shift_prod hk hi B).indicator (measurableSet_le measurable_fst measurable_const)
  have h2 : Integrable (fun w : ℝ × ℝ => if w.1 + w.2 ≤ t then k w.1 else 0) (volume.prod B) :=
    (hi.comp_fst B).indicator
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  calc
    _ = ∫ u, ∫ s, (if u ≤ t then k (u - s) else 0) ∂B := by
      rw [← integral_indicator measurableSet_Iic]
      congr 1
      funext u
      by_cases h : u ≤ t <;> simp [Set.indicator, h]
    _ = ∫ s, ∫ u, (if u ≤ t then k (u - s) else 0) ∂volume ∂B := integral_integral_swap h1
    _ = ∫ s, ∫ a, (if a + s ≤ t then k a else 0) ∂volume ∂B := by
      congr 1
      funext s
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun u : ℝ => if u ≤ t then k (u - s) else 0) s).symm
    _ = ∫ a, ∫ s, (if a + s ≤ t then k a else 0) ∂B := (integral_integral_swap h2).symm
    _ = _ := by
      congr 1
      funext a
      have h (s : ℝ) : a + s ≤ t ↔ s ∈ Iic (t - a) := by
        change a + s ≤ t ↔ s ≤ t - a
        constructor <;> intro hs <;> linarith
      simp only [h]
      change (∫ s, (Iic (t - a)).indicator (fun _ => k a) s ∂B) = _
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]

private lemma flux_restrict_eq {k : ℝ → ℝ} (hzero : ∀ a, a < 0 → k a = 0) (B : Measure ℝ)
    (u : ℝ) : (∫ s in Icc 0 u, k (u - s) ∂B) = ∫ s, k (u - s) ∂B.restrict (Ici 0) := by
  have he : Iic u ∩ Ici (0 : ℝ) = Icc 0 u := Set.ext fun _ => and_comm
  rw [← he, ← Measure.restrict_restrict measurableSet_Iic]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun s hs => hzero _ (sub_neg.mpr (lt_of_not_ge hs))

private lemma halfline_interval {f : ℝ → ℝ} (hz : ∀ a, a < 0 → f a = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ a in Iic t, f a) = ∫ a in (0 : ℝ)..t, f a := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc]
  have he : Ici 0 ∩ Iic t = Icc (0 : ℝ) t := rfl
  rw [← he, ← Measure.restrict_restrict measurableSet_Ici]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x (lt_of_not_ge hx)).symm

private lemma integrated_flux {k : ℝ → ℝ} (hk : Measurable k) (hi : Integrable k)
    (hzero : ∀ a, a < 0 → k a = 0) (B : Measure ℝ) [IsFiniteMeasure B] {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, ∫ s in Icc 0 u, k (u - s) ∂B) =
      ∫ a in (0 : ℝ)..t, k a * B.real (Icc 0 (t - a)) := by
  have hz (u : ℝ) (hu : u < 0) : (∫ s in Icc 0 u, k (u - s) ∂B) = 0 := by
    simp [Icc_eq_empty_of_lt hu]
  rw [← halfline_interval hz ht]
  simp only [flux_restrict_eq hzero, cdf_shift _ hk hi, Measure.real,
    Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici]
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  by_cases hn : a < 0
  · simp [hzero a hn]
  · have hta : t < a := lt_of_not_ge fun hat => ha ⟨le_of_not_gt hn, hat⟩
    simp [Icc_eq_empty_of_lt (sub_neg.mpr hta)]


private lemma age_flux (B : Measure ℝ) [IsFiniteMeasure B] {w g k : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ a, 0 ≤ w a) (hg : Measurable g) (hi : Integrable k)
    (hzero : ∀ a, a < 0 → w a * g a = 0) (hc : (fun a => w a * g a) =ᵐ[volume] k) :
    (∀ᵐ t ∂volume, Integrable g (ageMeasure w B t)) ∧
    Integrable (fun t => ∫ a, g a ∂ageMeasure w B t) ∧
    ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, ∫ a, g a ∂ageMeasure w B u) =
      ∫ a in (0 : ℝ)..t, k a * B.real (Icc 0 (t - a)) := by
  let d := fun a => w a * g a
  have hd : Measurable d := hw.mul hg
  have hdI : Integrable d := hi.congr hc.symm
  have hF (t : ℝ) : (∫ a, g a ∂ageMeasure w B t) = ∫ s, d (t - s) ∂B.restrict (Ici 0) :=
    (age_integral hw hw₀ hg B t).trans (flux_restrict_eq hzero B t)
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · filter_upwards [(shift_prod hd hdI B).prod_right_ae] with t ht
    exact (age_integrable_iff hw hw₀ hg B t).mpr ht.integrableOn
  · simp only [hF]
    exact (shift_prod hd hdI (B.restrict (Ici 0))).integral_prod_left
  · simp only [age_integral hw hw₀ hg]
    rw [integrated_flux hd hdI hzero B ht]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hc] with a ha
    exact fun _ => congrArg (· * B.real (Icc 0 (t - a))) ha

private lemma recovery_data (hq : IsWaitingDensity q) (C : Measure ℝ) [IsFiniteMeasure C] :
    (∀ᵐ t ∂volume, Integrable (hazard q) (ageMeasure (survival q) C t)) ∧
    Integrable (recoveryFlux q C) ∧ ∀ t, 0 ≤ t →
      (∫ u in (0 : ℝ)..t, recoveryFlux q C u) = ∫ a in (0 : ℝ)..t, q a * C.real (Icc 0 (t - a)) :=
  age_flux C (survival_anti hq).measurable (fun a => (survival_bounds hq a).1)
    (hq.1.div (survival_anti hq).measurable) hq.2.1 (fun a ha => by simp [hazard, hq.2.2.2.1 a ha])
    (hazard_cancel hq)

private lemma edge_data (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (B : Measure ℝ)
    [IsFiniteMeasure B] :
    (∀ᵐ t ∂volume, Integrable (hazard τ) (ageMeasure (edgeSurvival τ q) B t)) ∧
    Integrable (edgeFlux τ q B) ∧ ∀ t, 0 ≤ t →
      (∫ u in (0 : ℝ)..t, edgeFlux τ q B u) =
        ∫ a in (0 : ℝ)..t, transmissionDensity τ q a * B.real (Icc 0 (t - a)) := by
  apply age_flux B ((survival_anti hτ).measurable.mul (survival_anti hq).measurable)
    (fun a => mul_nonneg (survival_bounds hτ a).1 (survival_bounds hq a).1)
    (hτ.1.div (survival_anti hτ).measurable) (kernel_integrable hτ hq)
  · intro a ha
    simp [hτ.2.2.2.1 a ha]
  · filter_upwards [hazard_cancel hτ] with a ha
    change survival τ a * survival q a * hazard τ a = τ a * survival q a
    rw [mul_right_comm, ← ha]

private lemma cdf_plus_survival (hq : IsWaitingDensity q) (x : ℝ) :
    (∫ a in Iic x, q a) + survival q x = 1 := by
  rw [integral_Iic_eq_integral_Iio, ← hq.2.2.2.2]
  simpa only [compl_Iio, survival] using
    integral_add_compl (μ := volume) (measurableSet_Iio (a := x)) hq.2.1

private lemma cumulative_complement (hq : IsWaitingDensity q) (C : Measure ℝ) [IsFiniteMeasure C]
    {t : ℝ} (ht : 0 ≤ t) :
    (ageMeasure (survival q) C t).real univ + (∫ u in (0 : ℝ)..t, recoveryFlux q C u) =
      C.real (Icc 0 t) := by
  let D := C.restrict (Icc 0 t)
  let A := fun s : ℝ => ∫ a in Iic (t - s), q a
  have hswap : (∫ s, A s ∂D) = ∫ a, q a * D.real (Iic (t - a)) := by
    have hI : Integrable (fun w : ℝ × ℝ => if w.1 + w.2 ≤ t then q w.1 else 0) (volume.prod D) :=
      (hq.2.1.comp_fst D).indicator
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    calc
      _ = ∫ s, ∫ a, (if a + s ≤ t then q a else 0) ∂volume ∂D := by
        congr 1
        funext s
        simp only [A, ← integral_indicator measurableSet_Iic, Set.indicator,
          mem_Iic, le_sub_iff_add_le]
      _ = ∫ a, ∫ s, (if a + s ≤ t then q a else 0) ∂D := (integral_integral_swap hI).symm
      _ = _ := by
        congr 1
        funext a
        simp_rw [add_comm a, ← le_sub_iff_add_le]
        change (∫ s, (Iic (t - a)).indicator (fun _ => q a) s ∂D) = _
        rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  have he (a : ℝ) (ha : 0 ≤ a) : Iic (t - a) ∩ Icc 0 t = Icc 0 (t - a) := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> grind
  have hR : (∫ u in (0 : ℝ)..t, recoveryFlux q C u) = ∫ s, A s ∂D := by
    rw [(recovery_data hq C).2.2 t ht, hswap, intervalIntegral.integral_of_le ht,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    calc
      _ = ∫ a in Icc 0 t, q a * D.real (Iic (t - a)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro a ha
        simp only [D, measureReal_restrict_apply measurableSet_Iic, he a ha.1]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro a ha
        by_cases hn : a < 0
        · simp [hq.2.2.2.1 a hn]
        · have hta : t < a := lt_of_not_ge fun h => ha ⟨le_of_not_gt hn, h⟩
          simp [D, measureReal_restrict_apply measurableSet_Iic, he a (le_of_not_gt hn),
            Icc_eq_empty_of_lt (sub_neg.mpr hta)]
  have hI : (ageMeasure (survival q) C t).real univ = ∫ s, survival q (t - s) ∂D := by
    simpa only [integral_const, smul_eq_mul, mul_one, D] using
      age_integral (survival_anti hq).measurable (fun a => (survival_bounds hq a).1)
        (measurable_const (a := (1 : ℝ))) C t
  have hA : A = fun s => 1 - survival q (t - s) := by
    ext s
    exact eq_sub_of_add_eq (cdf_plus_survival hq _)
  have hJ : Integrable (fun s => survival q (t - s)) D :=
    (integrable_const (μ := D) (1 : ℝ)).mono'
      ((survival_anti hq).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun s => by simpa only [Real.norm_eq_abs, abs_of_nonneg (survival_bounds hq _).1]
          using (survival_bounds hq (t - s)).2)
  rw [hI, hR, hA, integral_sub (integrable_const _) hJ, add_sub_cancel, integral_const,
    smul_eq_mul, mul_one]
  exact (measureReal_restrict_apply MeasurableSet.univ).trans (by rw [univ_inter])

private lemma g₀_facts (hp : IsDegreeLaw p) :
    (∀ x ∈ Icc 0 1, G₀ p x ∈ Icc 0 1) ∧ MonotoneOn (G₀ p) (Icc 0 1) ∧
    ContinuousOn (G₀ p) (Icc 0 1) := by
  have hb (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : p k * x ^ k ∈ Icc 0 (p k) :=
    ⟨mul_nonneg (hp.1 k) (pow_nonneg hx.1 _),
      mul_le_of_le_one_right (hp.1 k) (pow_le_one₀ hx.1 hx.2)⟩
  have hs {x : ℝ} (hx : x ∈ Icc 0 1) : Summable fun k => p k * x ^ k :=
    Summable.of_nonneg_of_le (fun k => (hb k hx).1) (fun k => (hb k hx).2) hp.2.1
  refine ⟨fun x hx => ⟨tsum_nonneg (fun k => (hb k hx).1), ?_⟩, fun x hx y hy h => ?_, ?_⟩
  · simpa only [G₀, ← hp.2.2.1] using (hs hx).tsum_le_tsum (fun k => (hb k hx).2) hp.2.1
  · exact (hs hx).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 h _) (hp.1 k)) (hs hy)
  · apply continuousOn_tsum (fun k => (continuous_const.mul (continuous_id.pow _)).continuousOn)
      hp.2.1
    intro k x hx
    change ‖p k * x ^ k‖ ≤ p k
    rw [Real.norm_eq_abs, abs_of_nonneg (hb k hx).1]
    exact (hb k hx).2

private lemma bounded_incidence (hz : z ∈ Icc 0 1) {g x : ℝ → ℝ}
    (hg : ∀ y ∈ Icc 0 1, g y ∈ Icc 0 1) (hx : ∀ t ∈ Ici 0, x t ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : 1 - z * g (x t) ∈ Icc 0 1 := by
  have h := hg _ (hx t ht)
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hz.1 h.2).trans hz.2),
    sub_le_self _ (mul_nonneg hz.1 h.1)⟩

-- The jump at zero in the cumulative incidence records the initially infected mass.
private lemma incidence_measure {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hm : MonotoneOn f (Ici 0)) (hb : ∀ t ∈ Ici 0, f t ∈ Icc 0 1) :
    ∃ B : Measure ℝ, B (Iio 0) = 0 ∧ B univ ≤ 1 ∧
      ∀ t, 0 ≤ t → B (Icc 0 t) = ENNReal.ofReal (f t) := by
  let F (x : ℝ) := if 0 ≤ x then f x else 0
  have hMono : Monotone F := by
    intro x y hxy
    dsimp [F]
    split_ifs with hx hy hy
    · exact hm hx hy hxy
    · exact (hy (hx.trans hxy)).elim
    · exact (hb _ hy).1
    · exact le_rfl
  let P : StieltjesFunction ℝ := ⟨F, hMono, fun x => by
    by_cases hx : 0 ≤ x
    · apply ((hf x hx).mono (Ici_subset_Ici.mpr hx)).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp [F, hx.trans hy]
      · simp [F, hx]
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))] with y hy
        simp [F, not_le.mpr (show y < 0 from hy)]
      · simp [F, hx]⟩
  have neg (x : ℝ) (hx : x < 0) : P x = 0 := by change F x = 0; simp [F, hx.not_ge]
  have bot : Tendsto P atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun x hx => (neg x hx).symm)
  have hl : Function.leftLim P 0 = 0 := tendsto_nhds_unique (hMono.tendsto_leftLim 0)
    (tendsto_const_nhds.congr' (Filter.Eventually.mono (p := fun x : ℝ => x ∈ Iio 0)
      self_mem_nhdsWithin (fun x hx => (neg x hx).symm)))
  have hup (x : ℝ) : P x ≤ 1 := by
    by_cases h : 0 ≤ x
    · simpa [P, F, h] using (hb _ h).2
    · rw [neg _ (lt_of_not_ge h)]
      exact zero_le_one
  refine ⟨P.measure, ?_, ?_, fun t ht => ?_⟩
  · rw [P.measure_Iio bot, hl]; simp
  · rw [P.measure_univ bot (tendsto_atTop_ciSup hMono ⟨1, forall_mem_range.mpr hup⟩), sub_zero]
    exact ENNReal.ofReal_le_one.mpr (ciSup_le hup)
  · rw [P.measure_Icc, hl, sub_zero]
    simp [P, F, ht]

private lemma ecore_to_mpcore (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {H S I R : ℝ → ℝ} {B C : Measure ℝ}
    (he : EBCMCore p z τ q H S I R B C) : MPCore p z τ q H S I R := by
  obtain ⟨hc, h0, hu, _, _, b, c, _, he⟩ := he
  have finB : IsFiniteMeasure B := ⟨b.trans_lt ENNReal.one_lt_top⟩
  have finC : IsFiniteMeasure C := ⟨c.trans_lt ENNReal.one_lt_top⟩
  have hb (t : ℝ) (ht : 0 ≤ t) : B.real (Icc 0 t) = 1 - z * G₁ p (H t) := by
    rw [Measure.real, (he t ht).2.2.2.1,
      ENNReal.toReal_ofReal (bounded_incidence hz (fun _ => g₁_bounds hp) hu ht).1]
  have hC (t : ℝ) (ht : 0 ≤ t) : C.real (Icc 0 t) = 1 - S t := by
    rw [Measure.real, (he t ht).2.2.2.2.2.1, (he t ht).2.2.2.2.1,
      ENNReal.toReal_ofReal (bounded_incidence hz (g₀_facts hp).1 hu ht).1]
  refine ⟨hc, h0, hu, fun t ht => ?_⟩
  obtain ⟨_, _, hH, _, hS, _, hI, hR⟩ := he t ht
  refine ⟨?_, hS, ?_, ?_⟩
  · rw [hH, (edge_data hτ hq B).2.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    simp only [hb _ (sub_nonneg.mpr ha.2)]
  · rw [hR, (recovery_data hq C).2.2 t ht]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    simp only [hC _ (sub_nonneg.mpr ha.2)]
  · rw [hI, hR, ← hC t ht]
    exact eq_sub_of_add_eq (cumulative_complement hq C ht)

private lemma upperLimit_antitone (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) : Antitone (upperLimit p z τ q) := by
  have hu := upper_valid hp hz hτ hq
  have hm (n : ℕ) : Antitone (upper p z τ q n) := by
    induction n with
    | zero => exact antitone_const
    | succ n ih =>
      have hf := hu n
      have hs : Monotone (signal p z (upper p z τ q n)) := by
        intro x y hxy
        unfold signal
        split_ifs with hx hy hy
        · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
            (g₁_mono hp (hf.2 _) (hf.2 _) (ih hxy)) hz.1) _
        · exact (hy (hx.trans hxy)).elim
        · simpa [signal, hy] using ((signal_valid hp hz hf).2 y).1
        · exact le_rfl
      intro x y hxy
      apply sub_le_sub_left
      apply integral_mono ((step_integrable_continuous hp hz hτ hq hf).1 x)
        ((step_integrable_continuous hp hz hτ hq hf).1 y)
      exact fun a => mul_le_mul_of_nonneg_left (hs (sub_le_sub_right hxy a))
        (kernel_bounds hτ hq a).1
  intro x y hxy
  exact ciInf_mono ⟨0, forall_mem_range.mpr fun n => ((hu n).2 y).1⟩ (fun n => hm n hxy)

private lemma core_to_ecore_of_antitone (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {H S I R : ℝ → ℝ}
    (hm : MPCore p z τ q H S I R) (ha : AntitoneOn H (Ici 0)) :
    ∃ B C, EBCMCore p z τ q H S I R B C := by
  obtain ⟨hc, h0, hu, he⟩ := hm
  have build (g : ℝ → ℝ) (hb : ∀ x ∈ Icc 0 1, g x ∈ Icc 0 1)
      (hgc : ContinuousOn g (Icc 0 1)) (hgm : MonotoneOn g (Icc 0 1)) :=
    incidence_measure (f := fun t => 1 - z * g (H t))
      (continuousOn_const.sub (continuousOn_const.mul (hgc.comp hc hu)))
      (fun _ hx _ hy hxy => sub_le_sub_left (mul_le_mul_of_nonneg_left
        (hgm (hu _ hy) (hu _ hx) (ha hx hy hxy)) hz.1) 1)
      (fun _ ht => bounded_incidence hz hb hu ht)
  obtain ⟨B, bneg, bfin, hB⟩ := build _ (fun _ => g₁_bounds hp) (g₁_cont hp) (g₁_mono hp)
  obtain ⟨C, cneg, cfin, hC⟩ := build _ (g₀_facts hp).1 (g₀_facts hp).2.2 (g₀_facts hp).2.1
  have finB : IsFiniteMeasure B := ⟨bfin.trans_lt ENNReal.one_lt_top⟩
  have finC : IsFiniteMeasure C := ⟨cfin.trans_lt ENNReal.one_lt_top⟩
  have hcr (t : ℝ) (ht : 0 ≤ t) : C.real (Icc 0 t) = 1 - S t := by
    rw [Measure.real, hC t ht, (he t ht).2.1,
      ENNReal.toReal_ofReal (bounded_incidence hz (g₀_facts hp).1 hu ht).1]
  obtain ⟨eae, eI, e⟩ := edge_data hτ hq B
  obtain ⟨rae, rI, r⟩ := recovery_data hq C
  refine ⟨B, C, hc, h0, hu, bneg, cneg, bfin, cfin, ae_restrict_of_ae (eae.and rae), fun t ht => ?_⟩
  have hr : R t = ∫ s in (0 : ℝ)..t, recoveryFlux q C s := by
    rw [r t ht, (he t ht).2.2.1]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    simp only [hcr _ (sub_nonneg.mpr ha.2)]
  refine ⟨eI.intervalIntegrable, rI.intervalIntegrable, ?_, hB t ht, (he t ht).2.1, ?_, ?_, hr⟩
  · rw [e t ht, (he t ht).1]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    have hy := sub_nonneg.mpr ha.2
    simp only [Measure.real, hB _ hy,
      ENNReal.toReal_ofReal (bounded_incidence hz (fun _ => g₁_bounds hp) hu hy).1]
  · rw [(he t ht).2.1, hC t ht]
  · have h := cumulative_complement hq C ht
    rw [← hr, hcr t ht] at h
    rw [(he t ht).2.2.2]
    linarith

private lemma joint_solution (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) :
    ∃ S I R B C, IsMP p z τ q (upperLimit p z τ q) S I R ∧
      IsEBCM p z τ q (upperLimit p z τ q) S I R B C := by
  obtain ⟨S, I, R, hM⟩ := upperLimit_mp hp hz hτ hq
  obtain ⟨B, C, hE⟩ := core_to_ecore_of_antitone hp hz hτ hq hM.1
    ((upperLimit_antitone hp hz hτ hq).antitoneOn _)
  exact ⟨S, I, R, B, C, hM, hE, fun H' S' I' R' B' C' h' =>
    hM.2 _ _ _ _ (ecore_to_mpcore hp hz hτ hq h')⟩

private lemma core_unique_trajectories {H Θ S T I J R Q : ℝ → ℝ}
    (hM : MPCore p z τ q H S I R) (hE : MPCore p z τ q Θ T J Q) (hh : EqOn Θ H (Ici 0)) :
    EqOn T S (Ici 0) ∧ EqOn J I (Ici 0) ∧ EqOn Q R (Ici 0) := by
  have hs : EqOn T S (Ici 0) := fun t ht => by
    rw [(hE.2.2.2 t ht).2.1, (hM.2.2.2 t ht).2.1, hh ht]
  have hr : EqOn Q R (Ici 0) := fun t ht => by
    rw [(hE.2.2.2 t ht).2.2.1, (hM.2.2.2 t ht).2.2.1]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    simp only [hs (show t - a ∈ Ici 0 from sub_nonneg.mpr ha.2)]
  exact ⟨hs, fun t ht => by rw [(hE.2.2.2 t ht).2.2.2, (hM.2.2.2 t ht).2.2.2, hs ht, hr ht], hr⟩

private lemma same_trajectories (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {H Θ S T I J R Q : ℝ → ℝ} {B C : Measure ℝ}
    (hm : IsMP p z τ q H S I R) (he : IsEBCM p z τ q Θ T J Q B C) :
    EqOn Θ H (Ici 0) ∧ EqOn T S (Ici 0) ∧ EqOn J I (Ici 0) ∧ EqOn Q R (Ici 0) := by
  obtain ⟨S₀, I₀, R₀, B₀, C₀, m, e⟩ := joint_solution hp hz hτ hq
  have hcore := ecore_to_mpcore hp hz hτ hq he.1
  have h : EqOn Θ H (Ici 0) := fun t ht => le_antisymm (hm.2 _ _ _ _ hcore t ht)
    ((m.2 _ _ _ _ hm.1 t ht).trans (he.2 _ _ _ _ _ _ e.1 t ht))
  exact ⟨h, core_unique_trajectories hm.1 hcore h⟩


private noncomputable def edgeTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) : ℝ≥0∞ :=
  if M.delay b ω < M.duration b ω then ENNReal.ofReal (M.delay b ω) else ⊤

-- Appending a child label on the right separates the first edge from the remaining path.
private lemma present_snoc {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) (k : ℕ)
    (v : Vertex) : present M ω b (v ++ [k]) ↔ k < M.offspring b ω ∧ present M ω (k :: b) v := by
  induction v with
  | nil => simp [present]
  | cons j v ih => simp only [List.cons_append, present, List.append_assoc, List.nil_append,
      ih, and_assoc]

private lemma passage_snoc {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) (k : ℕ)
    (v : Vertex) : passageTime M ω b (v ++ [k]) =
      passageTime M ω (k :: b) v + edgeTime M ω (k :: b) := by
  induction v with
  | nil => simp [passageTime, edgeTime]
  | cons j v ih =>
    simp only [List.cons_append, passageTime, List.append_assoc, List.nil_append, ih]
    split_ifs <;> simp [add_assoc]

private noncomputable def pathValue {Ω : Type*} (M : TreeMarks Ω) (ω : Ω)
    (b v : Vertex) : ℝ≥0∞ := by
  classical
  exact if present M ω b v ∧ M.initiallyInfected (v ++ b) ω = true then passageTime M ω b v else ⊤

private lemma pathValue_nil {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) :
    pathValue M ω b [] = if M.initiallyInfected b ω then 0 else ⊤ := by
  simp [pathValue, present, passageTime]

private lemma pathValue_snoc {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex)
    (k : ℕ) (v : Vertex) :
    pathValue M ω b (v ++ [k]) = if k < M.offspring b ω then
      pathValue M ω (k :: b) v + edgeTime M ω (k :: b) else ⊤ := by
  classical
  unfold pathValue
  simp only [present_snoc, passage_snoc, List.append_assoc, List.singleton_append]
  split_ifs <;> simp_all

private noncomputable def depthTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex)
    (n : ℕ) : ℝ≥0∞ :=
  ⨅ v : Vertex, if v.length < n then pathValue M ω b v else ⊤

private lemma time_eq_iInf_depth {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) :
    infectionTime M ω b = ⨅ n, depthTime M ω b n := by
  change (⨅ v : Vertex, pathValue M ω b v) = _
  apply le_antisymm
  · apply le_iInf
    intro n
    apply le_iInf
    intro v
    split_ifs
    · exact iInf_le _ v
    · exact le_top
  · apply le_iInf
    intro v
    apply (iInf_le _ (v.length + 1)).trans
    exact (iInf_le_of_le v (by simp))

private lemma depth_succ {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) (n : ℕ) (t : ℝ≥0∞) :
    t ≤ depthTime M ω b (n + 1) ↔ t ≤ pathValue M ω b [] ∧
      ∀ k < M.offspring b ω, t ≤ depthTime M ω (k :: b) n + edgeTime M ω (k :: b) := by
  classical
  unfold depthTime
  simp only [ENNReal.iInf_add, le_iInf_iff]
  constructor
  · intro h
    refine ⟨by simpa using h [], fun k hk v => ?_⟩
    simpa [pathValue_snoc, hk, ite_add] using h (v ++ [k])
  · rintro ⟨h0, h⟩ v
    induction v using List.reverseRecOn with
    | nil => simpa using h0
    | append_singleton v k _ =>
      by_cases hk : k < M.offspring b ω
      · simpa [pathValue_snoc, hk, ite_add] using h k hk v
      · simp [pathValue_snoc, hk]

private lemma measurable_pathValue_local {Ω : Type*} [MeasurableSpace Ω] (M : TreeMarks Ω)
    (b : Vertex) (h : ∀ (v : Vertex) (j : Fin 4), v ≠ [] ∨ j.val < 2 →
      Measurable (encodedMark M (v ++ b, j))) (v : Vertex) :
    Measurable (fun ω => pathValue M ω b v) := by
  have hd (k : ℕ) (v : Vertex) : Measurable (M.delay ((k :: v) ++ b)) :=
    h (k :: v) 2 (Or.inl (by simp))
  have hq (k : ℕ) (v : Vertex) : Measurable (M.duration ((k :: v) ++ b)) :=
    h (k :: v) 3 (Or.inl (by simp))
  have ho (v : Vertex) : Measurable (fun ω => (M.offspring (v ++ b) ω : ℝ)) :=
    h v 0 (Or.inr (by decide))
  have hc (v : Vertex) : MeasurableSet {ω | M.initiallyInfected (v ++ b) ω = true} := by
    have e : {ω | M.initiallyInfected (v ++ b) ω = true} =
        {ω | encodedMark M (v ++ b, 1) ω = 1} := by
      ext ω
      simp [encodedMark]
    exact e ▸ measurableSet_eq_fun (h v 1 (Or.inr (by decide))) measurable_const
  have hpre (v : Vertex) : MeasurableSet {ω | present M ω b v} := by
    induction v with
    | nil => simp [present]
    | cons k v ih =>
      have hk : MeasurableSet {ω | k < M.offspring (v ++ b) ω} := by
        simpa using (measurableSet_lt (measurable_const (a := (k : ℝ))) (ho v))
      exact ih.inter hk
  have hpass (v : Vertex) : Measurable (fun ω => passageTime M ω b v) := by
    induction v with
    | nil => exact measurable_const
    | cons k v ih =>
      exact Measurable.ite (measurableSet_lt (hd k v) (hq k v))
        ((hd k v).ennreal_ofReal.add ih) measurable_const
  exact Measurable.ite ((hpre v).inter (hc v)) (hpass v) measurable_const

private lemma measurable_time {Ω : Type*} [MeasurableSpace Ω] (M : TreeMarks Ω)
    (h : ∀ i, Measurable (encodedMark M i)) (b : Vertex) :
    Measurable (fun ω => infectionTime M ω b) :=
  Measurable.iInf (measurable_pathValue_local M b fun _ _ _ => h _)

private abbrev fields {Ω : Type*} (M : TreeMarks Ω) (s : Set (Vertex × Fin 4)) :=
  ⨆ i ∈ s, MeasurableSpace.comap (encodedMark M i) inferInstance

private lemma measurable_coord {Ω : Type*} (M : TreeMarks Ω) {s : Set (Vertex × Fin 4)}
    {i : Vertex × Fin 4} (hi : i ∈ s) : Measurable[fields M s] (encodedMark M i) :=
  measurable_iff_comap_le.mpr <| le_iSup_of_le i (le_iSup_of_le hi le_rfl)

private lemma disjoint_fields {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {μ : Measure Ω}
    (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ)
    {s t : Set (Vertex × Fin 4)} (hd : Disjoint s t) : Indep (fields M s) (fields M t) μ :=
  indep_iSup_of_disjoint (fun i => (hm i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hi) hd

-- The infection of a vertex depends on marks below it and its offspring/initial mark,
-- but not on its own two clocks. This also holds for each depth truncation.
private lemma indep_clocks_of_local {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω}
    {μ : Measure Ω} (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ)
    (b : Vertex) (X : Ω → ℝ≥0∞) (hX : ∀ m : MeasurableSpace Ω,
      (∀ (v : Vertex) (j : Fin 4), v ≠ [] ∨ j.val < 2 →
        Measurable[m] (encodedMark M (v ++ b, j))) → Measurable[m] X) :
    IndepFun X (fun ω => (M.delay b ω, M.duration b ω)) μ := by
  let T : Set (Vertex × Fin 4) := {(b, 2), (b, 3)}
  have htime : Measurable[fields M Tᶜ] X := by
    apply hX
    intro v j hj
    apply measurable_coord
    change (v ++ b, j) ∉ ({(b, 2), (b, 3)} : Set (Vertex × Fin 4))
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or]
    have eqnil (h : v ++ b = b) : v = [] :=
      List.append_cancel_right (by simpa using h : v ++ b = [] ++ b)
    constructor <;> rintro ⟨hv, rfl⟩ <;> rcases hj with hv' | hx <;> simp_all
  have hd : Measurable[fields M T] (M.delay b) := measurable_coord M (i := (b, 2)) (by simp [T])
  have hq : Measurable[fields M T] (M.duration b) := measurable_coord M (i := (b, 3)) (by simp [T])
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (disjoint_fields hm hi disjoint_compl_left) htime.comap_le) (hd.prodMk hq).comap_le

private lemma indep_clocks {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {μ : Measure Ω}
    (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ) (b : Vertex) :
    IndepFun (fun ω => infectionTime M ω b) (fun ω => (M.delay b ω, M.duration b ω)) μ :=
  indep_clocks_of_local hm hi b _ fun m h =>
    Measurable.iInf (@measurable_pathValue_local Ω m M b h)

private abbrev descendants (b : Vertex) : Set (Vertex × Fin 4) := {i | ∃ u : Vertex, i.1 = u ++ b}

private noncomputable def depthAttempt {Ω : Type*} (M : TreeMarks Ω) (b : Vertex) (n : ℕ)
    (ω : Ω) := depthTime M ω b n + edgeTime M ω b

private lemma measurable_depth_local {Ω : Type*} [MeasurableSpace Ω] (M : TreeMarks Ω)
    (b : Vertex) (h : ∀ (v : Vertex) (j : Fin 4), v ≠ [] ∨ j.val < 2 →
      Measurable (encodedMark M (v ++ b, j))) (n : ℕ) :
    Measurable (fun ω => depthTime M ω b n) := by
  apply Measurable.iInf
  intro v
  by_cases hv : v.length < n
  · simpa [hv] using measurable_pathValue_local M b h v
  · simp [hv]

private lemma measurable_attempt_local {Ω : Type*} [MeasurableSpace Ω] (M : TreeMarks Ω)
    (b : Vertex) (h : ∀ i ∈ descendants b, Measurable (encodedMark M i)) (n : ℕ) :
    Measurable (depthAttempt M b n) := by
  have hd : Measurable (M.delay b) := h (b, 2) ⟨[], rfl⟩
  have hq : Measurable (M.duration b) := h (b, 3) ⟨[], rfl⟩
  exact (measurable_depth_local M b (fun v j _ => h _ ⟨v, rfl⟩) n).add
    (Measurable.ite (measurableSet_lt hd hq) hd.ennreal_ofReal measurable_const)

private lemma depth_indep_clocks {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {μ : Measure Ω}
    (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ)
    (b : Vertex) (n : ℕ) :
    IndepFun (fun ω => depthTime M ω b n) (fun ω => (M.delay b ω, M.duration b ω)) μ :=
  indep_clocks_of_local hm hi b _ fun m h => @measurable_depth_local Ω m M b h n

private lemma degree_event {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {b : Vertex}
    (h : Measurable (encodedMark M (b, 0))) (m : ℕ) : MeasurableSet {ω | M.offspring b ω = m} := by
  have h' : Measurable (fun ω => (M.offspring b ω : ℝ)) := h
  simpa using measurableSet_eq_fun h' (measurable_const (a := (m : ℝ)))

private lemma susceptible_event {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {b : Vertex}
    (h : Measurable (encodedMark M (b, 1))) :
    MeasurableSet {ω | M.initiallyInfected b ω = false} := by
  have e : {ω | M.initiallyInfected b ω = false} = {ω | encodedMark M (b, 1) ω = 0} := by
    ext ω; simp [encodedMark]
  rw [e]
  exact measurableSet_eq_fun h measurable_const

private lemma split_event {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {μ : Measure Ω}
    (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ)
    {s t : Set (Vertex × Fin 4)} (hd : Disjoint s t) {A B : Set Ω}
    (ha : MeasurableSet[fields M s] A) (hb : MeasurableSet[fields M t] B) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  simp only [Measure.real,
    ((disjoint_fields hm hi hd).indepSet_of_measurableSet ha hb).measure_inter_eq_mul,
    ENNReal.toReal_mul]

private def seen (b : Vertex) (m : ℕ) : Set (Vertex × Fin 4) :=
  {i | i.1 = b ∨ ∃ j < m, i ∈ descendants (j :: b)}

private lemma seen_disjoint (b : Vertex) (m : ℕ) : Disjoint (seen b m) (descendants (m :: b)) := by
  apply Set.disjoint_left.mpr
  rintro ⟨u, z⟩ (h | ⟨j, hj, v, hv⟩) ⟨w, hw⟩
  · have e : (w ++ [m]) ++ b = [] ++ b := by simpa using hw.symm.trans h
    simpa using List.append_cancel_right e
  · have e : (w ++ [m]) ++ b = (v ++ [j]) ++ b := by simpa using hw.symm.trans hv
    have elast := congrArg List.getLast? (List.append_cancel_right e)
    simp at elast
    omega

-- At fixed offspring count, successive child subtrees use disjoint sets of independent marks.
private lemma branch_factor {Ω : Type*} [MeasurableSpace Ω] {M : TreeMarks Ω} {μ : Measure Ω}
    (hm : ∀ i, Measurable (encodedMark M i)) (hi : iIndepFun (encodedMark M) μ) (b : Vertex)
    (n m : ℕ) (x : ℝ≥0∞) (v : ℝ) (hv : ∀ j, μ.real {ω | x ≤ depthAttempt M (j :: b) n ω} = v) :
    μ.real {ω | (M.offspring b ω = m ∧ M.initiallyInfected b ω = false) ∧
      ∀ j < m, x ≤ depthAttempt M (j :: b) n ω} =
      μ.real {ω | M.offspring b ω = m} * μ.real {ω | M.initiallyInfected b ω = false} * v ^ m := by
  let A : Set Ω := {ω | M.offspring b ω = m} ∩ {ω | M.initiallyInfected b ω = false}
  let B (j : ℕ) : Set Ω := {ω | x ≤ depthAttempt M (j :: b) n ω}
  let E (k : ℕ) : Set Ω := {ω | ω ∈ A ∧ ∀ j < k, ω ∈ B j}
  have ha : μ.real A = _ := split_event (M := M) hm hi
    (s := {(b, 0)}) (t := {(b, 1)}) (by simp)
    (@degree_event Ω (fields M {(b, 0)}) M b (measurable_coord M (by simp)) m)
    (@susceptible_event Ω (fields M {(b, 1)}) M b (measurable_coord M (by simp)))
  have hE (k : ℕ) : MeasurableSet[fields M (seen b k)] (E k) := by
    have hd : MeasurableSet[fields M (seen b k)] {ω | M.offspring b ω = m} :=
      @degree_event Ω (fields M (seen b k)) M b (measurable_coord M (Or.inl rfl)) m
    have hf : MeasurableSet[fields M (seen b k)] {ω | M.initiallyInfected b ω = false} :=
      @susceptible_event Ω (fields M (seen b k)) M b (measurable_coord M (Or.inl rfl))
    have hB (j : ℕ) (hj : j < k) : MeasurableSet[fields M (seen b k)] (B j) :=
      measurableSet_le measurable_const (@measurable_attempt_local Ω (fields M (seen b k)) M _
        (fun i hi => measurable_coord M (Or.inr ⟨j, hj, hi⟩)) n)
    have allB : MeasurableSet[fields M (seen b k)] {ω | ∀ j < k, ω ∈ B j} := by
      simp only [ofPred_forall]
      exact .iInter fun j => .iInter (hB j)
    exact (hd.inter hf).inter allB
  have prod (k : ℕ) : μ.real (E k) = μ.real A * v ^ k := by
    induction k with
    | zero => simp [E]
    | succ k ih =>
      have ee : E (k + 1) = E k ∩ B k := by
        ext ω
        change (ω ∈ A ∧ ∀ j < k + 1, ω ∈ B j) ↔ (ω ∈ A ∧ ∀ j < k, ω ∈ B j) ∧ ω ∈ B k
        rw [Nat.forall_lt_succ_right]; tauto
      rw [ee, split_event hm hi (seen_disjoint b k) (hE k)
        (measurableSet_le measurable_const
          (@measurable_attempt_local Ω (fields M (descendants (k :: b)))
          M _ (fun _ h => measurable_coord M h) n)), ih, hv, pow_succ, mul_assoc]
  exact (prod m).trans (by rw [ha])

private lemma prob_pair_event {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) {s : Set (α × β)}
    (hs : MeasurableSet s) : μ.real {ω | (X ω, Y ω) ∈ s} =
      ∫ x, (μ.map Y).real (Prod.mk x ⁻¹' s) ∂μ.map X := by
  have mx : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have my : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  change μ.real ((fun ω => (X ω, Y ω)) ⁻¹' s) = _
  rw [← map_measureReal_apply (hX.prodMk hY) hs,
    h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    ← integral_indicator_one hs,
    integral_prod (s.indicator 1) ((integrable_const (1 : ℝ)).indicator hs)]
  congr 1
  funext x
  exact integral_indicator_one (measurable_prodMk_left hs)

private lemma mark_mass {r : ℝ → ℝ} (hr : IsWaitingDensity r) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun a => ENNReal.ofReal (r a))).real s = ∫ a in s, r a := by
  rw [Measure.real, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hr.2.1.integrableOn
    (.of_forall hr.2.2.1), ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => hr.2.2.1 x)]

-- Integrating out the duration weights each accepted delay by its survival probability.
private lemma clock_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (b : Vertex) {F : ℝ → ℝ}
    (hF : Measurable F) (hf : ∀ a, F a ∈ Icc 0 1) :
    (∫ u : ℝ × ℝ, (if u.1 < u.2 then F u.1 else 0)
      ∂μ.map (fun ω => (M.delay b ω, M.duration b ω))) =
      ∫ a, transmissionDensity τ q a * F a := by
  have hd : Measurable (M.delay b) := law.1 (b, 2)
  have hh : Measurable (M.duration b) := law.1 (b, 3)
  have ind : IndepFun (M.delay b) (M.duration b) μ :=
    law.2.1.indepFun (i := (b, (2 : Fin 4))) (j := (b, (3 : Fin 4))) (by simp)
  have md : IsProbabilityMeasure (μ.map (M.delay b)) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  have mq : IsProbabilityMeasure (μ.map (M.duration b)) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  have hi : Integrable (fun u : ℝ × ℝ => if u.1 < u.2 then F u.1 else 0)
      ((μ.map (M.delay b)).prod (μ.map (M.duration b))) := by
    apply (integrable_const (1 : ℝ)).mono'
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (hF.comp measurable_fst)
        measurable_const).aestronglyMeasurable
    exact .of_forall fun u => by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hf u.1).1, (hf u.1).2]
  rw [ind.map_prod_eq_prod_map_map hd.aemeasurable hh.aemeasurable, integral_prod _ hi]
  have inn (a : ℝ) : (∫ v, (if a < v then F a else 0) ∂μ.map (M.duration b)) =
      survival q a * F a := by
    change (∫ v, (Ioi a).indicator (fun _ => F a) v ∂_) = _
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, law.2.2.2.2.2 b,
      mark_mass hq measurableSet_Ioi, setIntegral_congr_set Ioi_ae_eq_Ici]
    rfl
  simp only [inn, law.2.2.2.2.1 b, integral_withDensity_eq_integral_toReal_smul hτ.1.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hτ.2.2.1 _), smul_eq_mul,
    transmissionDensity, mul_assoc]

private lemma attempt_before {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (b : Vertex) {X : Ω → ℝ≥0∞}
    (hm : Measurable X) (hi : IndepFun X (fun ω => (M.delay b ω, M.duration b ω)) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | X ω + edgeTime M ω b < ENNReal.ofReal t} =
      ∫ a in (0 : ℝ)..t, transmissionDensity τ q a * μ.real {ω | X ω < ENNReal.ofReal (t - a)} := by
  have hd : Measurable (M.delay b) := law.1 (b, 2)
  have hh : Measurable (M.duration b) := law.1 (b, 3)
  let s : Set ((ℝ × ℝ) × ℝ≥0∞) :=
    {w | w.1.1 < w.1.2 ∧ w.2 + ENNReal.ofReal w.1.1 < ENNReal.ofReal t}
  have hs : MeasurableSet s := (measurableSet_lt (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst)).inter (measurableSet_lt (measurable_snd.add
      (measurable_fst.comp measurable_fst).ennreal_ofReal) measurable_const)
  have es : {ω | X ω + edgeTime M ω b < ENNReal.ofReal t} =
      {ω | ((M.delay b ω, M.duration b ω), X ω) ∈ s} := by
    ext ω
    simp only [mem_ofPred_eq, edgeTime, s]
    split_ifs <;> simp_all
  let F (a : ℝ) := (μ.map X).real {x | x + ENNReal.ofReal a < ENNReal.ofReal t}
  have mx : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hF : Measurable F :=
    (measurable_measure_prodMk_left (ν := μ.map X)
      (s := {w : ℝ × ℝ≥0∞ | w.2 + ENNReal.ofReal w.1 < ENNReal.ofReal t})
      (measurableSet_lt (measurable_snd.add measurable_fst.ennreal_ofReal)
        measurable_const)).ennreal_toReal
  have hsection (u : ℝ × ℝ) : (μ.map X).real (Prod.mk u ⁻¹' s) =
      if u.1 < u.2 then F u.1 else 0 := by
    by_cases h : u.1 < u.2 <;> simp [s, F, h]
  rw [es, prob_pair_event (hd.prodMk hh) hm hi.symm hs]
  simp only [hsection]
  rw [clock_integral law hτ hq b hF (fun a => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩),
    intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc]
  calc
    _ = ∫ a in Icc 0 t, transmissionDensity τ q a * F a := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      by_cases h : a < 0
      · simp [transmissionDensity, hτ.2.2.2.1 a h]
      · have hta : t < a := lt_of_not_ge fun hat => ha ⟨le_of_not_gt h, hat⟩
        have bad (x : ℝ≥0∞) : ¬ x + ENNReal.ofReal a < ENNReal.ofReal t :=
          not_lt.mpr ((ENNReal.ofReal_le_ofReal hta.le).trans le_add_self)
        simp [F, bad]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro a ha
      have e : ENNReal.ofReal t = ENNReal.ofReal (t - a) + ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1, sub_add_cancel]
      simp only [F, e, ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top]
      exact congrArg (transmissionDensity τ q a * ·) (map_measureReal_apply hm measurableSet_Iio)

private lemma depth_susceptible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q) (hp : IsDegreeLaw p)
    (hz : z ∈ Icc 0 1) (b : Vertex) (n : ℕ) {t : ℝ} (ht : 0 < t) {v : ℝ} (hvi : v ∈ Icc 0 1)
    (hv : ∀ j, μ.real {ω | ENNReal.ofReal t ≤ depthAttempt M (j :: b) n ω} = v) :
    μ.real {ω | ENNReal.ofReal t ≤ depthTime M ω b (n + 1)} =
      z * (if b = [] then G₀ p v else G₁ p v) := by
  let B (k : ℕ) : Set Ω := {ω | (M.offspring b ω = k ∧ M.initiallyInfected b ω = false) ∧
    ∀ j < k, ENNReal.ofReal t ≤ depthAttempt M (j :: b) n ω}
  have partition : {ω | ENNReal.ofReal t ≤ depthTime M ω b (n + 1)} = ⋃ k, B k := by
    ext ω
    simp only [mem_ofPred_eq, depth_succ, pathValue_nil, mem_iUnion, B]
    cases M.initiallyInfected b ω <;> simp [ht.not_ge, depthAttempt]
  have mb (k : ℕ) : MeasurableSet (B k) := by
    have m : MeasurableSet {ω | ∀ j < k, ENNReal.ofReal t ≤ depthAttempt M (j :: b) n ω} := by
      simp only [ofPred_forall]
      exact .iInter fun j => .iInter fun _ => measurableSet_le measurable_const
        (measurable_attempt_local M _ (fun i _ => law.1 i) n)
    exact ((degree_event (law.1 (b, 0)) k).inter (susceptible_event (law.1 (b, 1)))).inter m
  have dis : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.1.symm.trans hj.1.1)
  have pin : μ.real {ω | M.initiallyInfected b ω = false} = z := by
    have e : {ω | M.initiallyInfected b ω = false} =
        {ω | M.initiallyInfected b ω = true}ᶜ := by ext ω; simp
    have mh : MeasurableSet {ω | M.initiallyInfected b ω = true} := by
      have := (susceptible_event (law.1 (b, 1))).compl
      simpa [e] using this
    rw [e, measureReal_compl mh, show μ.real univ = 1 by simp [Measure.real],
      Measure.real, law.2.2.2.1 b,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2)]; ring
  let d (k : ℕ) := if b = [] then p k else ((k + 1 : ℕ) : ℝ) * p (k + 1) / meanDegree p
  have hd (k : ℕ) : 0 ≤ d k := by
    unfold d
    split_ifs
    · exact hp.1 k
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp.1 _)) hp.2.2.2.2.le
  have hB (k : ℕ) : (μ (B k)).toReal = z * (d k * v ^ k) := by
    change μ.real (B k) = _
    rw [show μ.real (B k) = _ from branch_factor law.1 law.2.1 b n k _ v hv, pin,
      Measure.real, law.2.2.1 b k, ENNReal.toReal_ofReal (hd k)]
    dsimp only [d]; ring
  rw [partition, Measure.real, measure_iUnion dis mb,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simp_rw [hB]
  rw [tsum_mul_left]
  congr 1
  by_cases hb : b = []
  · simp [d, hb, G₀]
  · simp only [d, ite_eq_right hb, G₁, div_eq_mul_inv]
    rw [(weighted_summable hp hvi).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_one_sub_one]
    rw [← tsum_mul_right]
    congr 1
    funext k
    ring

private lemma less_complement {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} (hm : Measurable X) (a : ℝ≥0∞) :
    μ.real {ω | X ω < a} = 1 - μ.real {ω | a ≤ X ω} := by
  have e : {ω | X ω < a} = {ω | a ≤ X ω}ᶜ := by ext; simp
  rw [e, measureReal_compl (measurableSet_le measurable_const hm),
    show μ.real univ = 1 by simp [Measure.real]]

-- The depth-n cavity no-attempt probability is exactly the nth upper renewal iterate.
private lemma depth_attempt_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q) (hp : IsDegreeLaw p)
    (hz : z ∈ Icc 0 1) (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) (n : ℕ) :
    ∀ b : Vertex, b ≠ [] → ∀ t, 0 ≤ t →
      μ.real {ω | ENNReal.ofReal t ≤ depthAttempt M b n ω} = upper p z τ q n t := by
  induction n with
  | zero => intro b hb t ht; simp [upper, depthAttempt, depthTime]
  | succ n ih =>
    intro b hb t ht
    let X := fun ω => depthTime M ω b (n + 1)
    have hm : Measurable X := measurable_depth_local M b (fun v j _ => law.1 _) _
    have he := attempt_before law hτ hq b hm (depth_indep_clocks law.1 law.2.1 b (n + 1)) ht
    have hcomp := less_complement (μ := μ)
      (measurable_attempt_local M b (fun i _ => law.1 i) (n + 1)) (ENNReal.ofReal t)
    change μ.real {ω | depthAttempt M b (n + 1) ω < ENNReal.ofReal t} = _ at he
    rw [hcomp] at he
    change _ = step p z τ q (upper p z τ q n) t
    rw [step_interval hτ _ ht]
    suffices h : (∫ a in (0 : ℝ)..t,
        transmissionDensity τ q a * μ.real {ω | X ω < ENNReal.ofReal (t - a)}) =
        ∫ a in (0 : ℝ)..t, transmissionDensity τ q a * (1 - z * G₁ p (upper p z τ q n (t - a)))
        by linarith
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro a ha
    have hpos := sub_pos.mpr ha.2
    have hn := depth_susceptible law hp hz b n hpos ((upper_valid hp hz hτ hq n).2 (t - a))
      (fun j => ih (j :: b) (by simp) (t - a) hpos.le)
    simp only [ite_eq_right hb] at hn
    simp only [less_complement (μ := μ) hm, X, hn]

private lemma depth_antitone {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (b : Vertex) :
    Antitone (depthTime M ω b) := by
  intro n m h
  apply iInf_mono
  intro v
  by_cases hn : v.length < n
  · simp [hn, hn.trans_le h]
  · simp [hn]

private lemma limit_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (X n)) (ha : ∀ ω, Antitone (fun n => X n ω))
    (a : ℝ≥0∞) : Tendsto (fun n => μ.real {ω | a ≤ X n ω}) atTop
      (𝓝 (μ.real {ω | a ≤ ⨅ n, X n ω})) := by
  let s (n : ℕ) := {ω | a ≤ X n ω}
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun n => (measurableSet_le measurable_const (hm n)).nullMeasurableSet)
    (fun n m h ω hw => hw.trans (ha ω h)) ⟨0, measure_ne_top _ _⟩
  have eq : ⋂ n, s n = {ω | a ≤ ⨅ n, X n ω} := by ext ω; simp [s, le_iInf_iff]
  rw [eq] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h

-- Approach from the right to recover strict tails without assuming the infimum is attained.
private lemma strict_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (h : ∀ x, 0 < x → μ.real {ω | ENNReal.ofReal x ≤ X ω} = f x) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ENNReal.ofReal t < X ω} = f t := by
  let u (n : ℕ) : ℝ := t + 1 / ((n : ℝ) + 1)
  have hu (n : ℕ) : t < u n := lt_add_of_pos_right _ (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hl : Tendsto u atTop (𝓝 t) := by simpa [u] using
    ((tendsto_const_nhds (x := t) (f := atTop)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let s (n : ℕ) := {ω | ENNReal.ofReal (u n) ≤ X ω}
  have hs : Monotone s := by
    intro n m h ω hw
    apply le_trans (ENNReal.ofReal_le_ofReal (show u m ≤ u n from ?_)) hw
    dsimp [u]
    gcongr
  have eq : ⋃ n, s n = {ω | ENNReal.ofReal t < X ω} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr (hu n)).trans_le hn
    · intro hw
      obtain ⟨n, hn⟩ := ((ENNReal.tendsto_ofReal hl).eventually_lt_const hw).exists
      exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) hs
  rw [eq] at hμ
  have hv : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (f t)) := by
    have := (hc t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl, .of_forall fun n => (ht.trans (hu n).le)⟩)
    exact this.congr (fun n => (h _ (ht.trans_lt (hu n))).symm)
  exact tendsto_nhds_unique ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hμ) hv

private lemma tree_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q) (hp : IsDegreeLaw p)
    (hz : z ∈ Icc 0 1) (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ENNReal.ofReal t < cavityAttemptTime M ω} = upperLimit p z τ q t ∧
    μ.real {ω | ENNReal.ofReal t < infectionTime M ω []} = z * G₀ p (upperLimit p z τ q t) := by
  let U := upperLimit p z τ q
  obtain ⟨hU, hfix⟩ := upperLimit_fixed hp hz hτ hq
  have hUc : Continuous U := by
    change Continuous (upperLimit p z τ q)
    rw [hfix]; exact (step_integrable_continuous hp hz hτ hq hU).2
  have hu (t : ℝ) : Tendsto (fun n => upper p z τ q n t) atTop (𝓝 (U t)) :=
    tendsto_atTop_ciInf (fun _ _ h => upper_anti hp hz hτ hq h t)
      ⟨0, forall_mem_range.mpr fun n => ((upper_valid hp hz hτ hq n).2 t).1⟩
  constructor
  · apply strict_tail hUc.continuousOn _ ht
    intro u hpos
    have he (ω : Ω) : cavityAttemptTime M ω = ⨅ n, depthAttempt M [0] n ω := by
      rw [cavityAttemptTime, time_eq_iInf_depth, ENNReal.iInf_add]
      simp only [depthAttempt, edgeTime]
      split_ifs <;> simp
    simp only [he]
    have hlim := limit_tail (μ := μ) (X := fun n => depthAttempt M [0] n)
      (fun n => measurable_attempt_local M _ (fun i _ => law.1 i) n)
      (fun ω _ _ h => add_le_add_left (depth_antitone M ω [0] h) _) (ENNReal.ofReal u)
    exact tendsto_nhds_unique hlim ((hu u).congr (fun n =>
      (depth_attempt_prob law hp hz hτ hq n [0] (by simp) u hpos.le).symm))
  · apply strict_tail (f := fun u => z * G₀ p (U u))
      (continuousOn_const.mul ((g₀_facts hp).2.2.comp hUc.continuousOn (fun x _ => hU.2 x))) _ ht
    intro u hpos
    simp only [time_eq_iInf_depth]
    have hlim := limit_tail (μ := μ) (X := fun n ω => depthTime M ω [] n)
      (fun n => measurable_depth_local M _ (fun _ _ _ => law.1 _) n)
      (fun ω => depth_antitone M ω []) (ENNReal.ofReal u)
    have hf : Tendsto (fun n => z * G₀ p (upper p z τ q n u)) atTop (𝓝 (z * G₀ p (U u))) :=
      tendsto_const_nhds.mul (((g₀_facts hp).2.2 _ (hU.2 _)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu u, .of_forall fun n => (upper_valid hp hz hτ hq n).2 u⟩))
    apply tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1))
    apply hf.congr
    intro n
    symm
    simpa [Function.comp_apply] using depth_susceptible law hp hz [] n hpos
      ((upper_valid hp hz hτ hq n).2 u)
      (fun j => depth_attempt_prob law hp hz hτ hq n [j] (by simp) u hpos.le)

private lemma recovery_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q) (hq : IsWaitingDensity q)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | infectionTime M ω [] + ENNReal.ofReal (M.duration [] ω) ≤ ENNReal.ofReal t} =
      ∫ a in (0 : ℝ)..t, q a * μ.real {ω | infectionTime M ω [] ≤ ENNReal.ofReal (t - a)} := by
  let X (ω : Ω) := infectionTime M ω []
  have hm : Measurable X := measurable_time M law.1 []
  have hd : Measurable (M.duration []) := law.1 ([], 3)
  have hi : IndepFun (M.duration []) X μ :=
    ((indep_clocks law.1 law.2.1 []).comp measurable_id measurable_snd).symm
  let s : Set (ℝ × ℝ≥0∞) := {w | w.2 + ENNReal.ofReal w.1 ≤ ENNReal.ofReal t}
  have hs : MeasurableSet s :=
    measurableSet_le (measurable_snd.add measurable_fst.ennreal_ofReal) measurable_const
  let F (a : ℝ) := (μ.map X).real (Prod.mk a ⁻¹' s)
  change μ.real {ω | (M.duration [] ω, X ω) ∈ s} = _
  rw [prob_pair_event hd hm hi hs, law.2.2.2.2.2 [],
    integral_withDensity_eq_integral_toReal_smul hq.1.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hq.2.2.1 _), smul_eq_mul]
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioc_ae_eq_Icc]
  calc
    _ = ∫ a in Icc 0 t, q a * F a := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      by_cases h : a < 0
      · simp [hq.2.2.2.1 a h]
      · have hta : t < a := lt_of_not_ge fun hat => ha ⟨le_of_not_gt h, hat⟩
        have bad (x : ℝ≥0∞) : ¬ x + ENNReal.ofReal a ≤ ENNReal.ofReal t := not_le.mpr
          (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hta).trans_le le_add_self)
        simp [F, s, bad]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro a ha
      have e : ENNReal.ofReal t = ENNReal.ofReal (t - a) + ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1, sub_add_cancel]
      simp only [F, s, Set.preimage_ofPred_eq, e,
        ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top]
      exact congrArg (q a * ·) (map_measureReal_apply hm measurableSet_Iic)

private lemma infected_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {X D : Ω → ℝ≥0∞} (hx : Measurable X) (hd : Measurable D) (a : ℝ≥0∞) :
    μ.real {ω | X ω ≤ a ∧ a < X ω + D ω} =
      1 - μ.real {ω | a < X ω} - μ.real {ω | X ω + D ω ≤ a} := by
  have ep : {ω | X ω ≤ a ∧ a < X ω + D ω} ∪ {ω | X ω + D ω ≤ a} = {ω | a < X ω}ᶜ := by
    ext ω
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_lt]
    have ha : X ω ≤ X ω + D ω := le_self_add
    grind
  have ds : Disjoint {ω | X ω ≤ a ∧ a < X ω + D ω} {ω | X ω + D ω ≤ a} :=
    Set.disjoint_left.mpr fun _ h k => (not_lt.mpr k) h.2
  have he := congrArg μ.real ep
  rw [measureReal_union ds (measurableSet_le (hx.add hd) measurable_const),
    measureReal_compl (measurableSet_lt measurable_const hx),
    show μ.real univ = 1 by simp [Measure.real]] at he
  linarith

private lemma root_probabilities {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M : TreeMarks Ω} (law : IsConfigurationTreeLaw μ M p z τ q) (hp : IsDegreeLaw p)
    (hz : z ∈ Icc 0 1) (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q)
    {Θ S I R : ℝ → ℝ} {B C : Measure ℝ} (he : IsEBCM p z τ q Θ S I R B C) (t : ℝ) (ht : 0 ≤ t) :
    Θ t = μ.real {ω | ENNReal.ofReal t < cavityAttemptTime M ω} ∧
    S t = μ.real {ω | ENNReal.ofReal t < infectionTime M ω []} ∧
    I t = μ.real {ω | infectionTime M ω [] ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < infectionTime M ω [] + ENNReal.ofReal (M.duration [] ω)} ∧
    R t = μ.real {ω | infectionTime M ω [] +
        ENNReal.ofReal (M.duration [] ω) ≤ ENNReal.ofReal t} := by
  obtain ⟨_, _, _, hm⟩ := upperLimit_mp hp hz hτ hq
  have hH := (same_trajectories hp hz hτ hq hm he).1
  have hc := ecore_to_mpcore hp hz hτ hq he.1
  have hS (x : ℝ) (hx : 0 ≤ x) : S x = μ.real {ω | ENNReal.ofReal x < infectionTime M ω []} := by
    rw [(hc.2.2.2 x hx).2.1, hH hx, (tree_tails law hp hz hτ hq hx).2]
  have hx := measurable_time M law.1 []
  have hR : R t = μ.real
      {ω | infectionTime M ω [] + ENNReal.ofReal (M.duration [] ω) ≤ ENNReal.ofReal t} := by
    rw [(hc.2.2.2 t ht).2.2.1, recovery_probability law hq ht]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le ht] at ha
    have heq (x : ℝ) : μ.real {ω | infectionTime M ω [] ≤ ENNReal.ofReal x} =
        1 - μ.real {ω | ENNReal.ofReal x < infectionTime M ω []} := by
      have ec : {ω | infectionTime M ω [] ≤ ENNReal.ofReal x} =
          {ω | ENNReal.ofReal x < infectionTime M ω []}ᶜ := by ext; simp
      rw [ec, measureReal_compl (measurableSet_lt measurable_const hx),
        show μ.real univ = 1 by simp [Measure.real]]
    simp only [heq, hS (t - a) (sub_nonneg.mpr ha.2)]
  refine ⟨(hH ht).trans (tree_tails law hp hz hτ hq ht).1.symm, hS t ht, ?_, hR⟩
  have hd : Measurable (M.duration []) := law.1 ([], 3)
  rw [(hc.2.2.2 t ht).2.2.2, hS t ht, hR]
  exact (infected_probability hx hd.ennreal_ofReal _).symm

/-- **Equivalence and exactness of the message-passing and edge-based compartmental models.**
Let `p` be a degree law with finite positive mean, `z ∈ [0, 1]` the initially susceptible
fraction, and `τ`, `q` probability densities of the transmission delay and the infectious
duration on `[0, ∞)`, and let `μ` be a probability measure carrying the marks of a rooted tree
with the law `IsConfigurationTreeLaw μ M p z τ q`. Then a greatest bounded message-passing
solution (`IsMP`) and a greatest bounded EBCM solution (`IsEBCM`) exist. For any two such
solutions, for all `t ≥ 0`, `Θ t = H t` and the two models' `S`, `I` and `R` agree, and
`Θ t` is the probability that the cavity attempt time of vertex `[0]` exceeds `t`, `S t` the
probability that the root's infection time exceeds `t`, `I t` the probability that the root
is infected by time `t` and not yet recovered, and `R t` the probability that the root has
recovered by time `t`.

Sources: N. Sherborne, J. C. Miller, K. B. Blyuss and I. Z. Kiss,
"Mean-field models for non-Markovian epidemics on networks", Journal of Mathematical Biology
76 (2018), 755–778, Section 2, Theorem 1, https://doi.org/10.1007/s00285-017-1155-0;
B. Karrer and M. E. J. Newman, "Message passing approach for general epidemic models",
Physical Review E 82 (2010), 016101, https://doi.org/10.1103/PhysRevE.82.016101. Theorem 1
states that the two models give identical trajectories; the sources do not prove the
existence clauses or the characterization by greatest bounded solutions. -/
public theorem messagePassing_ebcm_equivalence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : TreeMarks Ω) (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ)
    (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q)
    (hmarks : IsConfigurationTreeLaw μ M p z τ q) :
    (∃ H S I R, IsMP p z τ q H S I R) ∧
    (∃ Θ S I R B C, IsEBCM p z τ q Θ S I R B C) ∧
    ∀ H Θ Smp Imp Rmp Seb Ieb Reb B C,
      IsMP p z τ q H Smp Imp Rmp → IsEBCM p z τ q Θ Seb Ieb Reb B C →
      EqOn Θ H (Ici 0) ∧ EqOn Seb Smp (Ici 0) ∧
      EqOn Ieb Imp (Ici 0) ∧ EqOn Reb Rmp (Ici 0) ∧
      ∀ t, 0 ≤ t →
        Θ t = μ.real {ω | ENNReal.ofReal t < cavityAttemptTime M ω} ∧
        Seb t = μ.real {ω | ENNReal.ofReal t < infectionTime M ω []} ∧
        Ieb t = μ.real {ω | infectionTime M ω [] ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < infectionTime M ω [] + ENNReal.ofReal (M.duration [] ω)} ∧
        Reb t = μ.real {ω | infectionTime M ω [] +
          ENNReal.ofReal (M.duration [] ω) ≤ ENNReal.ofReal t} := by
  obtain ⟨S, I, R, B, C, hm, he⟩ := joint_solution hp hz hτ hq
  refine ⟨⟨upperLimit p z τ q, S, I, R, hm⟩, ⟨upperLimit p z τ q, S, I, R, B, C, he⟩, ?_⟩
  intro H Θ Smp Imp Rmp Seb Ieb Reb B' C' hmp heb
  obtain ⟨hΘ, hS, hI, hR⟩ := same_trajectories hp hz hτ hq hmp heb
  exact ⟨hΘ, hS, hI, hR, fun t ht => root_probabilities hmarks hp hz hτ hq heb t ht⟩

end WantedExt.Biology.MessagePassingEBCMWanted
