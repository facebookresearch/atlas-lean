/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Probability.Statistics.ANOVA.OneWay
import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.ContinuousDistributions
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-!
# Endpoint conditioning in Brownian realized variance

The grid increments are independent normals. Removing their arithmetic mean removes exactly
the endpoint component, leaving an independent residual sum of squares. Under endpoint
conditioning the removed term is still negligible on the central-limit scale.
-/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Realized variance on a regular unit-time grid.** The realized variance $Q_n$ of a path
is the sum of the squared increments on the $n$ equal subintervals of $[0,1]$.

Source: O. E. Barndorff-Nielsen, S. E. Graversen, J. Jacod, M. Podolskij and N. Shephard,
*A Central Limit Theorem for Realised Power and Bipower Variations of Continuous Semimartingales*,
[§1, (1.1), p. 2](https://www.nuff.ox.ac.uk/Economics/papers/2004/W29/BN-G-J-P-S_fest.pdf#page=2),
at time one. -/
@[expose] public noncomputable def unitRealizedVariance (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (B ((i + 1 : ℕ) / n) ω - B ((i : ℝ≥0) / n) ω) ^ 2

namespace RealizedVariance
noncomputable section

private abbrev inc (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω) :=
  B (((k + 1 : ℕ) : ℝ≥0) / n) ω - B ((k : ℝ≥0) / n) ω
private abbrev row (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) := inc B n i ω

private lemma lawInc (hB : IsPreBrownianReal B P) (n k : ℕ) :
    HasLaw (inc B n k) (gaussianReal 0 (1 / n)) P := by
  unfold inc
  simpa only [one_mul, Nat.cast_add_one] using hB.hasLaw_increment_uniformMesh 1 n k

private lemma indInc (hB : IsPreBrownianReal B P) (n : ℕ) : iIndepFun (inc B n) P := by
  unfold inc
  simpa only [one_mul, Nat.cast_add_one] using hB.iIndepFun_increment_uniformMesh 1 n

private lemma rowLaw (hB : IsPreBrownianReal B P) (n : ℕ) :
    HasLaw (row B n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (1 / n)) P :=
  ((indInc hB n).precomp (g := Fin.val) Fin.val_injective).hasLaw_pi (fun i ↦ lawInc hB n i)

omit [MeasurableSpace Ω] in
private lemma qv_eq_sum (n : ℕ) (ω : Ω) : unitRealizedVariance B n ω = ∑ i, (row B n ω i) ^ 2 := by
  exact Finset.sum_range _

private lemma telescope (hB : IsPreBrownianReal B P) {n : ℕ} (hn : n ≠ 0) :
    ∀ᵐ ω ∂P, ∑ i, row B n ω i = B 1 ω := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
  have h := Finset.sum_range_sub (fun k : ℕ ↦ B ((k : ℝ≥0) / n) ω) n
  simpa only [Finset.sum_range, Nat.cast_zero, zero_div, h0, sub_zero,
    div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ≥0) ≠ 0)] using h

private lemma amQV (hB : IsPreBrownianReal B P) (n : ℕ) :
    AEMeasurable (unitRealizedVariance B n) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦ (lawInc hB n i).aemeasurable.pow_const 2

private def rss {n : ℕ} (x : Fin n → ℝ) := ∑ i, (x i - (∑ j, x j) / n) ^ 2
private lemma rss_eq {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    rss x = (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2 / n := by
  let a := (∑ j, x j) / (n : ℝ)
  have he (i) : (x i - a) ^ 2 = (x i) ^ 2 - 2 * a * x i + a ^ 2 := by ring
  change (∑ i, (x i - a) ^ 2) = _
  simp_rw [he]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [a]; field_simp; ring

private lemma endpoint_factor (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 2 ≤ n) :
    let R (ω : Ω) := (n : ℝ) * unitRealizedVariance B n ω - (B 1 ω) ^ 2
    HasLaw R (chiSquareMeasure (n - 1)) P ∧ IndepFun (B 1) R P := by
  intro R
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  have hn0 : n ≠ 0 := by omega
  have hv : (1 / (n : ℝ≥0)) ≠ 0 := by positivity
  let X := row B n
  let v := (1 : ℝ≥0) / n
  have hX := rowLaw hB n
  let f (x : Fin n → ℝ) := (∑ i, x i) / (n : ℝ)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable (rss (n := n)) := by unfold rss; fun_prop
  have hres : (fun ω ↦ (n : ℝ) * rss (X ω)) =ᵐ[P] R := by
    filter_upwards [telescope hB hn0] with ω he
    change ∑ i, X ω i = B 1 ω at he
    rw [rss_eq hn0, he]; dsimp only [R]; rw [qv_eq_sum]
    field_simp; ring
  have hgm (x : Fin n → ℝ) : groupMean (fun _ : Fin n ↦ ()) x () = (∑ j, x j) / n := by
    simp [groupMean]
  have hchi := hasLaw_sumSqWithin_div (fun _ : Fin n ↦ ()) (fun _ ↦ ⟨⟨0, by omega⟩, rfl⟩)
    (by simpa using (show 1 < n by omega)) hv hX
  have hr : HasLaw (fun ω ↦ (n : ℝ) * rss (X ω)) (chiSquareMeasure (n - 1)) P := by
    simpa [X, rss, sumSqWithin, hgm, div_eq_mul_inv, mul_comm] using hchi
  refine ⟨hr.congr hres.symm, ?_⟩
  have hi := indepFun_sampleMean_sumSqDev (n := n) 0 v
  have hdir := (hX.identDistrib
    (HasLaw.id (μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)))).symm.comp
    (hf.prodMk hg)
  have hi' : IndepFun (f ∘ X) (rss ∘ X) P := by
    exact indepFun_of_identDistrib_pair hi hdir
  have hi'' := hi'.comp (measurable_const.mul measurable_id : Measurable (fun x : ℝ ↦ (n : ℝ) * x))
    (measurable_const.mul measurable_id : Measurable (fun x : ℝ ↦ (n : ℝ) * x))
  refine hi''.congr ?_ hres
  filter_upwards [telescope hB hn0] with ω he
  change (n : ℝ) * ((∑ j, X ω j) / n) = B 1 ω
  change ∑ j, X ω j = B 1 ω at he; rw [he]; field_simp

private lemma transfer {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hx : TendstoInDistribution X atTop Z (fun _ ↦ P) μ) (hm : ∀ n, AEMeasurable (Y n) P)
    (he : ∀ᶠ n in atTop, P.map (X n) = P.map (Y n)) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) μ := by
  refine ⟨hm, hx.aemeasurable_limit, hx.tendsto.congr' ?_⟩
  exact he.mono fun n h ↦ Subtype.ext h

private lemma ordinary (hB : IsPreBrownianReal B P) [IsProbabilityMeasure P] :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (unitRealizedVariance B n ω - 1)) atTop
      id (fun _ ↦ P) (gaussianReal 0 2) := by
  let G := inc B 1
  let X (i : ℕ) (ω : Ω) := (G i ω) ^ 2
  have hl (i) : HasLaw (G i) (gaussianReal 0 1) P := by simpa [G] using lawInc hB 1 i
  have hi : iIndepFun X P := (indInc hB 1).comp (fun _ (z : ℝ) ↦ z ^ 2) (by fun_prop)
  have hid (i) : IdentDistrib (X i) (X 0) P P := ((hl i).identDistrib (hl 0)).sq
  have hfour : MemLp (G 0) 4 P := (hl 0).hasGaussianLaw.memLp (by norm_num)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (↑(4 : ℝ≥0) : ℝ≥0∞)⁻¹ + (↑(4 : ℝ≥0) : ℝ≥0∞)⁻¹ = (↑(2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    norm_num⟩
  have hLp : MemLp (X 0) 2 P := by simpa [X, pow_two, Pi.mul_def] using hfour.mul hfour
  have hs := ((hl 0).identDistrib (HasLaw.id (μ := gaussianReal 0 1))).sq
  have hm : (∫ ω, X 0 ω ∂P) = 1 := by
    change (∫ ω, (G 0 ω) ^ 2 ∂P) = 1
    refine hs.integral_eq.trans ?_
    simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 1
  have hv : variance (X 0) P = 2 :=
    hs.variance_eq.trans (by simpa using variance_fun_sq_gaussianReal 1)
  have hN : HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal) (gaussianReal 0 2) := by
    rw [hv]; simp
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hN hLp hi hid
  simp only [hm, mul_one] at clt
  refine transfer clt (fun n ↦ ((amQV hB n).sub_const 1).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let a : ℝ := (√(n : ℝ))⁻¹
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : a ^ 2 = (n : ℝ)⁻¹ := by dsimp [a]; rw [inv_pow, Real.sq_sqrt hn'.le]
  have hz (i : Fin n) : HasLaw (fun ω ↦ a * G i ω) (gaussianReal 0 (1 / n)) P := by
    have hl' := gaussianReal_const_mul (hl i) a
    have he : NNReal.mk (a ^ 2) (sq_nonneg _) = 1 / (n : ℝ≥0) := by apply NNReal.eq; simpa using ha
    simpa only [mul_zero, mul_one, he] using hl'
  have hj := ((indInc hB 1).precomp (g := ((↑) : Fin n → ℕ)) Fin.val_injective).comp
    (fun _ (z : ℝ) ↦ a * z) (fun _ ↦ measurable_const.mul measurable_id)
  have hvec := (hj.hasLaw_pi hz).identDistrib (rowLaw hB n)
  let f (x : Fin n → ℝ) := √(n : ℝ) * ((∑ i, (x i) ^ 2) - 1)
  have h := (hvec.comp (show Measurable f by dsimp only [f]; fun_prop)).map_eq
  convert h using 2
  · funext ω
    change a * ((∑ i ∈ Finset.range n, (G i ω) ^ 2) - n) =
      √(n : ℝ) * ((∑ i : Fin n, (a * G i ω) ^ 2) - 1)
    simp_rw [mul_pow]; rw [← Finset.mul_sum, Finset.sum_range, ha]
    dsimp [a]; field_simp; rw [Real.sq_sqrt hn'.le]
  · funext ω; rw [qv_eq_sum]; rfl

private lemma law_on_endpoint {X : Ω → ℝ} {μ : Measure ℝ} (hB : IsPreBrownianReal B P)
    (hX : HasLaw X μ P) (hi : IndepFun (B 1) X P) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : P (B 1 ⁻¹' S) ≠ 0) : HasLaw X μ (P[|B 1 ⁻¹' S]) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  have hm := hX.aemeasurable.mono_ac (cond_absolutelyContinuous (μ := P) (s := B 1 ⁻¹' S))
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' ((hB.aemeasurable 1).nullMeasurable hS), inter_comm,
    hi.measure_inter_preimage_eq_mul S s hS hs, ← mul_assoc,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _),
    one_mul, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hs, hX.map_eq]

/-- **Endpoint-independent chi-square residual in Brownian realized variance.** On a regular
$n$-interval grid of $[0,1]$ with $n\ge2$, $nQ_n-B_1^2$ is independent of $B_1$ and has the
chi-square distribution with $n-1$ degrees of freedom.

Source: C. J. Geyer, *Normal Random Sample Look-Up*, [Introduction and Distribution of Sample Variance](https://www.stat.umn.edu/geyer/s06/5102/examp/nlook.html),
for the independence of the mean and variance of an independent normal sample and the scaled
chi-square law of its variance. The Brownian endpoint decomposition is not stated there and
is proved here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.realizedVariance_endpoint
    (hB : IsBrownianReal B P)
    {n : ℕ} (hn : 2 ≤ n) :
    let R (ω : Ω) := (n : ℝ) * unitRealizedVariance B n ω - (B 1 ω) ^ 2
    HasLaw R (chiSquareMeasure (n - 1)) P ∧ IndepFun (B 1) R P :=
  endpoint_factor hB.toIsPreBrownianReal hn


private abbrev err (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  √(n : ℝ) * (unitRealizedVariance B n ω - 1)
private abbrev residual (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (n : ℝ) * unitRealizedVariance B n ω - (B 1 ω) ^ 2
private abbrev center (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (residual B n ω - n) / √(n : ℝ)

private lemma err_am (hB : IsPreBrownianReal B P) (n : ℕ) : AEMeasurable (err B n) P :=
  ((amQV hB n).sub_const 1).const_mul _
private lemma center_am (hB : IsPreBrownianReal B P) (n : ℕ) : AEMeasurable (center B n) P :=
  ((((amQV hB n).const_mul _).sub ((hB.aemeasurable 1).pow_const 2)).sub_const _).div_const _

omit [MeasurableSpace Ω] in
private lemma correction (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n ↦ err B n ω - center B n ω) atTop (𝓝 0) := by
  refine (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))) (a := (B 1 ω) ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  dsimp [err, center, residual]; field_simp; rw [Real.sq_sqrt hn'.le]; ring

private lemma center_clt (hB : IsPreBrownianReal B P) [IsProbabilityMeasure P] :
    TendstoInDistribution (center B) atTop id (fun _ ↦ P) (gaussianReal 0 2) := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub (center B) id (ordinary hB) _ (center_am hB)
  apply tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((center_am hB n).sub (err_am hB n)).aestronglyMeasurable)
  exact ae_of_all _ fun ω ↦ by
    change Tendsto (fun n ↦ center B n ω - err B n ω) atTop (𝓝 0)
    simpa only [neg_sub, neg_zero] using (correction B ω).neg

/-- **Joint Gaussian limit of Brownian realized variance and the endpoint.** The pair
$(B_1,\sqrt n(Q_n-1))$ converges in distribution to independent centered Gaussians with
variances one and two, respectively.

Source: O. E. Barndorff-Nielsen, S. E. Graversen, J. Jacod, M. Podolskij and N. Shephard,
*A Central Limit Theorem for Realised Power and Bipower Variations of Continuous Semimartingales*,
[§2.3, Theorem 2.4 and (2.18), p. 9](https://www.nuff.ox.ac.uk/Economics/papers/2004/W29/BN-G-J-P-S_fest.pdf#page=9),
for stable convergence with independent limiting noise. The joint limit with the endpoint and the
variance two, obtained from (2.18) with $r=2$, $s=0$, $\sigma=1$ at time one, are not stated in the
source and are derived here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.realizedVariance_joint_clt
    (hB : IsBrownianReal B P) :
    have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
    TendstoInDistribution (fun (n : ℕ) ω ↦ (B 1 ω, √(n : ℝ) * (unitRealizedVariance B n ω - 1)))
      atTop id (fun _ ↦ P) ((gaussianReal 0 1).prod (gaussianReal 0 2)) := by
  intro _
  let ν : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let γ : ProbabilityMeasure ℝ := (gaussianReal 0 2).toProbabilityMeasure
  let μ (n : ℕ) : ProbabilityMeasure ℝ := (P.map (center B n)).toProbabilityMeasure
  let Y (n : ℕ) (ω : Ω) := (B 1 ω, center B n ω)
  have hm : Tendsto μ atTop (𝓝 γ) := by
    simpa only [Measure.map_id] using (center_clt hB.toIsPreBrownianReal).tendsto
  have hy (n) : AEMeasurable (Y n) P :=
    (hB.aemeasurable 1).prodMk (center_am hB.toIsPreBrownianReal n)
  have hc : TendstoInDistribution Y atTop id (fun _ ↦ P)
      ((gaussianReal 0 1).prod (gaussianReal 0 2)) := by
    refine ⟨hy, measurable_id.aemeasurable, ?_⟩
    have hprod : Tendsto (fun n ↦ ν.prod (μ n)) atTop (𝓝 (ν.prod γ)) :=
      ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hm)
    simp only [Measure.map_id]; apply hprod.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn; apply Subtype.ext
    obtain ⟨_, hi⟩ := hB.realizedVariance_endpoint hn
    have hi' : IndepFun (B 1) (center B n) P := hi.comp measurable_id
      (φ := id) (ψ := fun x : ℝ ↦ (x - n) / √(n : ℝ)) (by fun_prop)
    exact (hi'.map_prod_eq_prod_map_map (hB.aemeasurable 1) (center_am hB.toIsPreBrownianReal n) ▸
      congrArg (fun a : Measure ℝ ↦ a.prod (P.map (center B n))) (hB.hasLaw_eval 1).map_eq).symm
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ id hc _
    (fun n ↦ (hB.aemeasurable 1).prodMk (err_am hB.toIsPreBrownianReal n))
  apply tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (((hB.aemeasurable 1).prodMk
      (err_am hB.toIsPreBrownianReal n)).sub (hy n)).aestronglyMeasurable)
  refine ae_of_all _ fun ω ↦ ?_
  change Tendsto (fun n ↦ (B 1 ω - B 1 ω, err B n ω - center B n ω)) atTop (𝓝 (0, 0))
  simp only [sub_self]; exact tendsto_const_nhds.prodMk_nhds (correction B ω)

/-- **Central limit law for Brownian realized variance after endpoint selection.** For any
Borel set $S$ with $P(B_1\in S)>0$, under the conditional probability given $B_1\in S$ the
fluctuations $\sqrt n(Q_n-1)$ converge in law to a centered Gaussian of variance two.

Source: O. E. Barndorff-Nielsen, S. E. Graversen, J. Jacod, M. Podolskij and N. Shephard,
*A Central Limit Theorem for Realised Power and Bipower Variations of Continuous Semimartingales*,
[§2.3, Theorem 2.4 and (2.18), p. 9](https://www.nuff.ox.ac.uk/Economics/papers/2004/W29/BN-G-J-P-S_fest.pdf#page=9),
for stable convergence with an independent limiting noise. The conditional limit given an
endpoint event of positive probability, with variance two, is not stated in the source and is
derived here; the general stable process limit is not asserted. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.realizedVariance_conditional_clt
    (hB : IsBrownianReal B P) {S : Set ℝ} (hS : MeasurableSet S) (hp : P (B 1 ⁻¹' S) ≠ 0) :
    let Q := P[|B 1 ⁻¹' S]
    have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
    have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hp
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unitRealizedVariance B n ω - 1))
      atTop id (fun _ ↦ Q) (gaussianReal 0 2) := by
  intro Q _ _
  let C := center B
  have hmA := err_am hB.toIsPreBrownianReal
  have hmC := center_am hB.toIsPreBrownianReal
  have hcP := center_clt hB.toIsPreBrownianReal
  have hmap : ∀ᶠ n : ℕ in atTop, P.map (C n) = Q.map (C n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hl, hi⟩ := hB.realizedVariance_endpoint hn
    have hq := law_on_endpoint hB.toIsPreBrownianReal hl hi hS hp
    exact ((hl.identDistrib hq).comp (u := fun x : ℝ ↦ (x - n) / √(n : ℝ)) (by fun_prop)).map_eq
  have hac : Q ≪ P := cond_absolutelyContinuous
  have hcQ : TendstoInDistribution C atTop id (fun _ ↦ Q) (gaussianReal 0 2) := by
    refine ⟨fun n ↦ (hmC n).mono_ac hac, measurable_id.aemeasurable, hcP.tendsto.congr' ?_⟩
    exact hmap.mono fun n he ↦ Subtype.ext he
  apply tendstoInDistribution_of_tendstoInMeasure_sub (err B) id hcQ _ (fun n ↦ (hmA n).mono_ac hac)
  apply tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (((hmA n).sub (hmC n)).mono_ac hac).aestronglyMeasurable)
  exact ae_of_all _ (correction B)

end
end RealizedVariance
end ProbabilityTheory
