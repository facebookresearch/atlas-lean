/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FiniteStateGraphonGame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Interval.Set.ProjIcc
import MathlibExt.Analysis.ODE.PicardIteration

/-!
# Existence of a finite-state graphon game equilibrium

`WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted.exists_isForwardBackwardSolution`
establishes the existence of bounded measurable solutions of the forward–backward equations,
with probability-vector state distributions and Nash equilibrium feedback. The proof solves the
backward and forward ODEs for a prescribed aggregate, then applies a compact convex fixed point
theorem to the resulting aggregate map.

A. Aurell, R. Carmona, G. Dayanıklı and M. Laurière, *Finite State Graphon Games with
Applications to Epidemics*, arXiv:2106.07859 (2021), §2.3 and Theorems 2.6 and 2.8.
-/

open MeasureTheory Set Matrix ProbabilityTheory
open Domains.Biology.Epidemiology.FiniteStateGraphonGame
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted

open Filter TopologicalSpace
open scoped Topology
open MathlibExt.Analysis.ODE.PicardIterationWanted

noncomputable section

private def picard {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → ℝ → V → V) (v : X → V) (a : ℝ) : ℕ → X → ℝ → V
  | 0 => fun x _ => v x
  | n + 1 => fun x t => v x + ∫ s in a..t, f x s (picard f v a n x s)

private def odeSolution {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → ℝ → V → V) (v : X → V) (a : ℝ) (x : X) (t : ℝ) : V :=
  limUnder atTop fun n => picard f v a n x t

private theorem odeSolution_swap {P X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : P → X → ℝ → V → V) (v : P → X → V) (a : ℝ) (c : P) (x : X) (t : ℝ) :
    odeSolution (f c) (v c) a x t =
      odeSolution (fun c' => f c' x) (fun c' => v c' x) a c t := by
  unfold odeSolution
  congr 1
  funext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [picard, ih]

private theorem odeSolution_spec {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : X → ℝ → V → V) (v : X → V) (a : ℝ) (L : NNReal)
    (hf : ∀ x, Continuous (Function.uncurry (f x)))
    (hL : ∀ x t, LipschitzWith L (f x t)) (x : X) :
    odeSolution f v a x a = v x ∧
      (∀ t, HasDerivAt (odeSolution f v a x) (f x t (odeSolution f v a x t)) t) ∧
      ∀ t, Tendsto (fun n => picard f v a n x t) atTop (𝓝 (odeSolution f v a x t)) := by
  obtain ⟨u, hu, hdu, hlim⟩ := picard_iterates_converge (f x) a (v x) L (hf x) (hL x)
    (fun n => picard f v a n x) rfl (fun _ _ => rfl)
  have heq : odeSolution f v a x = u := funext fun t => (hlim t).limUnder_eq
  rw [heq]
  exact ⟨hu, hdu, hlim⟩

private theorem measurable_paramIntervalIntegral {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {g : X × ℝ → V} (hg : Measurable g) (a : ℝ) :
    Measurable fun r : X × ℝ => ∫ s in a..r.2, g (r.1, s) := by
  have hG (f₁ f₂ : X × ℝ → ℝ) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
      Measurable fun r : X × ℝ => ∫ s in Ioc (f₁ r) (f₂ r), g (r.1, s) := by
    let S : Set ((X × ℝ) × ℝ) := {r | f₁ r.1 < r.2 ∧ r.2 ≤ f₂ r.1}
    have hS : MeasurableSet S := (measurableSet_lt (h₁.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (h₂.comp measurable_fst))
    have h := ((hg.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hS)
    convert (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable using 1
    ext r
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (hG _ _ measurable_const measurable_snd).sub (hG _ _ measurable_snd measurable_const)

private theorem odeSolution_measurable {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {f : X → ℝ → V → V} {v : X → V} {a : ℝ}
    (hv : Measurable v) (hfm : Measurable fun r : X × ℝ × V => f r.1 r.2.1 r.2.2)
    (L : NNReal) (hf : ∀ x, Continuous (Function.uncurry (f x)))
    (hL : ∀ x t, LipschitzWith L (f x t)) :
    Measurable fun r : X × ℝ => odeSolution f v a r.1 r.2 := by
  have hm (n : ℕ) : Measurable fun r : X × ℝ => picard f v a n r.1 r.2 := by
    induction n with
    | zero => exact hv.comp measurable_fst
    | succ n ih =>
      exact (hv.comp measurable_fst).add (measurable_paramIntervalIntegral
        (hfm.comp (measurable_fst.prodMk (measurable_snd.prodMk ih))) a)
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.mpr fun r => (odeSolution_spec f v a L hf hL r.1).2.2 r.2)

private theorem continuous_paramIntervalIntegral {X V : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopology V] {g : X × ℝ → V} (hg : Continuous g) (a : ℝ) :
    Continuous fun r : X × ℝ => ∫ s in a..r.2, g (r.1, s) := by
  have heq (r : X × ℝ) : (∫ s in a..r.2, g (r.1, s)) =
      (r.2 - a) • ∫ s in Icc (0 : ℝ) 1, g (r.1, (r.2 - a) * s + a) := by
    let G (t : ℝ) := ∫ s in a..t, g (r.1, s)
    have hc : Continuous (fun t => g (r.1, t)) :=
      hg.comp (continuous_const.prodMk continuous_id)
    have hd (t : ℝ) : HasDerivAt G (g (r.1, t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    let z (s : ℝ) := (r.2 - a) * s + a
    have hz (s : ℝ) : HasDerivAt z (r.2 - a) s := by
      simpa [z] using ((hasDerivAt_id s).const_mul (r.2 - a)).add_const a
    have hG (s : ℝ) : HasDerivAt (G ∘ z) ((r.2 - a) • g (r.1, z s)) s :=
      (hd (z s)).scomp s (hz s)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
      ((continuous_const.smul (hc.comp ((continuous_const.mul continuous_id).add
        continuous_const))).intervalIntegrable 0 1)]
    simp [G, z]
  simp only [heq]
  apply (continuous_snd.sub continuous_const).smul
  apply continuous_parametric_integral_of_continuous (μ := volume) _ isCompact_Icc
  exact hg.comp (continuous_fst.fst.prodMk
    (((continuous_fst.snd.sub continuous_const).mul continuous_snd).add continuous_const))

private theorem odeSolution_continuous {X V : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopology V] {f : X → ℝ → V → V} {v : X → V} {a : ℝ}
    (hv : Continuous v) (hfc : Continuous fun r : X × ℝ × V => f r.1 r.2.1 r.2.2)
    (L : NNReal) (hL : ∀ x t, LipschitzWith L (f x t)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x t, ‖f x t (v x)‖ ≤ B) :
    Continuous fun r : X × ℝ => odeSolution f v a r.1 r.2 := by
  have hf (x : X) : Continuous (Function.uncurry (f x)) :=
    hfc.comp (continuous_const.prodMk continuous_id)
  have hc (n : ℕ) : Continuous fun r : X × ℝ => picard f v a n r.1 r.2 := by
    induction n with
    | zero => exact hv.comp continuous_fst
    | succ n ih =>
      exact (hv.comp continuous_fst).add (continuous_paramIntervalIntegral
        (hfc.comp (continuous_fst.prodMk (continuous_snd.prodMk ih))) a)
  rw [continuous_iff_continuousAt]
  intro r
  let R := |r.2 - a| + 1
  let S : Set (X × ℝ) := Prod.snd ⁻¹' Metric.closedBall a R
  let d (n : ℕ) (y : X × ℝ) := picard f v a (n+1) y.1 y.2 - picard f v a n y.1 y.2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb : ∀ n y, y ∈ S → ‖d n y‖ ≤ B * R * ((L : ℝ) * R)^n / (n.factorial : ℝ) := by
    intro n y hy
    have hdist : |y.2 - a| ≤ R := Metric.mem_closedBall.mp hy
    exact (picard_iterates_step_estimate (f y.1) a (v y.1) L (hf y.1) (hL y.1)
      (fun n => picard f v a n y.1) rfl (fun _ _ => rfl) B (hB y.1) n y.2).trans
        (picard_estimate_le_majorant B L R (y.2-a) hB₀ L.coe_nonneg hR hdist n)
  have hunif := tendstoUniformlyOn_tsum_nat (f := d) (picard_majorant_summable B L R) hb
  have hsum := hunif.continuousOn (Filter.Frequently.of_forall fun n =>
    (continuous_finsetSum _ fun i _ => (hc (i+1)).sub (hc i)).continuousOn)
  have hs : S ∈ 𝓝 r :=
    continuous_snd.continuousAt (Metric.closedBall_mem_nhds_of_mem (by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [R]
      linarith))
  have hlim (y : X × ℝ) (hy : y ∈ S) :
      odeSolution f v a y.1 y.2 = v y.1 + ∑' n, d n y := by
    apply tendsto_nhds_unique ((odeSolution_spec f v a L hf hL y.1).2.2 y.2)
    refine (tendsto_const_nhds.add (hunif.tendsto_at hy)).congr fun n => ?_
    rw [show (∑ i ∈ Finset.range n, d i y) = picard f v a n y.1 y.2 - v y.1
      from Finset.sum_range_sub (fun n => picard f v a n y.1 y.2) n, add_sub_cancel]
  exact ((hv.comp continuous_fst).continuousAt.add (hsum.continuousAt hs)).congr
    (Filter.eventuallyEq_of_mem hs fun y hy => (hlim y hy).symm)

private theorem norm_sum_mul_le {E : Type*} [Fintype E] {a : E → ℝ} {v : E → ℝ} {C : ℝ}
    (ha : ∀ e, |a e| ≤ C) : |∑ e, a e * v e| ≤ Fintype.card E * C * ‖v‖ := by
  calc
    |∑ e, a e * v e| ≤ ∑ e, |a e * v e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : E, C * ‖v‖ := Finset.sum_le_sum fun e _ => by
      rw [abs_mul]
      exact mul_le_mul (ha e) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v e)
        (abs_nonneg _) ((abs_nonneg _).trans (ha e))
    _ = _ := by simp [mul_assoc]

private theorem minHamiltonian_lipschitz {E : Type*} [Fintype E] (M : Model E)
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â)
    {qmax : ℝ} (hq : 0 ≤ qmax)
    (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax) (x t z : ℝ) :
    LipschitzWith ⟨Fintype.card E * qmax, by positivity⟩
      (fun h e => -M.minHamiltonian â x t e z h) := by
  refine LipschitzWith.of_dist_le_mul fun v v' => ?_
  change dist _ _ ≤ Fintype.card E * qmax * dist v v'
  rw [dist_pi_le_iff (by positivity)]
  intro e
  simp only [Real.dist_eq, neg_sub_neg, abs_sub_comm]
  have hb (h k : E → ℝ) (a : ℝ) (ha : a ∈ M.A) :
      M.hamiltonian x t e z h a - M.hamiltonian x t e z k a ≤
        Fintype.card E * qmax * dist h k := by
    simp only [Model.hamiltonian, Matrix.mulVec, dotProduct, Model.rateMatrix, of_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact (le_abs_self _).trans (by
      simpa only [dist_eq_norm, Pi.sub_apply] using norm_sum_mul_le
        (v := h-k) (fun e' => hbdd x e e' a z ha))
  have hc (h k : E → ℝ) :
      M.minHamiltonian â x t e z h - M.minHamiltonian â x t e z k ≤
        Fintype.card E * qmax * dist h k :=
    (sub_le_sub_right ((hâ x t e z h).2 _ (hâ x t e z k).1) _).trans
      (hb h k _ (hâ x t e z k).1)
  exact abs_sub_le_iff.2 ⟨hc v v', dist_comm v' v ▸ hc v' v⟩

private theorem stateFlow_probability {E : Type*} [Fintype E] {Q : ℝ → Matrix E E ℝ}
    {s T qmax : ℝ} {p : ℝ → E → ℝ} (hp : IsForwardFlow Q s T p)
    (hQ : ∀ t, IsRateMatrix (Q t)) (hbdd : ∀ t e e', |Q t e e'| ≤ qmax)
    (hinit : (∀ e, 0 ≤ p s e) ∧ ∑ e, p s e = 1) (t : ℝ) (ht : t ∈ Icc s T) :
    (∀ e, 0 ≤ p t e) ∧ ∑ e, p t e = 1 := by
  refine ⟨hp.nonneg (fun v _ _ _ h => (hQ v).nonneg_of_ne h)
    (fun v _ => hbdd v) hinit.1 t ht, ?_⟩
  exact (hp.sum_eq (fun v _ => (hQ v).sum_row) t ht).trans hinit.2

private theorem probability_norm {E : Type*} [Fintype E] {p : E → ℝ}
    (hp : (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun e => ?_
  rw [Real.norm_of_nonneg (hp.1 e), ← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ e)


private def playerMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance instPlayerMeasureFinite : IsFiniteMeasure playerMeasure := by
  unfold playerMeasure
  infer_instance

private theorem playerMeasure_real_univ : playerMeasure.real univ = 1 := by
  simp [playerMeasure, Measure.real, Real.volume_Icc]

private theorem integrableBounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (MemLp.of_bound hf.aestronglyMeasurable (p := 1) B
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)).integrable le_rfl

private theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {B C : ℝ} (hB : ∀ x, f x ≤ B) (hC : ∀ x, g x ≤ C) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hf₂ : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (hf₀ x)] using hB x)
  have hg₂ : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (hg₀ x)] using hC x)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall hf₀) (Eventually.of_forall hg₀) hf₂ hg₂

private theorem graphon_weight {w : ℝ → ℝ → ℝ} (hw : IsGraphon w) {k : ℝ} (hk : 0 ≤ k)
    (hsmall : k * √(∫ r in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, w r.1 r.2 ^ 2) < 1) :
    ∃ (ρ : ℝ → ℝ) (B κ : ℝ), Measurable ρ ∧ (∀ x, 1 ≤ ρ x ∧ ρ x ≤ B) ∧
      0 ≤ κ ∧ κ < 1 ∧ ∀ x, k * (∫ y, w x y * ρ y ∂playerMeasure) ≤ κ * ρ x := by
  let d (x : ℝ) := √(∫ y, w x y ^ 2 ∂playerMeasure)
  let r := √(∫ z, w z.1 z.2 ^ 2 ∂(playerMeasure.prod playerMeasure))
  have hsmall' : k * r < 1 := by
    simpa only [r, playerMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hsmall
  have hxm (x : ℝ) : Measurable (w x) := hw.1.comp (measurable_const.prodMk measurable_id)
  have hdm : Measurable d :=
    ((hw.1.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := playerMeasure)).measurable.sqrt
  have hd₀ (x : ℝ) : 0 ≤ d x := Real.sqrt_nonneg _
  have hd₁ (x : ℝ) : d x ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨zero_le_one, ?_⟩
    have hI : Integrable (fun y => w x y ^ 2) playerMeasure :=
      integrableBounded (B := 1) ((hxm x).pow_const 2) fun y => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hw.2.2 x y).1, (hw.2.2 x y).2,
          mul_nonneg (hw.2.2 x y).1 (sub_nonneg.mpr (hw.2.2 x y).2)]
    simpa [integral_const, playerMeasure_real_univ] using
      integral_mono hI (integrable_const (1 : ℝ)) (fun y => by
        nlinarith [(hw.2.2 x y).1, (hw.2.2 x y).2,
          mul_nonneg (hw.2.2 x y).1 (sub_nonneg.mpr (hw.2.2 x y).2)])
  have hins : Integrable (fun z : ℝ × ℝ => w z.1 z.2 ^ 2)
      (playerMeasure.prod playerMeasure) :=
    integrableBounded (B := 1) (hw.1.pow_const 2) fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hw.2.2 z.1 z.2).1, (hw.2.2 z.1 z.2).2,
        mul_nonneg (hw.2.2 z.1 z.2).1 (sub_nonneg.mpr (hw.2.2 z.1 z.2).2)]
  have hd₂ : √(∫ x, d x ^ 2 ∂playerMeasure) = r := by
    congr 1
    rw [integral_prod _ hins]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _))
  have hW1 (x : ℝ) : (∫ y, w x y ∂playerMeasure) ≤ d x := by
    simpa [d, integral_const, playerMeasure_real_univ] using
      integral_mul_le_sqrt_mul_sqrt (μ := playerMeasure) (hxm x) measurable_const
        (fun y => (hw.2.2 x y).1) (fun _ => zero_le_one)
        (fun y => (hw.2.2 x y).2) (fun _ => le_rfl)
  have hWd (x : ℝ) : (∫ y, w x y * d y ∂playerMeasure) ≤ d x * r := by
    simpa only [hd₂] using integral_mul_le_sqrt_mul_sqrt (μ := playerMeasure)
      (hxm x) hdm (fun y => (hw.2.2 x y).1) hd₀ (fun y => (hw.2.2 x y).2) hd₁
  let c := k / (1 - k * r)
  have hc₀ : 0 ≤ c := div_nonneg hk (by linarith)
  have hc : c * (1 - k * r) = k := div_mul_cancel₀ _ (by linarith)
  let ρ (x : ℝ) := 1 + c * d x
  have hρ₀ (x : ℝ) : 1 ≤ ρ x := le_add_of_nonneg_right (mul_nonneg hc₀ (hd₀ x))
  have hρ₁ (x : ℝ) : ρ x ≤ 1 + c :=
    add_le_add_right (mul_le_of_le_one_right hc₀ (hd₁ x)) 1
  refine ⟨ρ, 1+c, c/(1+c), measurable_const.add (measurable_const.mul hdm),
    fun x => ⟨hρ₀ x, hρ₁ x⟩, by positivity, (div_lt_one (by positivity)).2 (by linarith),
    fun x => ?_⟩
  have hI := integrableBounded (μ := playerMeasure) (hxm x) fun y => by
    rw [abs_of_nonneg (hw.2.2 x y).1]
    exact (hw.2.2 x y).2
  have hJ : Integrable (fun y => w x y * d y) playerMeasure :=
    integrableBounded (B := 1) ((hxm x).mul hdm) fun y => by
      rw [abs_of_nonneg (mul_nonneg (hw.2.2 x y).1 (hd₀ y))]
      exact (mul_le_mul_of_nonneg_right (hw.2.2 x y).2 (hd₀ y)).trans
        (by simpa using hd₁ y)
  have heq : (∫ y, w x y * ρ y ∂playerMeasure) =
      (∫ y, w x y ∂playerMeasure) + c * ∫ y, w x y * d y ∂playerMeasure := by
    have hid (y : ℝ) : w x y * ρ y = w x y + c * (w x y * d y) := by
      dsimp [ρ]
      ring
    simp_rw [hid]
    rw [integral_add hI (hJ.const_mul c), integral_const_mul]
  calc
    k * (∫ y, w x y * ρ y ∂playerMeasure) ≤ k * (d x + c * (d x * r)) := by
      rw [heq]
      gcongr
      · exact hW1 x
      · exact hWd x
    _ = c * d x := by linear_combination -(d x) * hc
    _ ≤ c * ρ x / (1+c) := by
      apply (le_div_iff₀ (by positivity)).2
      have h : c * ρ x - c * d x * (1+c) = c * (1 - d x) := by
        dsimp only [ρ]
        ring
      linarith [mul_nonneg hc₀ (sub_nonneg.mpr (hd₁ x))]
    _ = _ := by ring

private abbrev Time (T : ℝ) := Icc (0 : ℝ) T

private def profileSet {T : ℝ} (d : ℝ → ℝ → ℝ) (C : ℝ) (ρ δ : ℝ → ℝ) :
    Set (ℝ → Time T → ℝ) :=
  {Z | (∀ x t, |Z x t| ≤ C) ∧ (∀ x y t, |Z x t - Z y t| ≤ C * d x y) ∧
    ∀ ε > 0, ∀ x t s, dist t s < δ ε → |Z x t - Z x s| ≤ ρ x * ε}

private theorem profileSet_isCompact {T : ℝ} (d : ℝ → ℝ → ℝ) (C : ℝ) (ρ δ : ℝ → ℝ) :
    IsCompact (profileSet (T := T) d C ρ δ) := by
  have he (x : ℝ) (t : Time T) : Continuous fun z : ℝ → Time T → ℝ => z x t :=
    (continuous_apply t).comp (continuous_apply x)
  have hclosed : IsClosed (profileSet (T := T) d C ρ δ) := by
    have heq : profileSet (T := T) d C ρ δ =
        (⋂ x, ⋂ t, {z | |z x t| ≤ C}) ∩
        (⋂ x, ⋂ y, ⋂ t, {z | |z x t - z y t| ≤ C * d x y}) ∩
        (⋂ (ε : ℝ), ⋂ (_ : 0 < ε), ⋂ x, ⋂ t, ⋂ s, ⋂ (_ : dist t s < δ ε),
          {z | |z x t - z x s| ≤ ρ x * ε}) := by
      ext z
      simp only [profileSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
    rw [heq]
    exact ((isClosed_iInter fun x => isClosed_iInter fun t => isClosed_le (he x t).abs
      continuous_const).inter (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_iInter fun t => isClosed_le ((he x t).sub (he y t)).abs continuous_const)).inter
      (isClosed_iInter fun ε => isClosed_iInter fun (_ : 0 < ε) => isClosed_iInter fun x =>
        isClosed_iInter fun t => isClosed_iInter fun s =>
        isClosed_iInter fun (_ : dist t s < δ ε) =>
          isClosed_le ((he x t).sub (he x s)).abs continuous_const)
  refine (isCompact_univ_pi fun (_ : ℝ) => isCompact_univ_pi
    fun (_ : Time T) => isCompact_Icc (a := -C) (b := C)).of_isClosed_subset hclosed ?_
  exact fun z hz x _ t _ => abs_le.mp (hz.1 x t)

private theorem profileSet_convex {T : ℝ} (d : ℝ → ℝ → ℝ) (C : ℝ) (ρ δ : ℝ → ℝ) :
    Convex ℝ (profileSet (T := T) d C ρ δ) := by
  intro z hz w hw a b ha hb hab
  have hcomb {p q R : ℝ} (hp : |p| ≤ R) (hq : |q| ≤ R) : |a*p + b*q| ≤ R := by
    calc
      |a*p + b*q| ≤ |a*p| + |b*q| := abs_add_le _ _
      _ ≤ a*R + b*R := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        gcongr
      _ = R := by rw [← add_mul, hab, one_mul]
  refine ⟨fun x t => hcomb (hz.1 x t) (hw.1 x t), fun x y t => ?_,
    fun ε hε x t s hts => ?_⟩
  · convert hcomb (hz.2.1 x y t) (hw.2.1 x y t) using 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  · convert hcomb (hz.2.2 ε hε x t s hts) (hw.2.2 ε hε x t s hts) using 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring

private theorem continuous_profile_eval {T : ℝ} {d : ℝ → ℝ → ℝ} {C : ℝ} {ρ δ : ℝ → ℝ}
    (hρ : ∀ x, 0 < ρ x) (hδ : ∀ ε > 0, 0 < δ ε) (x : ℝ) :
    Continuous fun r : profileSet (T := T) d C ρ δ × Time T => r.1.val x r.2 := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2 * ρ x)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) (hρ x))
  have hcont : Continuous (fun s : profileSet (T := T) d C ρ δ × Time T => s.1.val x r.2) :=
    (continuous_apply r.2).comp ((continuous_apply x).comp
      (continuous_subtype_val.comp continuous_fst))
  have h1 := Metric.tendsto_nhds.mp (hcont.continuousAt (x := r)) (ε/2) (by positivity)
  have h2 := Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := r)) (δ η) (hδ η hη)
  filter_upwards [h1, h2] with s hs ht
  rw [Real.dist_eq] at hs ⊢
  have htime := s.1.property.2.2 η hη x s.2 r.2 ht
  have heq : ρ x * η = ε / 2 := by
    dsimp [η]
    field_simp [ne_of_gt (hρ x)]
  calc
    |s.1.val x s.2 - r.1.val x r.2| ≤ |s.1.val x s.2 - s.1.val x r.2| +
        |s.1.val x r.2 - r.1.val x r.2| := abs_sub_le _ _ _
    _ < ε := by rw [heq] at htime; linarith

private theorem profileSet_firstCountable {T : ℝ} (hT : 0 ≤ T)
    {d : ℝ → ℝ → ℝ} {C : ℝ} {ρ δ : ℝ → ℝ} (hC : 0 ≤ C)
    (hρ : ∀ x, 0 < ρ x) (hδ : ∀ ε > 0, 0 < δ ε)
    (a : ℕ → ℝ) (ha : ∀ x ε, 0 < ε → ∃ n, d x (a n) < ε) :
    FirstCountableTopology (profileSet (T := T) d C ρ δ) := by
  have : CompactSpace (profileSet (T := T) d C ρ δ) :=
    isCompact_iff_compactSpace.mp (profileSet_isCompact d C ρ δ)
  have : Nonempty (Time T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let b : ℕ → Time T := denseSeq _
  let F (z : profileSet (T := T) d C ρ δ) (n : ℕ × ℕ) := z.val (a n.1) (b n.2)
  have hF : Continuous F := continuous_pi fun n =>
    (continuous_apply (b n.2)).comp ((continuous_apply (a n.1)).comp continuous_subtype_val)
  have hF' : Function.Injective F := by
    intro z w heq
    have hc (y : profileSet (T := T) d C ρ δ) (x : ℝ) : Continuous (y.val x) :=
      (continuous_profile_eval hρ hδ x).comp (continuous_const.prodMk continuous_id)
    have hin (n : ℕ) (t : Time T) : z.val (a n) t = w.val (a n) t := by
      have hd : DenseRange b := denseRange_denseSeq _
      exact hd.induction_on t (isClosed_eq (hc z _) (hc w _)) fun j => congrFun heq (n, j)
    apply Subtype.ext
    funext x t
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨n, hn⟩ := ha x (ε / (2 * (C + 1))) (by positivity)
    have hs : C * d x (a n) ≤ ε / 2 := by
      calc
        C * d x (a n) ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hn.le hC
        _ ≤ ε / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
    rw [Real.dist_eq]
    exact (abs_sub_le _ (z.val (a n) t) _).trans (by
      have h1 := (z.property.2.1 x (a n) t).trans hs
      have h2 := (w.property.2.1 x (a n) t).trans hs
      rw [← hin n t, abs_sub_comm] at h2
      linarith)
  exact ((hF.isClosedEmbedding hF').isEmbedding).firstCountableTopology

private theorem measurable_profile {T : ℝ} {d : ℝ → ℝ → ℝ} {C : ℝ} {ρ δ : ℝ → ℝ}
    (hC : 0 ≤ C) (hρ : ∀ x, 0 < ρ x) (hδ : ∀ ε > 0, 0 < δ ε)
    (a : ℕ → ℝ) (ha : ∀ x ε, 0 < ε → ∃ n, d x (a n) < ε)
    (hm : ∀ n, Measurable fun x => d x (a n))
    (z : profileSet (T := T) d C ρ δ) :
    Measurable fun r : ℝ × Time T => z.val r.1 r.2 := by
  let R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hR₀ (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hex (n : ℕ) (x : ℝ) : ∃ i, d x (a i) < R n := ha x _ (hR₀ n)
  let idx (n : ℕ) (x : ℝ) := Nat.find (hex n x)
  have hi (n : ℕ) : Measurable (idx n) :=
    measurable_find (hex n) fun i => measurableSet_lt (hm i) measurable_const
  have hc (i : ℕ) : Continuous (z.val (a i)) :=
    (continuous_profile_eval hρ hδ _).comp (continuous_const.prodMk continuous_id)
  apply measurable_of_tendsto_metrizable (f := fun n r => z.val (a (idx n r.1)) r.2)
  · intro n
    have hf : Measurable (fun r : ℕ × Time T => z.val (a r.1) r.2) :=
      measurable_from_prod_countable_right fun i => (hc i).measurable
    exact hf.comp (((hi n).comp measurable_fst).prodMk measurable_snd)
  · apply tendsto_pi_nhds.mpr
    intro r
    apply (tendsto_iff_dist_tendsto_zero).2
    apply squeeze_zero' (g := fun n => C * R n) (Eventually.of_forall fun _ => dist_nonneg)
    · exact Eventually.of_forall fun n => by
        rw [Real.dist_eq, abs_sub_comm]
        exact (z.property.2.1 r.1 (a (idx n r.1)) r.2).trans
          (mul_le_mul_of_nonneg_left (Nat.find_spec (hex n r.1)).le hC)
    · simpa only [mul_zero] using tendsto_const_nhds.mul hR

section Responses

variable {E : Type*} [Fintype E]

private abbrev FeedbackSelector (E : Type*) := ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ

private structure GameRegularity (M : Model E) (a : FeedbackSelector E) (qmax F G : ℝ) : Prop where
  rate : ∀ x b z, b ∈ M.A → IsRateMatrix (M.rateMatrix x b z)
  rateBound : ∀ x e i b z, b ∈ M.A → |M.q x e i b z| ≤ qmax
  rateContinuous : ∀ x e i, Continuous fun r : ℝ × ℝ => M.q x e i r.1 r.2
  rateMeasurable : ∀ e i, Measurable fun r : ℝ × ℝ × ℝ => M.q r.1 e i r.2.1 r.2.2
  runningBound : ∀ x t e z b, |M.f x t e z b| ≤ F
  terminalBound : ∀ x e z, |M.g x e z| ≤ G
  runningContinuous : ∀ x e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2
  terminalContinuous : ∀ x e, Continuous (M.g x e)
  runningMeasurable : ∀ e,
    Measurable fun r : ℝ × ℝ × ℝ × ℝ => M.f r.1 r.2.1 e r.2.2.1 r.2.2.2
  terminalMeasurable : ∀ e, Measurable fun r : ℝ × ℝ => M.g r.1 e r.2
  minimizes : M.IsHamiltonianMinimizer a
  controlContinuous : ∀ x e, Continuous fun r : ℝ × ℝ × (E → ℝ) => a x r.1 e r.2.1 r.2.2
  controlMeasurable : ∀ e,
    Measurable fun r : ℝ × ℝ × ℝ × (E → ℝ) => a r.1 r.2.1 e r.2.2.1 r.2.2.2

variable {M : Model E} {qmax F G : ℝ}

private theorem feedback_admissible {a : FeedbackSelector E} (h : GameRegularity M a qmax F G)
    {x s : ℝ} (hs : 0 ≤ s) {Z : ℝ → ℝ} {u : ℝ → E → ℝ}
    (hZ : ContinuousOn Z (Icc 0 M.T)) (hu : ContinuousOn u (Icc 0 M.T)) :
    M.IsAdmissible s (feedback a x Z u) :=
  ⟨fun t _ e => (h.minimizes x t e (Z t) (u t)).1, fun e =>
    ((h.controlContinuous x e).comp_continuousOn
      (continuousOn_id.prodMk (hZ.prodMk hu))).mono (Icc_subset_Icc hs le_rfl)⟩

private theorem sum_probability_abs_bound {v c : E → ℝ} {B : ℝ}
    (hv : (∀ e, 0 ≤ v e) ∧ ∑ e, v e = 1) (hc : ∀ e, |c e| ≤ B) :
    |∑ e, v e * c e| ≤ B := by
  calc
    |∑ e, v e * c e| ≤ ∑ e, |v e * c e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, v e * B := Finset.sum_le_sum fun e _ => by
      rw [abs_mul, abs_of_nonneg (hv.1 e)]
      exact mul_le_mul_of_nonneg_left (hc e) (hv.1 e)
    _ = B := by rw [← Finset.sum_mul, hv.2, one_mul]

private theorem value_bound {a : FeedbackSelector E} (h : GameRegularity M a qmax F G) (hF : 0 ≤ F)
    {x : ℝ} {Z : ℝ → ℝ} {u : ℝ → E → ℝ} (hZ : ContinuousOn Z (Icc 0 M.T))
    (hu : M.IsHJBSolution a x Z u) {t : ℝ} (ht : t ∈ Icc 0 M.T) (e : E) :
    |u t e| ≤ M.T * F + G := by
  classical
  obtain ⟨σ, r, hσ, hr, hr₀, hcost⟩ :=
    (Model.isLeast_cost h.rate h.rateBound h.minimizes (h.rateContinuous x)
      (h.runningContinuous x) hZ hu ht (feedback_admissible h ht.1 hZ hu.1) e).1
  have hinit : (∀ i, 0 ≤ r t i) ∧ ∑ i, r t i = 1 := by
    rw [hr₀]
    refine ⟨fun i => ?_, by simp⟩
    by_cases hi : i = e <;> simp [hi]
  have hprob (s : ℝ) (hs : s ∈ Icc t M.T) :
      (∀ i, 0 ≤ r s i) ∧ ∑ i, r s i = 1 := by
    have hQ (v : ℝ) (hv : v ∈ Ioo t M.T) :
        IsRateMatrix (M.controlledRates x σ Z v) := by
      refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
      · exact (h.rate x (σ v i) (Z v) (hσ.1 v (Ioo_subset_Icc_self hv) i)).nonneg_of_ne hij
      · exact (h.rate x (σ v i) (Z v) (hσ.1 v (Ioo_subset_Icc_self hv) i)).sum_row i
    exact ⟨hr.nonneg (fun v hv _ _ hij => (hQ v hv).nonneg_of_ne hij)
      (fun v hv i j => h.rateBound x i j _ _ (hσ.1 v (Ioo_subset_Icc_self hv) i))
      hinit.1 s hs, (hr.sum_eq (fun v hv => (hQ v hv).sum_row) s hs).trans hinit.2⟩
  rw [hcost, Model.cost]
  refine (abs_add_le _ _).trans (add_le_add ?_ (sum_probability_abs_bound
    (hprob M.T (right_mem_Icc.2 ht.2)) (fun i => h.terminalBound x i _)))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => ∑ i, r s i * M.f x s i (Z s) (σ s i)) (C := F) (a := t) (b := M.T)
    (fun s hs => by
      rw [uIoc_of_le ht.2] at hs
      rw [Real.norm_eq_abs]
      exact sum_probability_abs_bound (hprob s (Ioc_subset_Icc_self hs))
        (fun i => h.runningBound x s i _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hint
  exact hint.trans (by nlinarith [mul_nonneg ht.1 hF])

private theorem norm_minHamiltonian_le {a : FeedbackSelector E} (h : GameRegularity M a qmax F G)
    (hq : 0 ≤ qmax) (hF : 0 ≤ F) (x t z : ℝ) (v : E → ℝ) :
    ‖fun e => -M.minHamiltonian a x t e z v‖ ≤ Fintype.card E * qmax * ‖v‖ + F := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro e
  rw [Real.norm_eq_abs, abs_neg]
  simp only [Model.minHamiltonian, Model.hamiltonian, Model.rateMatrix, mulVec, dotProduct,
    Matrix.of_apply]
  exact (abs_add_le _ _).trans (add_le_add
    (norm_sum_mul_le (fun j => h.rateBound x e j _ _ (h.minimizes x t e z v).1))
    (h.runningBound x t e z _))

private theorem norm_vecMul_le {Q : Matrix E E ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hQ : ∀ i j, |Q i j| ≤ B) (v : E → ℝ) :
    ‖v ᵥ* Q‖ ≤ Fintype.card E * B * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro e
  simp only [Real.norm_eq_abs, vecMul, dotProduct, mul_comm (v _)]
  exact norm_sum_mul_le (fun i => hQ i e)

private structure GameResponses (P : Type*) [TopologicalSpace P] (M : Model E)
    (a : FeedbackSelector E) (Z : P → ℝ → ℝ → ℝ) (qmax F G : ℝ) where
  u : P → ℝ → ℝ → E → ℝ
  p : P → ℝ → ℝ → E → ℝ
  backward : ∀ c x, M.IsHJBSolution a x (Z c x) (u c x)
  forward : ∀ c x, M.IsStateFlow x (feedback a x (Z c x) (u c x)) (Z c x) 0 (p c x)
  initial : ∀ c x, x ∈ Icc (0 : ℝ) 1 → p c x 0 = M.p₀ x
  probability : ∀ c x t, t ∈ Icc 0 M.T →
    (∀ e, 0 ≤ p c x t e) ∧ ∑ e, p c x t e = 1
  bound : ∀ c x t, t ∈ Icc 0 M.T → ‖u c x t‖ ≤ M.T * F + G
  u_lip : ∀ c x t s, t ∈ Icc 0 M.T → s ∈ Icc 0 M.T →
    dist (u c x t) (u c x s) ≤ (Fintype.card E * qmax * (M.T * F + G) + F) * dist t s
  p_lip : ∀ c x t s, t ∈ Icc 0 M.T → s ∈ Icc 0 M.T →
    dist (p c x t) (p c x s) ≤ (Fintype.card E * qmax) * dist t s
  u_measurable : ∀ c, Measurable fun r : ℝ × ℝ => u c r.1 r.2
  p_measurable : ∀ c, Measurable fun r : ℝ × ℝ => p c r.1 r.2
  u_continuous : ∀ x, Continuous fun r : P × ℝ => u r.1 x r.2
  p_continuous : ∀ x, Continuous fun r : P × ℝ => p r.1 x r.2

private theorem dist_le_of_deriv_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {T C : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (f s) (f t) ≤ C * dist s t := by
  wlog hst : t ≤ s generalizing s t
  · simpa only [dist_comm (f t) (f s), dist_comm t s] using this ht hs (le_of_not_ge hst)
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v _ => (hd v).hasDerivWithinAt)
    (fun v hv => hC v ⟨ht.1.trans hv.1, hv.2.le.trans hs.2⟩) s (right_mem_Icc.2 hst)

set_option maxHeartbeats 800000 in
-- The two parameterized ODE constructions share this elaboration budget.
private def gameResponses {a : FeedbackSelector E} {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P]
    (h : GameRegularity M a qmax F G) (hq : 0 ≤ qmax) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hT : 0 ≤ M.T) (Z : P → ℝ → ℝ → ℝ)
    (hZc : ∀ x, Continuous fun r : P × ℝ => Z r.1 x r.2)
    (hZm : ∀ c, Measurable fun r : ℝ × ℝ => Z c r.1 r.2)
    (hp₀ : ∀ x ∈ Icc (0 : ℝ) 1, (∀ e, 0 ≤ M.p₀ x e) ∧ ∑ e, M.p₀ x e = 1)
    (hp₀m : ∀ e, Measurable fun x => M.p₀ x e) : GameResponses P M a Z qmax F G := by
  let D : NNReal := ⟨Fintype.card E * qmax, by positivity⟩
  have hD : (D : ℝ) = Fintype.card E * qmax := rfl
  let back (c : P) (x t : ℝ) (v : E → ℝ) (e : E) :=
    -M.minHamiltonian a x t e (Z c x t) v
  let terminal (c : P) (x : ℝ) (e : E) := M.g x e (Z c x M.T)
  let u (c : P) (x : ℝ) := odeSolution (back c) (terminal c) M.T x
  have hbackC (x : ℝ) : Continuous fun r : P × ℝ × (E → ℝ) => back r.1 x r.2.1 r.2.2 := by
    apply continuous_pi
    intro e
    have ht : Continuous fun r : P × ℝ × (E → ℝ) => r.2.1 := continuous_snd.fst
    have hz : Continuous fun r : P × ℝ × (E → ℝ) => Z r.1 x r.2.1 :=
      (hZc x).comp (continuous_fst.prodMk ht)
    have ha := (h.controlContinuous x e).comp (ht.prodMk (hz.prodMk continuous_snd.snd))
    exact ((continuous_finsetSum _ fun j _ =>
      ((h.rateContinuous x e j).comp (ha.prodMk hz)).mul
        ((continuous_apply j).comp continuous_snd.snd)).add
      ((h.runningContinuous x e).comp (ht.prodMk (hz.prodMk ha)))).neg
  have hbackM (c : P) : Measurable fun r : ℝ × ℝ × (E → ℝ) => back c r.1 r.2.1 r.2.2 := by
    apply measurable_pi_iff.mpr
    intro e
    have ht : Measurable fun r : ℝ × ℝ × (E → ℝ) => r.2.1 := measurable_snd.fst
    have hz : Measurable fun r : ℝ × ℝ × (E → ℝ) => Z c r.1 r.2.1 :=
      (hZm c).comp (measurable_fst.prodMk ht)
    have ha := (h.controlMeasurable e).comp
      (measurable_fst.prodMk (ht.prodMk (hz.prodMk measurable_snd.snd)))
    exact ((Finset.measurable_sum _ fun j _ =>
      ((h.rateMeasurable e j).comp (measurable_fst.prodMk (ha.prodMk hz))).mul
        ((measurable_pi_apply j).comp measurable_snd.snd)).add
      ((h.runningMeasurable e).comp
        (measurable_fst.prodMk (ht.prodMk (hz.prodMk ha))))).neg
  have hbackL (c : P) (x t : ℝ) : LipschitzWith D (back c x t) :=
    minHamiltonian_lipschitz M h.minimizes hq h.rateBound x t (Z c x t)
  have hbackTime (c : P) (x : ℝ) : Continuous (Function.uncurry (back c x)) :=
    (hbackC x).comp (continuous_const.prodMk continuous_id)
  have hu (c : P) (x : ℝ) :=
    odeSolution_spec (back c) (terminal c) M.T D (hbackTime c) (hbackL c) x
  have huM (c : P) : Measurable fun r : ℝ × ℝ => u c r.1 r.2 :=
    odeSolution_measurable (measurable_pi_iff.mpr fun e => (h.terminalMeasurable e).comp
      (measurable_id.prodMk ((hZm c).comp (measurable_id.prodMk measurable_const))))
      (hbackM c) D (hbackTime c) (hbackL c)
  have huC (x : ℝ) : Continuous fun r : P × ℝ => u r.1 x r.2 := by
    simp only [u, odeSolution_swap back terminal]
    have hv : Continuous fun c : P => terminal c x := continuous_pi fun e =>
      (h.terminalContinuous x e).comp ((hZc x).comp (continuous_id.prodMk continuous_const))
    have hm (c : P) : ‖terminal c x‖ ≤ G := (pi_norm_le_iff_of_nonneg hG).mpr
      fun e => by simpa only [terminal, Real.norm_eq_abs] using h.terminalBound x e (Z c x M.T)
    exact odeSolution_continuous (f := fun c => back c x) (a := M.T)
      hv (hbackC x) D (fun c t => hbackL c x t)
      (B := (D : ℝ) * G + F) (by positivity) fun c t =>
        (norm_minHamiltonian_le h hq hF x t (Z c x t) _).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hm c) D.coe_nonneg) le_rfl)
  have hZx (c : P) (x : ℝ) : Continuous (Z c x) :=
    (hZc x).comp (continuous_const.prodMk continuous_id)
  have hbackward (c : P) (x : ℝ) : M.IsHJBSolution a x (Z c x) (u c x) := by
    refine ⟨(Continuous.comp (huC x) (continuous_const.prodMk continuous_id)).continuousOn,
      fun t _ => ?_, fun e => congrFun (hu c x).1 e⟩
    have heq : (fun e => -M.minHamiltonian a x t e (Z c x t) (diffOp e (u c x t))) =
        back c x t (u c x t) := by
      funext e
      rw [Model.minHamiltonian_diffOp_eq h.minimizes (fun b hb => h.rate x b (Z c x t) hb)]
      rfl
    rw [heq]
    exact (hu c x).2.1 t
  have huB (c : P) (x t : ℝ) (ht : t ∈ Icc 0 M.T) : ‖u c x t‖ ≤ M.T * F + G :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => by
      rw [Real.norm_eq_abs]
      exact value_bound h hF (hZx c x).continuousOn (hbackward c x) ht e
  let A (c : P) (x t : ℝ) (e : E) := feedback a x (Z c x) (u c x) t e
  let Q (c : P) (x t : ℝ) := M.controlledRates x (A c x) (Z c x) t
  let front (c : P) (x t : ℝ) (v : E → ℝ) := v ᵥ* Q c x t
  let initial (x : ℝ) := M.p₀ (projIcc 0 1 zero_le_one x)
  let p (c : P) (x : ℝ) := odeSolution (front c) initial 0 x
  have hAc (x : ℝ) (e : E) : Continuous fun r : P × ℝ => A r.1 x r.2 e :=
    (h.controlContinuous x e).comp
      (continuous_snd.prodMk ((hZc x).prodMk (huC x)))
  have hAm (c : P) (e : E) : Measurable fun r : ℝ × ℝ => A c r.1 r.2 e :=
    (h.controlMeasurable e).comp (measurable_fst.prodMk
      (measurable_snd.prodMk ((hZm c).prodMk (huM c))))
  have hQM (c : P) (e i : E) : Measurable fun r : ℝ × ℝ => Q c r.1 r.2 e i :=
    (h.rateMeasurable e i).comp (measurable_fst.prodMk ((hAm c e).prodMk (hZm c)))
  have hQC (x : ℝ) (e i : E) : Continuous fun r : P × ℝ => Q r.1 x r.2 e i :=
    (h.rateContinuous x e i).comp ((hAc x e).prodMk (hZc x))
  have hQ (c : P) (x t : ℝ) : IsRateMatrix (Q c x t) :=
    ⟨fun {i j} hij => (h.rate x _ _ (h.minimizes x t i _ _).1).nonneg_of_ne hij,
      fun i => (h.rate x _ _ (h.minimizes x t i _ _).1).sum_row i⟩
  have hQB (c : P) (x t : ℝ) (i j : E) : |Q c x t i j| ≤ qmax :=
    h.rateBound x i j _ _ (h.minimizes x t i _ _).1
  have hfrontL (c : P) (x t : ℝ) : LipschitzWith D (front c x t) :=
    LipschitzWith.of_dist_le_mul fun v w => by
      simp only [dist_eq_norm, front, ← Matrix.sub_vecMul]
      exact norm_vecMul_le hq (hQB c x t) (v - w)
  have hfrontC (x : ℝ) : Continuous fun r : P × ℝ × (E → ℝ) => front r.1 x r.2.1 r.2.2 := by
    apply continuous_pi
    intro e
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd.snd).mul
        ((hQC x j e).comp (continuous_fst.prodMk continuous_snd.fst))
  have hfrontM (c : P) : Measurable fun r : ℝ × ℝ × (E → ℝ) => front c r.1 r.2.1 r.2.2 := by
    apply measurable_pi_iff.mpr
    intro e
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd.snd).mul
        ((hQM c j e).comp (measurable_fst.prodMk measurable_snd.fst))
  have hfrontTime (c : P) (x : ℝ) : Continuous (Function.uncurry (front c x)) :=
    (hfrontC x).comp (continuous_const.prodMk continuous_id)
  have hp (c : P) (x : ℝ) :=
    odeSolution_spec (front c) initial 0 D (hfrontTime c) (hfrontL c) x
  have hpI (x : ℝ) : (∀ e, 0 ≤ initial x e) ∧ ∑ e, initial x e = 1 :=
    hp₀ _ (projIcc 0 1 zero_le_one x).property
  have hpM (c : P) : Measurable fun r : ℝ × ℝ => p c r.1 r.2 :=
    odeSolution_measurable (measurable_pi_iff.mpr fun e => (hp₀m e).comp
      (continuous_subtype_val.comp continuous_projIcc).measurable)
      (hfrontM c) D (hfrontTime c) (hfrontL c)
  have hpC (x : ℝ) : Continuous fun r : P × ℝ => p r.1 x r.2 := by
    simp only [p, odeSolution_swap front (fun _ => initial)]
    exact odeSolution_continuous (f := fun c => front c x) (a := 0) (v := fun _ : P => initial x)
      continuous_const (hfrontC x) D (fun c t => hfrontL c x t)
      (B := D) D.coe_nonneg fun c t =>
        (norm_vecMul_le hq (hQB c x t) _).trans (by
          simpa only [hD, mul_one] using
            mul_le_mul_of_nonneg_left (probability_norm (hpI x)) D.coe_nonneg)
  have hforward (c : P) (x : ℝ) : M.IsStateFlow x (A c x) (Z c x) 0 (p c x) :=
    ⟨(Continuous.comp (hpC x) (continuous_const.prodMk continuous_id)).continuousOn,
      fun t _ => (hp c x).2.1 t⟩
  have hpProb (c : P) (x t : ℝ) (ht : t ∈ Icc 0 M.T) :
      (∀ e, 0 ≤ p c x t e) ∧ ∑ e, p c x t e = 1 :=
    stateFlow_probability (hforward c x) (hQ c x) (hQB c x)
      (by
        have hinit : p c x 0 = initial x := (hp c x).1
        rw [hinit]
        exact hpI x) t ht
  exact {
    u := u
    p := p
    backward := hbackward
    forward := hforward
    initial := fun c x hx => by
      simpa only [initial, projIcc_of_mem _ hx] using (hp c x).1
    probability := hpProb
    bound := huB
    u_lip := fun c x t s ht hs => dist_le_of_deriv_bound (hu c x).2.1
      (fun v hv => (norm_minHamiltonian_le h hq hF x v (Z c x v) _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (huB c x v hv) D.coe_nonneg) le_rfl)) ht hs
    p_lip := fun c x t s ht hs => dist_le_of_deriv_bound (hp c x).2.1
      (fun v hv => (norm_vecMul_le hq (hQB c x v) _).trans (by
        simpa only [hD, mul_one, p] using
          mul_le_mul_of_nonneg_left (probability_norm (hpProb c x v hv)) D.coe_nonneg)) ht hs
    u_measurable := huM
    p_measurable := hpM
    u_continuous := huC
    p_continuous := hpC }

attribute [irreducible] gameResponses

end Responses

set_option maxHeartbeats 800000 in
-- Constructing the dense samples elaborates the separable-measure and L¹ instances.
private theorem graphon_row_samples {w : ℝ → ℝ → ℝ} (hw : IsGraphon w) :
    ∃ (a : ℕ → ℝ),
      (∀ x ε, 0 < ε → ∃ n, (∫ y, |w x y - w (a n) y| ∂playerMeasure) < ε) ∧
      ∀ n, Measurable fun x => ∫ y, |w x y - w (a n) y| ∂playerMeasure := by
  have hm (x : ℝ) : Measurable (w x) := hw.1.comp (measurable_const.prodMk measurable_id)
  have hi (x : ℝ) : Integrable (w x) playerMeasure := integrableBounded (hm x) fun y => by
    rw [abs_of_nonneg (hw.2.2 x y).1]
    exact (hw.2.2 x y).2
  let row (x : ℝ) : Lp ℝ 1 playerMeasure := (hi x).toL1 (w x)
  have hdist (x y : ℝ) : dist (row x) (row y) = ∫ v, |w x v - w y v| ∂playerMeasure := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hi x).coeFn_toL1, (hi y).coeFn_toL1] with v ha hb
    rw [show row x v = w x v from ha, show row y v = w y v from hb, Real.dist_eq]
  have : MeasureTheory.IsSeparable playerMeasure := by
    unfold playerMeasure
    infer_instance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 1 playerMeasure) :=
    MeasureTheory.Lp.SecondCountableTopology
  have : Nonempty (range row) := ⟨⟨row 0, mem_range_self 0⟩⟩
  let seq := denseSeq (range row)
  choose a ha using fun n => (seq n).property
  refine ⟨a, fun x ε hε => ?_, fun n => ?_⟩
  · obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (range row))
      (⟨row x, mem_range_self x⟩ : range row) ε hε
    refine ⟨n, ?_⟩
    rw [← hdist, ha n]
    exact hn
  · have hd : Measurable fun r : ℝ × ℝ => |w r.1 r.2 - w (a n) r.2| :=
      continuous_abs.measurable.comp (hw.1.sub ((hm (a n)).comp measurable_snd))
    exact (hd.stronglyMeasurable.integral_prod_right' (ν := playerMeasure)).measurable

private theorem integrated_time_modulus {J V : Type*}
    [MetricSpace J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {S : Set V} (hS : IsCompact S) (g : ℝ → J × V → ℝ)
    (hgc : ∀ x, Continuous (g x)) (hgm : Measurable fun r : ℝ × (J × V) => g r.1 r.2)
    {B D : ℝ} (hD : 0 ≤ D) (hB : ∀ x t v, v ∈ S → |g x (t,v)| ≤ B) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t s : J), dist t s < δ →
      ∀ (v w : ℝ → V), Measurable v → Measurable w →
      (∀ x, v x ∈ S) → (∀ x, w x ∈ S) → (∀ x, dist (v x) (w x) ≤ D * dist t s) →
      (∫ x, |g x (t, v x) - g x (s, w x)| ∂playerMeasure) ≤ ε := by
  intro ε hε
  by_contra hn
  push Not at hn
  let R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hR₀ (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hR : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t s hts v w hvm hwm hv hw hdist hbad using fun n => hn (R n) (hR₀ n)
  let f (n : ℕ) (x : ℝ) := |g x (t n, v n x) - g x (s n, w n x)|
  have hfm (n : ℕ) : Measurable (f n) := by
    have hv' : Measurable (fun x => g x (t n, v n x)) :=
      hgm.comp (measurable_id.prodMk (measurable_const.prodMk (hvm n)))
    have hw' : Measurable (fun x => g x (s n, w n x)) :=
      hgm.comp (measurable_id.prodMk (measurable_const.prodMk (hwm n)))
    exact continuous_abs.measurable.comp (hv'.sub hw')
  have hb (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ B + B := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub_le _ 0 _).trans (by
      simpa only [sub_zero, zero_sub, abs_neg] using
        add_le_add (hB x (t n) (v n x) (hv n x)) (hB x (s n) (w n x) (hw n x)))
  have hlim (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 0) := by
    have hu := (isCompact_univ.prod hS).uniformContinuousOn_of_continuous
      (hgc x).continuousOn
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
    have hR' : Tendsto (fun n => D * R n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hR
    filter_upwards [hR.eventually (gt_mem_nhds hd), hR'.eventually (gt_mem_nhds hd)] with n hn hn'
    have hc : dist (t n, v n x) (s n, w n x) < d := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(hts n).trans hn, (hdist n x).trans_lt
        ((mul_le_mul_of_nonneg_left (hts n).le hD).trans_lt hn')⟩
    have hh := hdu (x := (t n, v n x)) ⟨mem_univ _, hv n x⟩
      (y := (s n, w n x)) ⟨mem_univ _, hw n x⟩ hc
    simpa only [f, Real.dist_eq, sub_zero, abs_abs] using hh
  have hinter := tendsto_integral_of_dominated_convergence (μ := playerMeasure)
    (fun _ => B + B) (fun n => (hfm n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  rw [integral_zero] at hinter
  exact (not_le_of_gt hε) (le_of_tendsto_of_tendsto tendsto_const_nhds hinter
    (Eventually.of_forall fun n => (hbad n).le))

section Impact

variable {E : Type*} [Fintype E]
variable {M : Model E} {qmax F G CK : ℝ}

private abbrev ImpactData (E : Type*) := ℝ × (E → ℝ) × (E → ℝ)

private def impact (M : Model E) (a : FeedbackSelector E) (x t : ℝ) (v : ImpactData E) : ℝ :=
  ∑ e, v.2.2 e * M.K (a x t e v.1 v.2.1) e

private theorem impact_bounded {a : FeedbackSelector E}
    (h : M.IsHamiltonianMinimizer a) (hK : ∀ b ∈ M.A, ∀ e, |M.K b e| ≤ CK)
    (x t : ℝ) (v : ImpactData E) (hp : (∀ e, 0 ≤ v.2.2 e) ∧ ∑ e, v.2.2 e = 1) :
    |impact M a x t v| ≤ CK :=
  sum_probability_abs_bound hp fun e => hK _ (h x t e v.1 v.2.1).1 e

private theorem impact_continuous {a : FeedbackSelector E} (h : GameRegularity M a qmax F G)
    (hK : ∀ e, ContinuousOn (fun b => M.K b e) M.A) (x : ℝ) :
    Continuous fun r : ℝ × ImpactData E => impact M a x r.1 r.2 := by
  refine continuous_finsetSum _ fun e _ => ((continuous_apply e).comp continuous_snd.snd.snd).mul ?_
  exact (hK e).comp_continuous
    ((h.controlContinuous x e).comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.fst)))
    (fun r => (h.minimizes x r.1 e r.2.1 r.2.2.1).1)

private theorem impact_measurable {a : FeedbackSelector E} (h : GameRegularity M a qmax F G)
    {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁) (hA : M.A = Icc a₀ a₁)
    (hK : ∀ e, ContinuousOn (fun b => M.K b e) M.A) :
    Measurable fun r : ℝ × ℝ × ImpactData E => impact M a r.1 r.2.1 r.2.2 := by
  refine Finset.measurable_sum _ fun e _ =>
    ((measurable_pi_apply e).comp measurable_snd.snd.snd.snd).mul ?_
  have hKc : Continuous fun b => M.K (projIcc a₀ a₁ ha b) e :=
    (hK e).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun b => by rw [hA]; exact (projIcc a₀ a₁ ha b).property)
  have hm : Measurable fun r : ℝ × ℝ × ImpactData E =>
      a r.1 r.2.1 e r.2.2.1 r.2.2.2.1 :=
    (h.controlMeasurable e).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)))
  have heq : (fun r : ℝ × ℝ × ImpactData E => M.K (a r.1 r.2.1 e r.2.2.1 r.2.2.2.1) e) =
      (fun b => M.K (projIcc a₀ a₁ ha b) e) ∘ (fun r => a r.1 r.2.1 e r.2.2.1 r.2.2.2.1) := by
    funext r
    have hb := (h.minimizes r.1 r.2.1 e r.2.2.1 r.2.2.2.1).1
    rw [hA] at hb
    exact (congrArg (fun b : Icc a₀ a₁ => M.K b e) (projIcc_of_mem ha hb)).symm
  rw [heq]
  exact hKc.measurable.comp hm

private theorem impact_aggregate_lip {a : FeedbackSelector E}
    (h : M.IsHamiltonianMinimizer a) {LK L U : ℝ} (hLK : 0 ≤ LK)
    (hK : ∀ b ∈ M.A, ∀ b' ∈ M.A, ∀ e, |M.K b e - M.K b' e| ≤ LK * |b - b'|)
    (hL : ∀ x t e z z' (v : E → ℝ), |z| ≤ CK → |z'| ≤ CK →
      (∀ e', |v e'| ≤ U) → |a x t e z v - a x t e z' v| ≤ L * |z - z'|)
    (x t z z' : ℝ) (v p : E → ℝ) (hz : |z| ≤ CK) (hz' : |z'| ≤ CK)
    (hv : ∀ e, |v e| ≤ U) (hp : (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1) :
    |impact M a x t (z,v,p) - impact M a x t (z',v,p)| ≤ LK * L * |z-z'| := by
  unfold impact
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact sum_probability_abs_bound hp fun e =>
    (hK _ (h x t e z v).1 _ (h x t e z' v).1 e).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL x t e z z' v hz hz' hv) hLK)

private def impactSet (E : Type*) [Fintype E] (CK U : ℝ) : Set (ImpactData E) :=
  Icc (-CK) CK ×ˢ Metric.closedBall 0 U ×ˢ
    (Metric.closedBall 0 1 ∩ {p | (∀ e : E, 0 ≤ p e) ∧ ∑ e : E, p e = 1})

private theorem impactSet_compact (CK U : ℝ) : IsCompact (impactSet E CK U) := by
  have hs : IsClosed {p : E → ℝ | (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1} := by
    have heq : {p : E → ℝ | (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1} =
        (⋂ e, {p | 0 ≤ p e}) ∩ {p | ∑ e, p e = 1} := by
      ext p
      simp
    rw [heq]
    exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const)
  exact isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right hs))

private theorem mem_impactSet {U : ℝ} {z : ℝ} {v p : E → ℝ} (hz : |z| ≤ CK) (hv : ‖v‖ ≤ U)
    (hp : (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1) :
    (z,v,p) ∈ impactSet E CK U :=
  ⟨abs_le.mp hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using probability_norm hp, hp⟩

end Impact

private theorem abs_integral_sub_le {f g h : ℝ → ℝ}
    (hf : Integrable f playerMeasure) (hg : Integrable g playerMeasure)
    (hh : Integrable h playerMeasure) (hd : ∀ x, |f x - g x| ≤ h x) :
    |(∫ x, f x ∂playerMeasure) - (∫ x, g x ∂playerMeasure)| ≤ ∫ x, h x ∂playerMeasure := by
  rw [← integral_sub hf hg]
  have hnorm : |∫ x, f x - g x ∂playerMeasure| ≤ ∫ x, |f x - g x| ∂playerMeasure := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := playerMeasure) (fun x => f x - g x)
  exact hnorm.trans (integral_mono (hf.sub hg).abs hh hd)

-- The frozen statement includes a rate Lipschitz bound; the fixed point uses rate continuity.
set_option linter.unusedVariables false in
set_option maxHeartbeats 1400000 in
-- The weighted aggregate estimate and fixed point use the full profile and ODE data.
/-- **Existence of a graphon-game equilibrium** (Aurell et al., Theorem 2.8 with §2.3 and
Theorem 2.6). Let `T > 0`, let `A = [a₀, a₁]`, let `w` be a graphon, and let every `Q^x(a, z)`,
`a ∈ A`, be a rate matrix with entries bounded by `q_max` (Condition 2.3 (i)), continuous in
`(a, z)` and `C_q`-Lipschitz in `z` (Condition 2.3 (ii) with `p = 1`). Let `K` be `L_K`-Lipschitz
in the control and bounded by `C_K` on `A` (Condition 2.4). Let `|f| ≤ F` and `|g| ≤ G`, with
`f^x` continuous in `(t, z, a)` and `g^x(e, ·)` continuous, and let the initial distributions be
probability vectors. Let `â` be a Hamiltonian minimizer that is continuous in `(t, z, h)` and
`L`-Lipschitz in `z` for `|z| ≤ C_K` and `|h| ≤ T F + G`, and let all data be measurable in the
player index. If `‖w‖_{L²([0,1]²)} L_K L < 1`, then the forward–backward system has a solution
`(u, p, Z)` with `u` and `p` bounded and measurable in `(x, t)`, every `p^x(t, ·)` a probability
vector, and the feedback `φ̂^x(t, e) = â^x_e(t, Z^x_t, u^x(t, ·))` a Nash equilibrium. Theorem 2.8
gives the bounded forward–backward solution `(u, p)`; the Nash conclusion is derived from it by
§2.3 with Theorem 2.6, as in `Model.isNashEquilibrium_of_isForwardBackwardSolution`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Conditions 2.3, 2.4, 2.7
and Theorem 2.8, with §2.3 and Theorem 2.6 for the Nash conclusion. -/
public theorem exists_isForwardBackwardSolution {E : Type*} [Fintype E] (M : Model E)
    (hT : 0 < M.T) {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁) (hA : M.A = Icc a₀ a₁) (hw : IsGraphon M.w)
    (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z)) {qmax Cq : ℝ}
    (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    (hqlip : ∀ x e e' a z z', a ∈ M.A → |M.q x e e' a z - M.q x e e' a z'| ≤ Cq * |z - z'|)
    (hqc : ∀ x e e', Continuous fun r : ℝ × ℝ => M.q x e e' r.1 r.2)
    (hqm : ∀ e e', Measurable fun r : ℝ × ℝ × ℝ => M.q r.1 e e' r.2.1 r.2.2) {LK CK : ℝ}
    (hKlip : ∀ a ∈ M.A, ∀ a' ∈ M.A, ∀ e, |M.K a e - M.K a' e| ≤ LK * |a - a'|)
    (hKb : ∀ a ∈ M.A, ∀ e, |M.K a e| ≤ CK) {F G : ℝ} (hfb : ∀ x t e z a, |M.f x t e z a| ≤ F)
    (hgb : ∀ x e z, |M.g x e z| ≤ G)
    (hfc : ∀ x e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2)
    (hgc : ∀ x e, Continuous (M.g x e))
    (hfm : ∀ e, Measurable fun r : ℝ × ℝ × ℝ × ℝ => M.f r.1 r.2.1 e r.2.2.1 r.2.2.2)
    (hgm : ∀ e, Measurable fun r : ℝ × ℝ => M.g r.1 e r.2)
    (hp₀ : ∀ x ∈ Icc (0 : ℝ) 1, (∀ e, 0 ≤ M.p₀ x e) ∧ ∑ e, M.p₀ x e = 1)
    (hp₀m : ∀ e, Measurable fun x => M.p₀ x e) {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ}
    (hâ : M.IsHamiltonianMinimizer â)
    (hâc : ∀ x e, Continuous fun r : ℝ × ℝ × (E → ℝ) => â x r.1 e r.2.1 r.2.2)
    (hâm : ∀ e, Measurable fun r : ℝ × ℝ × ℝ × (E → ℝ) => â r.1 r.2.1 e r.2.2.1 r.2.2.2)
    {L : ℝ} (hL : ∀ x t e z z' (h : E → ℝ), |z| ≤ CK → |z'| ≤ CK →
      (∀ e', |h e'| ≤ M.T * F + G) → |â x t e z h - â x t e z' h| ≤ L * |z - z'|)
    (hsmall : √(∫ r in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, M.w r.1 r.2 ^ 2) * LK * L < 1) :
    ∃ (u p : ℝ → ℝ → E → ℝ) (Z : ℝ → ℝ → ℝ), M.IsForwardBackwardSolution â u p Z ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 M.T, (∀ e, 0 ≤ p x t e) ∧ ∑ e, p x t e = 1) ∧
      (∃ C : ℝ, ∀ x t e, |u x t e| ≤ C ∧ |p x t e| ≤ C) ∧
      (∀ e, Measurable fun r : ℝ × ℝ => u r.1 r.2 e) ∧
      (∀ e, Measurable fun r : ℝ × ℝ => p r.1 r.2 e) ∧
      M.IsNashEquilibrium (fun y => feedback â y (Z y) (u y)) p
    := by
  classical
  have hT₀ := hT.le
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  have hE : Nonempty E := by
    by_contra hn
    have : IsEmpty E := not_nonempty_iff.mp hn
    simpa using (hp₀ 0 h0).2
  obtain ⟨e₀⟩ := hE
  have hmem := (hâ 0 0 e₀ 0 0).1
  have hq₀ : 0 ≤ qmax := (abs_nonneg _).trans (hbdd 0 e₀ e₀ _ 0 hmem)
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hfb 0 0 e₀ 0 0)
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans (hgb 0 e₀ 0)
  have hCK : 0 ≤ CK := (abs_nonneg _).trans (hKb _ hmem e₀)
  let U := M.T * F + G
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let D := Fintype.card E * qmax
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let R := max (D * U + F) D
  have hR : 0 ≤ R := hD.trans (le_max_right _ _)
  let k := max 0 LK * max 0 L
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsmall' :
      k * √(∫ r in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, M.w r.1 r.2 ^ 2) < 1 := by
    dsimp [k]
    by_cases hLK : 0 ≤ LK
    · by_cases hL₀ : 0 ≤ L
      · rw [max_eq_right hLK, max_eq_right hL₀]
        nlinarith only [hsmall]
      · simp [max_eq_left (le_of_not_ge hL₀)]
    · simp [max_eq_left (le_of_not_ge hLK)]
  have hK' (b : ℝ) (hb : b ∈ M.A) (b' : ℝ) (hb' : b' ∈ M.A) (e : E) :
      |M.K b e - M.K b' e| ≤ max 0 LK * |b - b'| :=
    (hKlip b hb b' hb' e).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hL' (x t : ℝ) (e : E) (z z' : ℝ) (v : E → ℝ) (hz : |z| ≤ CK) (hz' : |z'| ≤ CK)
      (hv : ∀ e', |v e'| ≤ U) :
      |â x t e z v - â x t e z' v| ≤ max 0 L * |z - z'| :=
    (hL x t e z z' v hz hz' hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hKc (e : E) : ContinuousOn (fun b => M.K b e) M.A := by
    let l : NNReal := ⟨max 0 LK, le_max_left _ _⟩
    apply (LipschitzOnWith.of_dist_le_mul (K := l) (f := fun b => M.K b e)
      (s := M.A) fun b hb b' hb' => ?_).continuousOn
    change dist (M.K b e) (M.K b' e) ≤ max 0 LK * dist b b'
    simpa only [Real.dist_eq] using hK' b hb b' hb' e
  let data : GameRegularity M â qmax F G :=
    ⟨hrate, hbdd, hqc, hqm, hfb, hgb, hfc, hgc, hfm, hgm, hâ, hâc, hâm⟩
  obtain ⟨ρ, B, κ, hρm, hρ, hκ₀, hκ₁, hweight⟩ := graphon_weight hw hk hsmall'
  have hρ₀ (x : ℝ) : 0 < ρ x := zero_lt_one.trans_le (hρ x).1
  let K := impactSet E CK U
  let J := Time M.T
  let b (x : ℝ) (r : J × ImpactData E) := impact M â x r.1 r.2
  have hbc (x : ℝ) : Continuous (b x) :=
    (impact_continuous data hKc x).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  have hbm : Measurable fun r : ℝ × (J × ImpactData E) => b r.1 r.2 :=
    (impact_measurable data ha hA hKc).comp (measurable_fst.prodMk
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk measurable_snd.snd))
  have hbound (x : ℝ) (t : J) (v : ImpactData E) (hv : v ∈ K) : |b x (t,v)| ≤ CK :=
    impact_bounded hâ hKb x t v hv.2.2.2
  have htemp := integrated_time_modulus (impactSet_compact (E := E) CK U) b hbc hbm hR hbound
  choose δ hδ₀ hδB using fun ε : {ε : ℝ // 0 < ε} =>
    htemp ((1-κ) * ε.val) (mul_pos (sub_pos.mpr hκ₁) ε.property)
  let ω (ε : ℝ) := if h : 0 < ε then δ ⟨ε,h⟩ else 1
  have hω₀ (ε : ℝ) (hε : 0 < ε) : 0 < ω ε := by
    simpa only [ω, dite_eq_left hε] using hδ₀ ⟨ε,hε⟩
  let d (x y : ℝ) := ∫ v, |M.w x v - M.w y v| ∂playerMeasure
  have hd₀ (x y : ℝ) : 0 ≤ d x y := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨xs, hxs, hdx⟩ := graphon_row_samples hw
  let C := profileSet (T := M.T) d CK ρ ω
  have hcpt : CompactSpace C :=
    isCompact_iff_compactSpace.mp (profileSet_isCompact d CK ρ ω)
  have hcount : FirstCountableTopology C :=
    profileSet_firstCountable hT₀ hCK hρ₀ hω₀ xs hxs
  have hnC : C.Nonempty := ⟨0, fun _ _ => by simpa using hCK,
    fun x y _ => by simpa using mul_nonneg hCK (hd₀ x y),
    fun ε hε x _ _ _ => by simpa using mul_nonneg (hρ₀ x).le hε.le⟩
  let clamp : ℝ → J := projIcc 0 M.T hT₀
  have hclamp : Continuous clamp := continuous_projIcc
  have hclamp_eq (t : ℝ) (ht : t ∈ Icc 0 M.T) : ((clamp t : J) : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem hT₀ ht)
  let Z (c : C) (x t : ℝ) := c.val x (clamp t)
  have hZc (x : ℝ) : Continuous fun r : C × ℝ => Z r.1 x r.2 :=
    (continuous_profile_eval hρ₀ hω₀ x).comp (continuous_fst.prodMk
      (hclamp.comp continuous_snd))
  have hZm (c : C) : Measurable fun r : ℝ × ℝ => Z c r.1 r.2 :=
    (measurable_profile hCK hρ₀ hω₀ xs hxs hdx c).comp
      (measurable_fst.prodMk (hclamp.measurable.comp measurable_snd))
  let sol := gameResponses data hq₀ hF₀ hG₀ hT₀ Z hZc hZm hp₀ hp₀m
  let V (c : C) (t s : J) (y : ℝ) : ImpactData E :=
    (c.val y t, sol.u c y s, sol.p c y s)
  have hVm (c : C) (t s : J) : Measurable (V c t s) :=
    ((measurable_profile hCK hρ₀ hω₀ xs hxs hdx c).comp
      (measurable_id.prodMk measurable_const)).prodMk
      (((sol.u_measurable c).comp (measurable_id.prodMk measurable_const)).prodMk
        ((sol.p_measurable c).comp (measurable_id.prodMk measurable_const)))
  have hVK (c : C) (t s : J) (y : ℝ) : V c t s y ∈ K :=
    mem_impactSet (c.property.1 y t) (sol.bound c y s s.property)
      (sol.probability c y s s.property)
  have hVc (t s : J) (y : ℝ) : Continuous fun c : C => V c t s y :=
    ((continuous_apply t).comp ((continuous_apply y).comp continuous_subtype_val)).prodMk
      (((sol.u_continuous y).comp (continuous_id.prodMk continuous_const)).prodMk
        ((sol.p_continuous y).comp (continuous_id.prodMk continuous_const)))
  let I (c : C) (t s : J) (y : ℝ) := b y (s, V c t s y)
  have hIm (c : C) (t s : J) : Measurable (I c t s) :=
    hbm.comp (measurable_id.prodMk (measurable_const.prodMk (hVm c t s)))
  have hIB (c : C) (t s : J) (y : ℝ) : |I c t s y| ≤ CK := hbound y s _ (hVK c t s y)
  have hwm (x : ℝ) : Measurable (M.w x) := hw.1.comp (measurable_const.prodMk measurable_id)
  have hwB (x y : ℝ) : |M.w x y| ≤ 1 := by
    rw [abs_of_nonneg (hw.2.2 x y).1]
    exact (hw.2.2 x y).2
  let f (c : C) (x : ℝ) (t : J) (y : ℝ) := M.w x y * I c t t y
  have hfm' (c : C) (x : ℝ) (t : J) : Measurable (f c x t) := (hwm x).mul (hIm c t t)
  have hfb' (c : C) (x : ℝ) (t : J) (y : ℝ) : |f c x t y| ≤ CK := by
    dsimp only [f]
    rw [abs_mul]
    exact (mul_le_mul (hwB x y) (hIB c t t y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfi (c : C) (x : ℝ) (t : J) : Integrable (f c x t) playerMeasure :=
    integrableBounded (hfm' c x t) (hfb' c x t)
  let Φ (c : C) (x : ℝ) (t : J) := ∫ y, f c x t y ∂playerMeasure
  have hmaps (c : C) : Φ c ∈ C := by
    refine ⟨fun x t => ?_, fun x x' t => ?_, fun ε hε x t s hts => ?_⟩
    · simpa only [Φ, Real.norm_eq_abs, playerMeasure_real_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := playerMeasure) (f := f c x t) (C := CK)
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hfb' c x t y)
    · have hdI : Integrable (fun y => |M.w x y - M.w x' y|) playerMeasure :=
        ((integrableBounded (hwm x) (hwB x)).sub (integrableBounded (hwm x') (hwB x'))).abs
      calc
        |Φ c x t - Φ c x' t| ≤ ∫ y, CK * |M.w x y - M.w x' y| ∂playerMeasure :=
          abs_integral_sub_le (hfi c x t) (hfi c x' t) (hdI.const_mul CK) fun y => by
            dsimp only [f]
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hIB c t t y) (abs_nonneg _)
        _ = CK * d x x' := integral_const_mul _ _
    · have htδ : dist t s < δ ⟨ε,hε⟩ := by simpa only [ω, dite_eq_left hε] using hts
      have hVs (y : ℝ) : dist (V c t t y) (V c t s y) ≤ R * dist t s := by
        rw [dist_prod_same_left, Prod.dist_eq, max_le_iff]
        exact ⟨(sol.u_lip c y t s t.property s.property).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
          (sol.p_lip c y t s t.property s.property).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
      let err (y : ℝ) := |I c t t y - I c t s y|
      have herr : (∫ y, err y ∂playerMeasure) ≤ (1-κ)*ε :=
        hδB ⟨ε,hε⟩ t s htδ _ _ (hVm c t t) (hVm c t s) (hVK c t t) (hVK c t s) hVs
      have herrI : Integrable err playerMeasure := integrableBounded
        (continuous_abs.measurable.comp ((hIm c t t).sub (hIm c t s))) (B := CK + CK) fun y => by
          dsimp only [err]
          rw [abs_abs]
          exact (abs_sub_le _ 0 _).trans (by
            simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (hIB c t t y) (hIB c t s y))
      have hwrI : Integrable (fun y => M.w x y * ρ y) playerMeasure :=
        integrableBounded ((hwm x).mul hρm) (B := B) fun y => by
          rw [abs_mul, abs_of_pos (hρ₀ y)]
          exact (mul_le_mul_of_nonneg_right (hwB x y) (hρ₀ y).le).trans
            (by simpa only [one_mul] using (hρ y).2)
      have hpoint (y : ℝ) : |f c x t y - f c x s y| ≤ err y + (k*ε) * (M.w x y * ρ y) := by
        dsimp only [f]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw.2.2 x y).1]
        have hpart : |I c t s y - I c s s y| ≤ k * (ρ y * ε) :=
          (impact_aggregate_lip hâ (le_max_left _ _) hK' hL'
            y s (c.val y t) (c.val y s) (sol.u c y s) (sol.p c y s)
            (c.property.1 y t) (c.property.1 y s)
            (fun e => (by simpa only [Real.norm_eq_abs] using
              norm_le_pi_norm (sol.u c y s) e : |sol.u c y s e| ≤ ‖sol.u c y s‖).trans
                (sol.bound c y s s.property))
            (sol.probability c y s s.property)).trans
              (mul_le_mul_of_nonneg_left (c.property.2.2 ε hε y t s hts) hk)
        calc
          M.w x y * |I c t t y - I c s s y| ≤ M.w x y * (err y + k * (ρ y * ε)) :=
            mul_le_mul_of_nonneg_left ((abs_sub_le _ (I c t s y) _).trans
              (add_le_add le_rfl hpart)) (hw.2.2 x y).1
          _ ≤ err y + (k*ε) * (M.w x y * ρ y) := by
            have h1 : M.w x y * err y ≤ err y := mul_le_of_le_one_left (abs_nonneg _) (hw.2.2 x y).2
            rw [mul_add]
            convert add_le_add h1 (le_refl ((k*ε)*(M.w x y*ρ y))) using 1
            ring
      calc
        |Φ c x t - Φ c x s| ≤ ∫ y, err y + (k*ε) * (M.w x y * ρ y) ∂playerMeasure :=
          abs_integral_sub_le (hfi c x t) (hfi c x s) (herrI.add (hwrI.const_mul _)) hpoint
        _ ≤ (1-κ)*ε + ε*(κ*ρ x) := by
          rw [integral_add herrI (hwrI.const_mul _), integral_const_mul]
          exact add_le_add herr (by
            rw [mul_comm k ε, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hweight x) hε.le)
        _ ≤ ρ x * ε := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hκ₁.le)
          (sub_nonneg.mpr (hρ x).1)) hε.le]
  have hΦ (x : ℝ) (t : J) : Continuous fun c : C => Φ c x t := by
    apply continuous_iff_seqContinuous.mpr
    intro seq c hseq
    have hpnt (y : ℝ) : Tendsto (fun n => f (seq n) x t y) atTop (𝓝 (f c x t y)) := by
      have hf : Continuous fun c : C => f c x t y :=
        continuous_const.mul ((hbc y).comp (continuous_const.prodMk (hVc t t y)))
      exact (hf.tendsto c).comp hseq
    exact tendsto_integral_of_dominated_convergence (fun _ => CK)
      (fun n => (hfm' (seq n) x t).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using hfb' (seq n) x t y)
      (Eventually.of_forall hpnt)
  obtain ⟨z, hz⟩ := MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint hnC
    (profileSet_convex d CK ρ ω) (fun c => ⟨Φ c, hmaps c⟩)
    ((continuous_pi fun x => continuous_pi (hΦ x)).subtype_mk hmaps)
  have hfixed (x : ℝ) (t : J) : Φ z x t = z.val x t :=
    congrFun (congrFun (congrArg Subtype.val hz) x) t
  let u (x t : ℝ) := sol.u z x (clamp t)
  let p (x t : ℝ) := sol.p z x (clamp t)
  have hue (x t : ℝ) (ht : t ∈ Icc 0 M.T) : u x t = sol.u z x t := by
    simp only [u, hclamp_eq t ht]
  have hpe (x t : ℝ) (ht : t ∈ Icc 0 M.T) : p x t = sol.p z x t := by
    simp only [p, hclamp_eq t ht]
  have huC (x : ℝ) : Continuous (u x) :=
    (sol.u_continuous x).comp (continuous_const.prodMk (continuous_subtype_val.comp hclamp))
  have hpC (x : ℝ) : Continuous (p x) :=
    (sol.p_continuous x).comp (continuous_const.prodMk (continuous_subtype_val.comp hclamp))
  have hZC (x : ℝ) : Continuous (Z z x) :=
    (hZc x).comp (continuous_const.prodMk continuous_id)
  have hsln : M.IsForwardBackwardSolution â u p (Z z) := by
    intro x hx
    refine ⟨⟨(huC x).continuousOn, fun t ht => ?_, fun e => ?_⟩,
      ⟨(hpC x).continuousOn, fun t ht => ?_⟩, ?_, fun t ht => ?_⟩
    · have hEq : sol.u z x =ᶠ[𝓝 t] u x :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
          (hue x s (Ioo_subset_Icc_self hs)).symm
      rw [hue x t (Ioo_subset_Icc_self ht)]
      exact ((sol.backward z x).2.1 t ht).congr_of_eventuallyEq hEq.symm
    · rw [hue x M.T (right_mem_Icc.2 hT₀)]
      exact (sol.backward z x).2.2 e
    · have hEq : sol.p z x =ᶠ[𝓝 t] p x :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
          (hpe x s (Ioo_subset_Icc_self hs)).symm
      change HasDerivAt (p x)
        (p x t ᵥ* M.controlledRates x (feedback â x (Z z x) (u x)) (Z z x) t) t
      simpa only [hpe x t (Ioo_subset_Icc_self ht), Model.controlledRates, feedback,
        hue x t (Ioo_subset_Icc_self ht)] using
        ((sol.forward z x).2 t ht).congr_of_eventuallyEq hEq.symm
    · rw [hpe x 0 (left_mem_Icc.2 hT₀)]
      exact sol.initial z x hx
    · calc
        Z z x t = Φ z x (clamp t) := (hfixed x (clamp t)).symm
        _ = M.aggregate (fun y => feedback â y (Z z y) (u y)) p x t := by
          simp only [Φ, f, I, b, impact, V, Z, u, p, Model.aggregate, feedback, playerMeasure,
            mul_comm (sol.p z _ _ _), hclamp_eq t ht]
  have hum : Measurable fun r : ℝ × ℝ => u r.1 r.2 :=
    (sol.u_measurable z).comp (measurable_fst.prodMk
      ((continuous_subtype_val.comp hclamp).measurable.comp measurable_snd))
  have hpm : Measurable fun r : ℝ × ℝ => p r.1 r.2 :=
    (sol.p_measurable z).comp (measurable_fst.prodMk
      ((continuous_subtype_val.comp hclamp).measurable.comp measurable_snd))
  refine ⟨u, p, Z z, hsln, fun x _ t ht => ?_, ?_,
    fun e => (measurable_pi_apply e).comp hum, fun e => (measurable_pi_apply e).comp hpm, ?_⟩
  · rw [hpe x t ht]
    exact sol.probability z x t ht
  · refine ⟨max U 1, fun x t e => ⟨?_, ?_⟩⟩
    · exact ((by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (u x t) e : |u x t e| ≤ ‖u x t‖).trans
          (sol.bound z x (clamp t) (clamp t).property)).trans (le_max_left _ _)
    · exact ((by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (p x t) e : |p x t e| ≤ ‖p x t‖).trans
          (probability_norm (sol.probability z x (clamp t) (clamp t).property))).trans
            (le_max_right _ _)
  · exact Model.isNashEquilibrium_of_isForwardBackwardSolution hrate hbdd hâ hfc hT₀
      (fun x hx => (hp₀ x hx).1) hsln (fun x _ => (hZC x).continuousOn)
      (fun x _ => feedback_admissible data le_rfl (hZC x).continuousOn (huC x).continuousOn)

end

end WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted
