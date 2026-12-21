/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CohenGrossberg
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter MeasureTheory Topology
open Domains.Biology.Neuroscience.CohenGrossberg

private def amplification : Fin 2 → ℝ → ℝ := fun _ _ => 1
private def input : Fin 2 → ℝ → ℝ := fun _ _ => 5
private def signal : Fin 2 → ℝ → ℝ := fun _ => id
private def coupling : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1
private def path (s : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 + 3 * s else 2 + 4 * s
private def velocity (i : Fin 2) : ℝ := if i = 0 then 3 else 4

-- With zero diagonal and unit cross-coupling, the velocities at (1, 2) are (3, 4).
-- The two constant-integrand terms give -35s; the two cross terms give the product.
private theorem model_values (s : ℝ) :
    field amplification input signal coupling (path 0) = velocity ∧
      lyapunov input signal coupling (path 0) (path s) =
        -35 * s + (1 + 3 * s) * (2 + 4 * s) := by
  constructor
  · funext i
    rw [field_apply, Matrix.mulVec_apply_eq_sum]
    fin_cases i <;> norm_num [amplification, input, signal, coupling, path, velocity,
      Fin.sum_univ_two]
  · rw [lyapunov_eq]
    norm_num [dotProduct, Matrix.mulVec_apply_eq_sum, input, signal, coupling, path, Fin.sum_univ_two,
      intervalIntegral.integral_const]
    ring

-- Compute the left side from the elementary polynomial, without the Lyapunov theorem.
example : HasDerivAt (fun s => lyapunov input signal coupling (path 0) (path s)) (-25) 0 := by
  rw [show (fun s => lyapunov input signal coupling (path 0) (path s)) =
    (fun s => -35 * s + (1 + 3 * s) * (2 + 4 * s)) from funext fun s => (model_values s).2]
  have h := hasDerivAt_id (0 : ℝ)
  have h₁ := (h.const_mul 3).const_add (1 : ℝ)
  have h₂ := (h.const_mul 4).const_add (2 : ℝ)
  convert (h.const_mul (-35)).fun_add (h₁.fun_mul h₂) using 1 <;> norm_num [id]

-- Compute the right side separately: the two dissipation terms are 9 and 16.
example :
    let rhs := -∑ i, amplification i (path 0 i) * deriv (signal i) (path 0 i) *
      (input i (path 0 i) - ∑ k, coupling i k * signal k (path 0 k)) ^ 2
    rhs = (-25 : ℝ) ∧ rhs ≤ 0 := by
  norm_num [amplification, input, signal, coupling, path, Fin.sum_univ_two]

-- Client API on the same genuinely coupled model, at a point where the derivative is negative.
example : HasDerivAt (fun s => lyapunov input signal coupling (path 0) (path s)) (-25) 0 := by
  have hstd : StandingHypotheses amplification input signal coupling :=
    StandingHypotheses.mk
      (fun i j => by simp [coupling, eq_comm])
      (fun i j => by by_cases h : i = j <;> simp [coupling, h])
      (fun _ => continuous_const.continuousOn)
      (fun _ _ _ => zero_lt_one)
      (fun _ => continuous_const.continuousOn)
      (fun _ _ h => h)
      (fun _ => differentiable_id.differentiableOn)
      (fun _ => monotone_id.monotoneOn _)
  have hd : ∀ i, ContDiffOn ℝ 1 (signal i) (Set.Ioi 0) :=
    fun _ => contDiff_id.contDiffOn
  have hpos : ∀ i, 0 < path 0 i := by
    intro i
    fin_cases i <;> norm_num [path]
  have hpath : HasDerivAt path (field amplification input signal coupling (path 0)) 0 := by
    rw [(model_values 0).1, hasDerivAt_pi]
    intro i
    have h := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · simpa [path, velocity] using (h.const_mul 3).const_add (1 : ℝ)
    · simpa [path, velocity] using (h.const_mul 4).const_add (2 : ℝ)
  have h := (hasDerivAt_lyapunov amplification input signal coupling hstd hd (path 0) hpos
    path 0 hpath hpos).1
  norm_num [amplification, input, signal, coupling, path, Fin.sum_univ_two] at h
  exact h

-- An uncoupled coordinate with a(x) = x and b(x) = -1 solves x' = -x.
private noncomputable def decayPath (t : ℝ) : Unit → ℝ := fun _ => Real.exp (-t)

private theorem decay_solution (t : ℝ) :
    HasDerivWithinAt decayPath
      (field (fun _ => id) (fun _ _ => -1) (fun _ _ => 0) 0 (decayPath t)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  rw [field_apply]
  simpa [decayPath] using ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt

-- Check both conclusions independently of the theorem on a nonconstant solution.
example (t : ℝ) (ht : 0 ≤ t) : 0 < decayPath t () ∧ decayPath t () ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

-- This model uses the finite-input / divergent reciprocal integral boundary hypothesis.
private theorem lintegral_one_div_Ioc :
    ∫⁻ z in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / z) = ⊤ := by
  by_contra! h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun z : ℝ => 1 / z :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hz => one_div_nonneg.mpr hz.1.le
  have hint : IntegrableOn (fun z : ℝ => 1 / z) (Set.Ioc 0 1) :=
    ⟨(measurable_const.div measurable_id).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.mpr h)⟩
  have hinterval : IntervalIntegrable (fun z : ℝ => z⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa only [one_div] using hint
  simp [intervalIntegrable_inv_iff] at hinterval

example : (∀ t ≥ 0, 0 < decayPath t ()) ∧ ∃ M, ∀ t ≥ 0, decayPath t () ≤ M := by
  let a : Unit → ℝ → ℝ := fun _ => id
  let b : Unit → ℝ → ℝ := fun _ _ => -1
  let d : Unit → ℝ → ℝ := fun _ _ => 0
  let C : Matrix Unit Unit ℝ := 0
  have hstd : StandingHypotheses a b d C :=
    StandingHypotheses.mk (by simp [C]) (by simp [C])
      (fun _ => continuous_id.continuousOn) (fun _ _ h => h)
      (fun _ => continuous_const.continuousOn) (by simp [d])
      (fun _ => differentiable_const _ |>.differentiableOn)
      (fun _ => monotone_const.monotoneOn _)
  have hbdry : BoundaryHypotheses a b d C := BoundaryHypotheses.mk
    (fun _ => ⟨-1, by norm_num, Eventually.of_forall (by simp [b, C])⟩)
    (fun _ => Or.inr ⟨⟨-1, tendsto_const_nhds⟩, 1, zero_lt_one, lintegral_one_div_Ioc⟩)
  obtain ⟨hpos, M, hM⟩ := pos_and_bounded a b d C hstd hbdry decayPath
    (fun t _ => decay_solution t) (fun _ => Real.exp_pos _)
  exact ⟨fun t ht => hpos t ht (), M, fun t ht => hM t ht ()⟩

open WantedExt.Biology.Neuroscience.CohenGrossbergWanted (tendsto_equilibrium)

-- A decaying neuron crosses its positive threshold at t = 1 and tends to the
-- boundary equilibrium. Its signal is smooth, zero below threshold and active above.
private noncomputable def gatedSignal (r : ℝ) : ℝ := expNegInvGlue (r - 1 / 2)

private lemma gatedSignal_deriv_pos {r : ℝ} (hr : 1 / 2 < r) : 0 < deriv gatedSignal r := by
  have h : HasDerivAt expNegInvGlue ((r - 1 / 2)⁻¹ ^ 2 * expNegInvGlue (r - 1 / 2))
      (r - 1 / 2) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (r - 1 / 2)
  have hd := h.comp r ((hasDerivAt_id' r).sub_const (1 / 2))
  change 0 < deriv (expNegInvGlue ∘ (fun x => x - 1 / 2)) r
  rw [hd.deriv, mul_one]
  exact mul_pos (sq_pos_of_pos (inv_pos.2 (sub_pos.2 hr))) (expNegInvGlue.pos_of_pos (sub_pos.2 hr))

private noncomputable def rationalPath (t : ℝ) : Unit → ℝ := fun _ => (1 + t)⁻¹

example : 0 < gatedSignal (rationalPath 0 ()) ∧ gatedSignal (rationalPath 1 ()) = 0 := by
  constructor
  · apply expNegInvGlue.pos_of_pos
    norm_num [rationalPath]
  · apply expNegInvGlue.zero_of_nonpos
    norm_num [rationalPath]

example : Tendsto rationalPath atTop (𝓝 0) := by
  let a : Unit → ℝ → ℝ := fun _ => id
  let b : Unit → ℝ → ℝ := fun _ r => -r
  let d : Unit → ℝ → ℝ := fun _ => gatedSignal
  let C : Matrix Unit Unit ℝ := 0
  have hstd : StandingHypotheses a b d C :=
    ⟨by simp [C], by simp [C], fun _ => continuous_id.continuousOn, fun _ _ h => h,
      fun _ => continuous_neg.continuousOn, fun _ _ _ => expNegInvGlue.nonneg _,
      fun _ => ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero |>.comp
        (differentiable_id.sub_const (1 / 2))).differentiableOn,
      fun _ _ _ _ _ h => expNegInvGlue.monotone (sub_le_sub_right h _)⟩
  have hbdry : BoundaryHypotheses a b d C := by
    refine ⟨fun _ => ⟨-1, by norm_num, ?_⟩, fun _ => Or.inr ⟨⟨0, ?_⟩, 1, zero_lt_one,
      lintegral_one_div_Ioc⟩⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      simpa [b, C] using neg_le_neg hr
    · simpa [b] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hx (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt rationalPath
      (field a b d C (rationalPath t)) (Set.Ici 0) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    have h := (((hasDerivAt_id' t).const_add (1 : ℝ)).inv (by linarith : 1 + t ≠ 0))
    convert h.hasDerivWithinAt using 1
    · rfl
    simp [field, a, b, C, rationalPath, div_eq_mul_inv, sq]
  obtain ⟨e, _, he, hlim⟩ := tendsto_equilibrium
    a b d C hstd hbdry (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ _ _ h => expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h))
    (fun _ _ h => gatedSignal_deriv_pos h)
    (fun _ c u v _ huv => by
      obtain ⟨r, hr, hne⟩ := (Set.Ioo_infinite huv).exists_notMem_finite (Set.finite_singleton (-c))
      exact ⟨r, hr, fun he => hne (neg_eq_iff_eq_neg.mp he)⟩)
    (fun U => (Set.countable_singleton (0 : Unit → ℝ)).mono fun y hy => by
      funext i
      by_cases hi : i ∈ U
      · have h := (hy.1 i hi).2
        simpa [a, b, C] using h
      · exact hy.2 i hi) rationalPath hx (by norm_num [rationalPath])
  suffices e = 0 by rwa [this] at hlim
  funext i
  simpa [field, a, b, C] using congrFun he i

-- With self-inhibition 2 and input 1 + 1/r, the input diverges at zero and
-- the only nonnegative equilibrium is 1. Check the active-subsystem branch.
private def selfInhibition : Matrix Unit Unit ℝ := fun _ _ => 2

private lemma active_root {r : ℝ} (hr : 0 ≤ r) (he : 1 + r⁻¹ - 2 * r = 0) : r = 1 := by
  rcases hr.eq_or_lt with heq | hp
  · simp [← heq] at he
  · have h := congrArg (· * r) he
    rw [sub_mul, add_mul, inv_mul_cancel₀ hp.ne', one_mul, zero_mul] at h
    have hz : (r - 1) * (2 * r + 1) = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

example (x : ℝ → Unit → ℝ)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x
      (field (fun _ _ => 1) (fun _ r => 1 + r⁻¹) (fun _ => id) selfInhibition (x t))
      (Set.Ici 0) t) (hx0 : 0 < x 0 ()) : Tendsto x atTop (𝓝 (fun _ => 1)) := by
  let a : Unit → ℝ → ℝ := fun _ _ => 1
  let b : Unit → ℝ → ℝ := fun _ r => 1 + r⁻¹
  let d : Unit → ℝ → ℝ := fun _ => id
  have hstd : StandingHypotheses a b d selfInhibition := ⟨fun _ _ => rfl,
    by norm_num [selfInhibition], fun _ => continuous_const.continuousOn, fun _ _ _ => zero_lt_one,
    fun _ => continuousOn_const.add (continuousOn_id.inv₀ (fun _ (hr : 0 < _) => hr.ne')),
    fun _ _ h => h, fun _ => differentiable_id.differentiableOn,
    fun _ => monotone_id.monotoneOn _⟩
  have hbdry : BoundaryHypotheses a b d selfInhibition := by
    refine ⟨fun _ => ⟨-1, by norm_num, ?_⟩, fun _ => Or.inl
      (tendsto_atTop_add_const_left _ 1 tendsto_inv_nhdsGT_zero)⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    change 1 + r⁻¹ - 2 * r ≤ -1
    have h : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  obtain ⟨e, he0, he, hlim⟩ := tendsto_equilibrium
    a b d selfInhibition hstd hbdry (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ h₁ h₂ => le_antisymm h₂ h₁) (fun _ _ _ => by simp [d])
    (fun _ c u v _ huv => by
      obtain ⟨r, hr, hne⟩ := (Set.Ioo_infinite huv).exists_notMem_finite
        (Set.finite_singleton ((c - 1)⁻¹))
      refine ⟨r, hr, fun (he : 1 + r⁻¹ = c) => hne ?_⟩
      simp [← he])
    (fun U => (Set.countable_singleton (fun k : Unit => if k ∈ U then (1 : ℝ) else 0)).mono
      fun y hy => by
        funext i
        by_cases hi : i ∈ U
        · have hall : U = Finset.univ :=
            Finset.eq_univ_of_forall fun k => Subsingleton.elim i k ▸ hi
          simpa [hi] using active_root (hy.1 i hi).1.le (by
            simpa [a, b, d, selfInhibition, hall] using (hy.1 i hi).2)
        · simpa [hi] using hy.2 i hi) x hx (fun _ => hx0)
  have heq : e = fun _ => 1 := funext fun i => active_root (he0 i) (by
    simpa [field, a, b, d, selfInhibition] using congrFun he i)
  rwa [heq] at hlim
