/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DelayInstability
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Four population rates with a common transmission delay

Chen et al., *Emergence of Beta Oscillations of a Resonance Model for Parkinson's Disease*
(2020), [§2.1, (2)–(6)](https://doi.org/10.1155/2020/8824760). Coordinates are STN, GPe,
excitatory cortex and inhibitory cortex, in that order. All populations use one positive
relaxation time and one nonnegative delay, not the distinct times in (1). Positive weights
are magnitudes; the signs belong to the synaptic connections. The external drives are real.
Each baseline rate lies strictly between zero and its maximum. A specified equilibrium is a
fixed point of the four responses, not a choice of independent linear gains. This is a
linearization of the history field, not a stability, nonlinear Hopf or empirical result.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.CortexSTNGPe

open MathlibExt.Analysis.ODE.DelayInstability Matrix Set

/-- Parameters of Chen et al. (2)–(3). Rates are in S,G,E,I order. All five weights are
positive magnitudes; `cortex` and `striatal` are constant real drives. `tau` is the common
positive relaxation time; the transmission delay is supplied separately in the same units. -/
structure Params where
  /-- Common relaxation time. -/
  tau : ℝ
  /-- Positivity of the common relaxation time. -/
  tau_pos : 0 < tau
  /-- Baseline firing rates, ordered S,G,E,I. -/
  baseline : Fin 4 → ℝ
  /-- Maximum firing rates, ordered S,G,E,I. -/
  maximum : Fin 4 → ℝ
  /-- Every baseline firing rate is positive. -/
  baseline_pos : ∀ i, 0 < baseline i
  /-- Every baseline is strictly below the corresponding maximum. -/
  baseline_lt : ∀ i, baseline i < maximum i
  /-- Excitatory cortical input to STN. -/
  cs : ℝ
  /-- Inhibitory GPe input to STN. -/
  gs : ℝ
  /-- Excitatory STN input to GPe. -/
  sg : ℝ
  /-- GPe self-inhibition. -/
  gg : ℝ
  /-- Common magnitude of the two cortical connections. -/
  cc : ℝ
  /-- Positive connection magnitudes, including cortical feedback. -/
  weights_pos : 0 < cs ∧ 0 < gs ∧ 0 < sg ∧ 0 < gg ∧ 0 < cc
  /-- External input to excitatory cortex. -/
  cortex : ℝ
  /-- Constant drive subtracted from the GPe input. -/
  striatal : ℝ

/-- Population `i`'s firing response to net input `u`, with `0 < baseline i < maximum i`,
as in Chen et al. (2). -/
def response (P : Params) (i : Fin 4) (u : ℝ) : ℝ :=
  P.maximum i / (1 + (P.maximum i - P.baseline i) / P.baseline i *
    Real.exp (-4 * u / P.maximum i))

/-- The rate-dependent slope formula for (2), defined on all real `x`. At the output of
the sigmoid it equals the derivative with respect to its input. -/
def slope (P : Params) (i : Fin 4) (x : ℝ) : ℝ := 4 / P.maximum i * x * (1 - x / P.maximum i)

private theorem maximum_pos (P : Params) (i : Fin 4) : 0 < P.maximum i :=
  (P.baseline_pos i).trans (P.baseline_lt i)

/-- For positive baseline below maximum, every finite real input produces a rate strictly
between zero and that maximum. -/
theorem response_range (P : Params) (i : Fin 4) (u : ℝ) :
    0 < response P i u ∧ response P i u < P.maximum i := by
  have ht := mul_pos (div_pos (sub_pos.mpr (P.baseline_lt i)) (P.baseline_pos i))
    (Real.exp_pos (-4 * u / P.maximum i))
  have hd := (show (0 : ℝ) < 1 by norm_num).trans (lt_add_of_pos_right 1 ht)
  have hm := mul_pos (maximum_pos P i) ht
  exact ⟨div_pos (maximum_pos P i) hd, (div_lt_iff₀ hd).2 (by linarith)⟩

/-- With positive baseline strictly below maximum, differentiating the actual firing
response (2) gives the slope evaluated at its output. -/
theorem hasDerivAt_response (P : Params) (i : Fin 4) (u : ℝ) :
    HasDerivAt (response P i) (slope P i (response P i u)) u := by
  let k := (P.maximum i - P.baseline i) / P.baseline i
  have hk : 0 < k := div_pos (sub_pos.mpr (P.baseline_lt i)) (P.baseline_pos i)
  have hd : 0 < 1 + k * Real.exp (-4 * u / P.maximum i) := by positivity
  have he := ((((hasDerivAt_id u).const_mul (-4)).div_const (P.maximum i)).exp).const_mul k
  convert (hasDerivAt_const u (P.maximum i)).div (he.const_add 1) hd.ne' using 1
  · rfl
  · change 4 / P.maximum i * (P.maximum i / (1 + k * Real.exp _)) *
        (1 - P.maximum i / (1 + k * Real.exp _) / P.maximum i) = _
    simp only [id_eq, mul_one, zero_mul, zero_sub]
    generalize Real.exp (-4 * u / P.maximum i) = y at hd ⊢
    field_simp [hd.ne', (maximum_pos P i).ne']
    ring

/-- Signed synaptic matrix (rows receive, columns send) of the S,G,E,I circuit (3).
Magnitudes in `Params` are strictly positive. -/
def weights (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -P.gs, P.cs, 0; P.sg, -P.gg, 0, 0; 0, 0, 0, -P.cc; 0, 0, P.cc, 0]

/-- Net synaptic input from the delayed S,G,E,I rates, including the two real drives (3). -/
def input (P : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (weights P).mulVec x + ![0, -P.striatal, P.cortex, 0]

/-- A fixed population vector for the four firing responses of (3); the history of each
population is constant at this vector, independent of the common nonnegative lag. -/
def IsEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop := ∀ i, response P i (input P x i) = x i

/-- The right-hand side of (3) on continuous histories on `[-T,0]`. All four rates relax
with the same positive time constant and receive their input at the same nonnegative lag. -/
def field (P : Params) {T : ℝ} (hT : 0 ≤ T) (ψ : C(Icc (-T) 0, Fin 4 → ℝ)) : Fin 4 → ℝ :=
  fun i => (response P i (input P (ψ ⟨-T, left_mem_Icc.2 (neg_nonpos.2 hT)⟩) i) -
    ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hT)⟩ i) / P.tau

/-- At any nonnegative common lag, a constant path solves the sigmoid delay equation (3)
exactly when its four rates equal their responses. -/
theorem constant_solution_iff (P : Params) {T : ℝ} (hT : 0 ≤ T) (x : Fin 4 → ℝ) :
    IsSolution T (field P hT) (ContinuousMap.const ℝ x) ↔ IsEquilibrium P x := by
  constructor
  · intro h i
    have he := congrFun ((h 0 le_rfl).unique (hasDerivAt_const 0 x)) i
    change (response P i (input P x i) - x i) / P.tau = 0 at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right P.tau_pos.ne')
  · intro h t _
    have he : field P hT (segment T (ContinuousMap.const ℝ x) t) = 0 := by
      funext i
      change (response P i (input P x i) - x i) / P.tau = 0
      rw [h, sub_self, zero_div]
    rw [he]
    exact hasDerivAt_const t x

/-- The signed rows of (3) scaled by the output-rate slope formula and by `1/τ`. At a
four-response equilibrium these are the delayed coefficients of the history derivative. -/
def delayedMatrix (P : Params) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (slope P i (x i) / P.tau) * weights P i j

/-- At a fixed point of (3), every sigmoid slope is positive, since the response lies
strictly between zero and its maximum. -/
theorem slope_pos (P : Params) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x) (i : Fin 4) :
    0 < slope P i (x i) := by
  obtain ⟨h₁, h₂⟩ := response_range P i (input P x i)
  rw [hx i] at h₁ h₂
  exact mul_pos (mul_pos (div_pos (by norm_num) (maximum_pos P i)) h₁)
    (sub_pos.mpr ((div_lt_one (maximum_pos P i)).2 h₂))

/-- At an equilibrium of (3), both feedback products `a₁₂a₂₁` and `a₃₄a₄₃` are negative,
as is the GPe self-interaction `a₂₂`, for strictly positive synaptic magnitudes. -/
theorem loop_signs (P : Params) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x) :
    let A := delayedMatrix P x
    A 0 1 * A 1 0 < 0 ∧ A 2 3 * A 3 2 < 0 ∧ A 1 1 < 0 := by
  obtain ⟨_, hgs, hsg, hgg, hcc⟩ := P.weights_pos
  have h (i : Fin 4) := div_pos (slope_pos P hx i) P.tau_pos
  exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h 0) (neg_lt_zero.mpr hgs))
      (mul_pos (h 1) hsg),
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h 2) (neg_lt_zero.mpr hcc))
      (mul_pos (h 3) hcc), mul_neg_of_pos_of_neg (h 1) (neg_lt_zero.mpr hgg)⟩

private theorem delayedMatrix_mulVec (P : Params) (x v : Fin 4 → ℝ) (i : Fin 4) :
    (delayedMatrix P x).mulVec v i = (slope P i (x i) / P.tau) * (weights P).mulVec v i := by
  simp only [mulVec, dotProduct, delayedMatrix, Finset.mul_sum, mul_assoc]

/-- Fréchet derivative of the four-sigmoid history field at a constant equilibrium for any
nonnegative common lag. The current coefficient is `−1/τ` times the identity; the delayed
one multiplies each signed row of (3) by its derived equilibrium slope divided by `τ`. -/
theorem hasFDerivAt_field (P : Params) {T : ℝ} (hT : 0 ≤ T) {x : Fin 4 → ℝ}
    (hx : IsEquilibrium P x) :
    HasFDerivAt (field P hT) (pointDelay hT (-(P.tau⁻¹) • ContinuousLinearMap.id ℝ _)
      ((delayedMatrix P x).mulVecLin.toContinuousLinearMap)) (ContinuousMap.const _ x) := by
  let z : Icc (-T) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 hT)⟩
  let d : Icc (-T) 0 := ⟨-T, left_mem_Icc.2 (neg_nonpos.2 hT)⟩
  let ev (t : Icc (-T) 0) : C(Icc (-T) 0, Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousMap.evalCLM (R := ℝ) t
  let row (i : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) i).comp
    ((weights P).mulVecLin.toContinuousLinearMap.comp (ev d))
  let cur (i : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) i).comp (ev z)
  let b : Fin 4 → ℝ := ![0, -P.striatal, P.cortex, 0]
  let k (i : Fin 4) := slope P i (x i)
  let φ := ContinuousMap.const (Icc (-T) 0) x
  have hi (i : Fin 4) : HasFDerivAt (fun ψ => row i ψ + b i) (row i) φ :=
    (row i).hasFDerivAt.add_const _
  have hr (i : Fin 4) := (hasDerivAt_response P i (input P x i)).comp_hasFDerivAt φ (hi i)
  have hr' (i : Fin 4) : HasFDerivAt (fun ψ => response P i (input P (ψ d) i))
      (k i • row i) φ := by
    have hr₁ := hr i
    rw [hx i] at hr₁
    exact hr₁
  have h (i : Fin 4) := ((hr' i).sub (cur i).hasFDerivAt).const_smul P.tau⁻¹
  have hh := hasFDerivAt_pi.mpr h
  convert hh using 1
  · funext ψ i
    change (response P i (input P (ψ d) i) - ψ z i) / P.tau =
      P.tau⁻¹ * (response P i (input P (ψ d) i) - ψ z i)
    ring
  · ext ψ i
    change -(P.tau⁻¹) * ψ z i + (delayedMatrix P x).mulVec (ψ d) i =
      P.tau⁻¹ * (slope P i (x i) * (weights P).mulVec (ψ d) i - ψ z i)
    rw [delayedMatrix_mulVec]
    ring

end Domains.Biology.Neuroscience.CortexSTNGPe
