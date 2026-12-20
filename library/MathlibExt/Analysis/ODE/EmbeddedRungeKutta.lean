/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Embedded Runge–Kutta pairs and step-size prediction

Two explicit Runge–Kutta updates use the same stage evaluations but different weights.
Their difference estimates the local defect of the lower-order update. The step-size
predictions are exact for a power-law error model, not guaranteed bounds for a general
vector field. For per-unit-time control the rate tolerance is multiplied by the current
step size before comparing it with the raw error estimate. This supplies the factor of
`h` omitted in the numerator of (6.5.4) when the tolerance denotes an error per unit time.
An accepted trial returns the higher-order update; a rejected trial
leaves the state unchanged and supplies a proposed retry size when defined.

## References

* T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition,
  §6.5.1 (error estimate, predictions, and acceptance) and §6.5.2 (shared stages and
  Bogacki–Shampine tableau (6.5.5)). <https://fncbook.com/adaptive-rk>
* P. Bogacki and L. F. Shampine, “A 3(2) pair of Runge–Kutta formulas,”
  *Applied Mathematics Letters* 2 (1989), 321–325. DOI: 10.1016/0893-9659(89)90079-7.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.RungeKutta

open Filter Asymptotics
open scoped Topology Matrix

/-- **Embedded explicit Runge–Kutta pair.** The lower-order method supplies the strictly
lower-triangular stage matrix, its row-sum nodes and its output weights. The higher-order
method uses the same stage matrix and nodes, but a second vector of weights. Accuracy
orders are properties of the outputs, not assumed from the data alone. -/
structure EmbeddedPair (s : ℕ) where
  /-- The stage matrix and lower-order weights. -/
  lower : ExplicitRK s
  /-- The weights of the higher-order output. -/
  higherWeights : Fin s → ℝ

namespace EmbeddedPair

variable {s : ℕ} (P : EmbeddedPair s)

/-- **Higher Runge–Kutta tableau of an embedded pair.** Replace the lower method's
weights by the higher weights, leaving the matrix and hence the nodes unchanged. -/
def higher : ExplicitRK s where
  a := P.lower.a
  b := P.higherWeights
  lower := P.lower.lower

section Updates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ)

/-- **Shared stages of an embedded Runge–Kutta pair.** Changing the output weights
leaves every stage evaluation unchanged. -/
theorem stage_higher_eq (i : Fin s) :
    stage P.higher f t u h i = stage P.lower f t u h i := by
  induction i using (measure (fun j : Fin s => j.val)).wf.induction with
  | h i ih =>
    conv_lhs => rw [stage_eq]
    conv_rhs => rw [stage_eq]
    have hc : P.higher.c i = P.lower.c i := rfl
    rw [hc]
    congr 3
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj, ih j hj]
      rfl
    · rw [ite_eq_right hj, ite_eq_right hj]

/-- **Two updates from a single stage vector.** For the stages `k` of the lower
method, return `u + h • ∑ i, b i • k i` and `u + h • ∑ i, bHigh i • k i`, in that order. -/
def candidates : E × E :=
  let k := stage P.lower f t u h
  (u + h • ∑ i, P.lower.b i • k i, u + h • ∑ i, P.higherWeights i • k i)

/-- **Agreement with the two standalone steps.** The shared-stage computation gives
the same two values as separate steps of the lower and higher tableaux. -/
theorem candidates_eq_steps :
    P.candidates f t u h = (rkStep P.lower f t u h, rkStep P.higher f t u h) := by
  change (rkStep P.lower f t u h, u + h • ∑ i, P.higherWeights i • stage P.lower f t u h i) =
    (rkStep P.lower f t u h, u + h • ∑ i, P.higherWeights i • stage P.higher f t u h i)
  simp only [P.stage_higher_eq f t u h]

/-- **Embedded error estimate.** The norm of the higher update minus the lower update
estimates the magnitude of the lower method's local defect. -/
def errorEstimate : ℝ := ‖(P.candidates f t u h).2 - (P.candidates f t u h).1‖

/-- **Defect of the embedded error estimate.** The difference between the estimate and
the norm of the lower method's defect is bounded by the norm of the higher defect. -/
theorem abs_errorEstimate_sub_defect_le (exactValue : E) :
    |P.errorEstimate f t u h - ‖exactValue - (P.candidates f t u h).1‖| ≤
      ‖(P.candidates f t u h).2 - exactValue‖ := by
  let v := P.candidates f t u h
  have he : (v.2 - v.1) - (exactValue - v.1) = v.2 - exactValue := by abel
  change |‖v.2 - v.1‖ - ‖exactValue - v.1‖| ≤ ‖v.2 - exactValue‖
  rw [← he]
  exact abs_norm_sub_norm_le _ _

/-- **Local orders of an embedded pair against a reference.** Starting from `(t, u)`,
the lower and higher local defects against `exactValue h` are respectively
`O(h^(p+1))` and `O(h^(p+2))` as the positive step size tends to zero. For an ODE,
`exactValue h` is typically the exact solution at `t + h` starting at `u` at time `t`. -/
def HasLocalOrdersAt (p : ℕ) (exactValue : ℝ → E) : Prop :=
  ((fun δ => exactValue δ - (P.candidates f t u δ).1) =O[𝓝[>] 0] fun δ => δ ^ (p + 1)) ∧
  ((fun δ => (P.candidates f t u δ).2 - exactValue δ) =O[𝓝[>] 0] fun δ => δ ^ (p + 2))

/-- **Order of the embedded estimate's discrepancy.** The discrepancy between the
estimate and the magnitude of the lower defect is `O(h^(p+2))` for a pair of local
orders `p` and `p+1`. -/
theorem errorEstimate_sub_defect_isBigO (p : ℕ) (exactValue : ℝ → E)
    (hp : P.HasLocalOrdersAt f t u p exactValue) :
    (fun δ => P.errorEstimate f t u δ - ‖exactValue δ - (P.candidates f t u δ).1‖)
      =O[𝓝[>] 0] fun δ => δ ^ (p + 2) := by
  apply IsBigO.trans _ hp.2
  apply IsBigO.of_bound'
  exact Eventually.of_forall fun δ => by
    simpa only [Real.norm_eq_abs] using P.abs_errorEstimate_sub_defect_le f t u δ (exactValue δ)

/-- **Local order of the embedded estimate.** When the lower and higher defects have
orders `O(h^(p+1))` and `O(h^(p+2))`, the estimate is `O(h^(p+1))` as well. -/
theorem errorEstimate_isBigO (p : ℕ) (exactValue : ℝ → E)
    (hp : P.HasLocalOrdersAt f t u p exactValue) :
    (fun δ => P.errorEstimate f t u δ) =O[𝓝[>] 0] fun δ => δ ^ (p + 1) := by
  have hsmall : (fun δ : ℝ => δ ^ (p + 2)) =O[𝓝[>] 0] fun δ => δ ^ (p + 1) :=
    (isLittleO_pow_pow (Nat.lt_succ_self (p + 1))).isBigO.mono nhdsWithin_le_nhds
  have hdiff := (P.errorEstimate_sub_defect_isBigO f t u p exactValue hp).trans hsmall
  simpa only [sub_add_cancel] using hdiff.add hp.1.norm_left

end Updates
end EmbeddedPair

/-- **Step-size prediction modes.** The local target is either a budget per step,
or a budget per unit time. In the latter case the target budget for the current
step is the rate tolerance multiplied by its size. -/
inductive PredictionMode where
  | perStep
  | perUnitTime

namespace PredictionMode

/-- **Exponent of the predicted error ratio.** The per-step model scales as `q^(p+1)`;
the per-unit-time model, which divides by the step size, scales as `q^p`. -/
def power (mode : PredictionMode) (p : ℕ) : ℕ :=
  match mode with
  | .perStep => p + 1
  | .perUnitTime => p

/-- **Error compared with the tolerance.** In the per-unit-time mode the estimate
is first divided by the current step size. A trial uses a positive step size. -/
noncomputable def scaledError (mode : PredictionMode) (h err : ℝ) : ℝ :=
  match mode with
  | .perStep => err
  | .perUnitTime => err / h

end PredictionMode

/-- **Step-size multiplier.** For positive tolerance and positive scaled error, use
`(tol / err) ^ (1 / power)`, where `power` is `p+1` per step and `p` per unit time.
The real-power formula is returned only when its tolerance, error and power are positive.
In the rate model the numerator relative to the raw estimate is the current step's
budget `tol * h`. In particular a zero scaled estimate gives no finite multiplier. -/
noncomputable def predictFactor (mode : PredictionMode) (p : ℕ) (tol err : ℝ) : Option ℝ :=
  if 0 < tol ∧ 0 < err ∧ 0 < mode.power p then
    some ((tol / err) ^ ((1 : ℝ) / (mode.power p : ℝ)))
  else none

/-- **Exactness of prediction in the power-law model.** For positive inputs, the
predicted multiplier is positive and rescaling the model by its specified power gives
exactly the requested tolerance. This is an identity of the model, not an error guarantee. -/
theorem predictFactor_spec (mode : PredictionMode) (p : ℕ) {tol err : ℝ}
    (ht : 0 < tol) (he : 0 < err) (hp : 0 < mode.power p) :
    ∃ q > 0, predictFactor mode p tol err = some q ∧ err * q ^ mode.power p = tol := by
  let n := mode.power p
  let q := (tol / err) ^ ((1 : ℝ) / (n : ℝ))
  refine ⟨q, Real.rpow_pos_of_pos (div_pos ht he) _, ?_, ?_⟩
  · simp [predictFactor, ht, he, hp, q, n]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    have hmul : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by field_simp
    change err * ((tol / err) ^ ((1 : ℝ) / (n : ℝ))) ^ n = tol
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ht.le he.le), hmul, Real.rpow_one]
    rw [mul_comm, div_mul_cancel₀ _ he.ne']

/-- **Outcome of one adaptive trial.** Acceptance advances time and state. Rejection
keeps both unchanged and optionally proposes a retry step size. -/
inductive TrialResult (E : Type*) where
  | accept (time : ℝ) (value : E)
  | retry (nextStep : Option ℝ)

/-- **Adaptive embedded Runge–Kutta trial.** Use the same stage vector for both outputs.
For positive step size and tolerance, advance to `t + h` with the higher candidate if the
scaled error is at most the tolerance. Otherwise return a retry at `q * h` when the
prediction is defined. Nonpositive step sizes or tolerances give no advance or retry size. -/
noncomputable def EmbeddedPair.trial {s : ℕ} (P : EmbeddedPair s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → E)
    (t : ℝ) (u : E) (h : ℝ) (mode : PredictionMode) (p : ℕ) (tol : ℝ) : TrialResult E :=
  if 0 < h ∧ 0 < tol then
    let v := P.candidates f t u h
    let err := mode.scaledError h ‖v.2 - v.1‖
    if err ≤ tol then .accept (t + h) v.2
    else .retry ((predictFactor mode p tol err).map (· * h))
  else .retry none

/-- **Acceptance of the higher candidate.** For a positive step size `h` and positive
tolerance `tol`, a trial whose scaled error is at most `tol` advances to `t + h` with the
higher Runge–Kutta update, not the lower one. -/
theorem EmbeddedPair.trial_accept {s : ℕ} (P : EmbeddedPair s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → E)
    (t : ℝ) (u : E) (h : ℝ) (mode : PredictionMode) (p : ℕ) (tol : ℝ)
    (hpos : 0 < h) (htol : 0 < tol)
    (hOK : mode.scaledError h (P.errorEstimate f t u h) ≤ tol) :
    P.trial f t u h mode p tol = .accept (t + h) (rkStep P.higher f t u h) := by
  rw [EmbeddedPair.trial, ite_eq_left ⟨hpos, htol⟩]
  let v := P.candidates f t u h
  let err := mode.scaledError h (P.errorEstimate f t u h)
  change (if err ≤ tol then TrialResult.accept (t + h) v.2
    else TrialResult.retry ((predictFactor mode p tol err).map (· * h))) = _
  rw [ite_eq_left hOK]
  exact congrArg (fun v : E × E => TrialResult.accept (t + h) v.2) (P.candidates_eq_steps f t u h)

/-- **Rejection and retry size.** For a positive step size and tolerance, if the scaled
error exceeds the tolerance the trial does not advance. It returns the predicted retry
size when `predictFactor` is defined, and no size otherwise. -/
theorem EmbeddedPair.trial_retry {s : ℕ} (P : EmbeddedPair s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → E)
    (t : ℝ) (u : E) (h : ℝ) (mode : PredictionMode) (p : ℕ) (tol : ℝ)
    (hpos : 0 < h) (htol : 0 < tol)
    (hbad : tol < mode.scaledError h (P.errorEstimate f t u h)) :
    P.trial f t u h mode p tol =
      .retry ((predictFactor mode p tol (mode.scaledError h (P.errorEstimate f t u h))).map
        (· * h)) := by
  rw [EmbeddedPair.trial, ite_eq_left ⟨hpos, htol⟩]
  let v := P.candidates f t u h
  let err := mode.scaledError h (P.errorEstimate f t u h)
  change (if err ≤ tol then TrialResult.accept (t + h) v.2
    else TrialResult.retry ((predictFactor mode p tol err).map (· * h))) = _
  rw [ite_eq_right hbad.not_ge]

/-- **Bogacki–Shampine 2(3) pair.** The four shared stages have nodes
`0, 1/2, 3/4, 1`. In one-based indexing the nonzero stage-matrix entries are
`a₂₁ = 1/2`, `a₃₂ = 3/4`, `a₄₁ = 2/9`, `a₄₂ = 1/3`, and `a₄₃ = 4/9`.
The lower output uses weights `7/24, 1/4, 1/3, 1/8`; the higher output uses
`2/9, 1/3, 4/9, 0`. -/
noncomputable def bogackiShampine : EmbeddedPair 4 where
  lower :=
    { a := !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 3 / 4, 0, 0; 2 / 9, 1 / 3, 4 / 9, 0]
      b := ![7 / 24, 1 / 4, 1 / 3, 1 / 8]
      lower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all }
  higherWeights := ![2 / 9, 1 / 3, 4 / 9, 0]

/-- **Order conditions for Bogacki–Shampine 2(3).** Its lower weights satisfy the
order-two conditions, and its higher weights satisfy the order-three conditions. -/
theorem bogackiShampine_order_conditions :
    OrderTwo bogackiShampine.lower ∧ OrderThree bogackiShampine.higher := by
  constructor
  · refine ⟨?_, ?_⟩ <;>
      norm_num [OrderOne, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      norm_num [OrderOne, EmbeddedPair.higher, bogackiShampine, ExplicitRK.c, Fin.sum_univ_four]

end MathlibExt.Analysis.ODE.RungeKutta
