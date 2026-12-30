/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Macro.LinearRationalExpectationsSystem
public import Domains.Economics.NewKeynesianPhillipsCurve
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A three-equation New Keynesian system

The two jump coordinates are the output gap and inflation. The policy rule determines the
nominal rate from them. We prove that eliminating this rate gives the linear rational
expectations system with no predetermined variables. The Calvo link is conditional and does
not restrict the primitive slope or the disturbances of the model.
-/

@[expose] public section

open MeasureTheory WantedExt.Economics.LinearRationalExpectationsSystemWanted
open MathlibExt.Economics.NewKeynesianPhillipsCurveWanted

namespace Economics

noncomputable section

local instance instNKMeasurableSpace (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel _

/-- Data of the canonical three-equation New Keynesian model on a filtered probability space.
The discount factor `β` is strictly between zero and one. The inverse intertemporal elasticity
`σ` and Phillips slope `κ` are positive. Inflation and output-gap responses `φπ` and `φx` are
nonnegative. In order, the shocks are the natural real rate, cost pressure and a policy shock.
They form an adapted, integrable process with a common deterministic nonnegative bound on
all conditional expected future Euclidean norms, almost surely for every date and horizon.

For gap `x`, inflation `π` and time-`t` forecasts `Ex`, `Eπ` of their next values, the model
uses `i = φπ π + φx x + ν`, `x = Ex - (i - Eπ - rⁿ) / σ` and `π = β Eπ + κ x + u`.
`ThreeEquationNK.IsSolution` imposes the equations; the data do not assume a solution exists.
`ThreeEquationNK.forwardSolution` uses the same shocks and the matrices `transition` and
`loading` with no predetermined coordinates and jump vector `(x, π)`. The conversion and
conditional Calvo interpretation are proved separately.

Source: [Clarida, Galí and Gertler, *The Science of Monetary Policy: A New Keynesian Perspective*
(NBER Working Paper 7147, (2.1)–(2.2), p. 9, and (7.1), p. 69)][clarida1999science].
Here the demand disturbance is `rⁿ / σ`. The deviation rule with an additive policy shock,
weak response bounds and the uniform shock bound are conventions of this model. -/
structure ThreeEquationNK {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) where
  β : ℝ
  σ : ℝ
  κ : ℝ
  φπ : ℝ
  φx : ℝ
  discount : β ∈ Set.Ioo 0 1
  elasticity : 0 < σ
  slope : 0 < κ
  inflationResponse : 0 ≤ φπ
  gapResponse : 0 ≤ φx
  z : Process Ω 3
  adapted : Adapted ℱ z
  integrable : ∀ t, Integrable (z t) μ
  bounded : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᵐ ω ∂μ, ∀ t j : ℕ, (μ[fun η => ‖z (t + j) η‖ | ℱ t]) ω ≤ M

namespace ThreeEquationNK

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} (m : ThreeEquationNK μ ℱ)

/-- The contemporaneous policy rule, in deviations: inflation response times inflation plus
gap response times the output gap plus the policy shock. The jump vector is `(gap, inflation)`.

Source: [Clarida, Galí and Gertler, *The Science of Monetary Policy: A New Keynesian Perspective*
(NBER Working Paper 7147, (7.1), p. 69)][clarida1999science] for the feedback terms; here the
intercept is removed, both responses may be zero and the policy shock is added. -/
def nominalRate (P : Process Ω 2) (t : ℕ) (ω : Ω) : ℝ :=
  m.φπ * P t ω 1 + m.φx * P t ω 0 + m.z t ω 2

/-- An adapted, datewise integrable pair `(x, π)` solves the model when almost surely at all
dates `x = Ex - σ⁻¹ (i - Eπ - rⁿ)` and `π = β Eπ + κ x + u`. The nominal rate `i` comes
from `nominalRate`; `Ex` and `Eπ` are coordinates of the conditional expectation of the
next pair given current information. Neither initial coordinate is fixed.

Source: [Clarida, Galí and Gertler, *The Science of Monetary Policy: A New Keynesian Perspective*
(NBER Working Paper 7147, (2.1)–(2.2), p. 9)][clarida1999science], with demand shock
`rⁿ / σ` and no autoregressive restriction imposed here. -/
def IsSolution (P : Process Ω 2) : Prop :=
  Adapted ℱ P ∧ (∀ t, Integrable (P t) μ) ∧ ∀ᵐ ω ∂μ, ∀ t : ℕ,
    let e := μ[P (t + 1) | ℱ t] ω
    P t ω 0 = e 0 - m.σ⁻¹ * (m.nominalRate P t ω - e 1 - m.z t ω 0) ∧
    P t ω 1 = m.β * e 1 + m.κ * P t ω 0 + m.z t ω 1

/-- Transition matrix on `(gap, inflation)` after eliminating the policy rate. Its rows are
`(1 + φx/σ + κ/(σβ), (φπ - 1/β)/σ)` and `(-κ/β, 1/β)`, derived here. -/
def transition : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + m.σ⁻¹ * m.φx + m.κ * (m.σ * m.β)⁻¹, m.σ⁻¹ * (m.φπ - m.β⁻¹);
     -m.κ * m.β⁻¹, m.β⁻¹]

/-- Shock loadings on `(natural rate, cost pressure, policy shock)` in the expected gap and
inflation equations. The rows are `(-1/σ, 1/(σβ), 1/σ)` and `(0, -1/β, 0)`, derived here. -/
def loading : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-m.σ⁻¹, (m.σ * m.β)⁻¹, m.σ⁻¹; 0, -m.β⁻¹, 0]

/-- The solution predicate obtained by supplying `transition`, `loading` and the three shocks
to the linear rational expectations system with zero states and two jump variables. -/
def forwardSolution (P : Process Ω 2) : Prop :=
  (linearRationalExpectationsSystem Ω μ ℱ 0 2 3 (by decide) m.transition m.loading m.z
    m.adapted m.integrable (fun t => (m.integrable t).norm) m.bounded 0 measurable_const
    (integrable_zero _ _ _)).val.1 0 P

private theorem eliminate (P : Process Ω 2) (t : ℕ) (ω : Ω) (e : EuclideanSpace ℝ (Fin 2)) :
    (P t ω 0 = e 0 - m.σ⁻¹ * (m.nominalRate P t ω - e 1 - m.z t ω 0) ∧
      P t ω 1 = m.β * e 1 + m.κ * P t ω 0 + m.z t ω 1) ↔
    ⇑e = m.transition.mulVec (P t ω) + m.loading.mulVec (m.z t ω) := by
  have hb := m.discount.1.ne'
  have hs := m.elasticity.ne'
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Fin.isValue, nominalRate, transition, mul_inv_rev, neg_mul, Matrix.cons_mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_mulVec, loading, Fin.sum_univ_three,
    Matrix.cons_val, zero_mul, zero_add, add_zero, Pi.add_apply]
  constructor
  · rintro ⟨hx, hp⟩
    constructor
    · linear_combination (norm := (field_simp; ring)) -hx + (m.σ⁻¹ * m.β⁻¹) * hp
    · linear_combination (norm := (field_simp; ring)) -m.β⁻¹ * hp
  · rintro ⟨hx, hp⟩
    constructor
    · linear_combination (norm := (field_simp; ring)) -hx - m.σ⁻¹ * hp
    · linear_combination (norm := (field_simp; ring)) -m.β * hp

/-- Eliminating the nominal rate gives exactly the forward system: a pair of processes solves
the three equations if and only if it solves the linear rational expectations system with
no predetermined coordinates, jump vector `(x, π)` and matrices `transition` and `loading`.
This equivalence is derived here; it asserts neither existence nor uniqueness. -/
theorem isSolution_iff_forwardSolution (P : Process Ω 2) :
    m.IsSolution P ↔ m.forwardSolution P := by
  change m.IsSolution P ↔ solutionConditions Ω μ ℱ 0 2 3 m.transition m.loading m.z 0 0 P
  have step (ω : Ω) (t : ℕ) := m.eliminate P t ω (μ[P (t + 1) | ℱ t] ω)
  constructor
  · rintro ⟨ha, hi, he⟩
    refine ⟨fun _ => measurable_const, ha, fun _ => integrable_zero _ _ _, hi,
      fun t => ?_, ae_of_all _ fun _ => rfl, ae_of_all _ fun ω t => Subsingleton.elim _ _, ?_⟩
    · simpa using (hi t).norm
    · filter_upwards [he] with ω hω
      intro t
      simpa only [Fin.append_left_nil _ _ (show 0 = 0 from rfl), Nat.zero_add,
        Fin.cast_refl, Function.comp_id] using (step ω t).mp (hω t)
  · rintro ⟨_, ha, _, hi, _, _, _, he⟩
    refine ⟨ha, hi, ?_⟩
    filter_upwards [he] with ω hω
    intro t
    apply (step ω t).mpr
    simpa only [Fin.append_left_nil _ _ (show 0 = 0 from rfl), Nat.zero_add,
      Fin.cast_refl, Function.comp_id] using hω t

/-- Fix `t ≥ 1` and price stickiness `0 < θ < 1`. Write `P = (x, π)` for the output gap
and inflation, `p` for the log price index, `reset` for the log reset price and `mc` for
marginal cost in log deviations. Require `P`, `p`, `reset` and `mc` to be integrable at each
date. For every `s ≤ t`, the values of `p`, `π` and `mc` at `s` are measurable at `t`.
Write `E_s` for conditional expectation given information at `s`. One constant `M` bounds
both `E_t[|mc_{t+j}|]` and `E_t[|π_{t+j}|]` for every `j ≥ 0`.

Assume the following relations for every `s ≥ 1`:
* `π_s = p_s - p_{s-1}`;
* `π_s = (1 - θ)(reset_s - p_{s-1})`;
* `reset_s - p_{s-1} = (1 - βθ) ∑_{j≥0} (βθ)^j E_s[mc_{s+j} + p_{s+j} - p_{s-1}]`.

Set `λ = (1 - θ)(1 - βθ)/θ`. If `λ mc_t = κ x_t + u_t` for cost shock `u_t`, then
`π_t = β E_t[π_{t+1}] + κ x_t + u_t`, the inflation equation of `IsSolution`. All random
identities and bounds hold almost surely. This implication is derived here from
`newKeynesianPhillipsCurve` without assuming a solution.

Source: [Clarida, Galí and Gertler, *The Science of Monetary Policy: A New Keynesian Perspective*
(NBER Working Paper 7147, (2.2), p. 9, and Calvo discussion, p. 11)][clarida1999science]
for the inflation equation and pricing context, not the conditional implication proved here. -/
theorem phillips_of_calvo (P : Process Ω 2) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 1)
    (p reset mc : ℕ → Ω → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hi : ∀ s, Integrable (P s) μ) (hp : ∀ s, Integrable (p s) μ)
    (hr : ∀ s, Integrable (reset s) μ) (hc : ∀ s, Integrable (mc s) μ)
    (ap : ∀ s ≤ t, StronglyMeasurable[ℱ t] (p s))
    (aπ : ∀ s ≤ t, StronglyMeasurable[ℱ t] (fun ω => P s ω 1))
    (ac : ∀ s ≤ t, StronglyMeasurable[ℱ t] (mc s))
    (hπ : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, P s ω 1 = p s ω - p (s - 1) ω)
    (hprice : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, P s ω 1 = (1 - θ) * (reset s ω - p (s - 1) ω))
    (hreset : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, reset s ω - p (s - 1) ω =
      (1 - m.β * θ) * ∑' j : ℕ, (m.β * θ) ^ j *
        μ[fun η => mc (s + j) η + p (s + j) η - p (s - 1) η | ℱ s] ω)
    (M : ℝ) (bc : ∀ j, ∀ᵐ ω ∂μ, μ[fun η => |mc (t + j) η| | ℱ t] ω ≤ M)
    (bπ : ∀ j, ∀ᵐ ω ∂μ, μ[fun η => |P (t + j) η 1| | ℱ t] ω ≤ M)
    (cost : ∀ᵐ ω ∂μ, lambdaPC m.β θ * mc t ω = m.κ * P t ω 0 + m.z t ω 1) :
    ∀ᵐ ω ∂μ, P t ω 1 = m.β * μ[P (t + 1) | ℱ t] ω 1 + m.κ * P t ω 0 + m.z t ω 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have pc := (newKeynesianPhillipsCurve μ ℱ m.β θ m.discount hθ p (fun s ω => P s ω 1)
    reset mc t ht ℱ.le (fun _ _ h => ℱ.mono h) hp (fun s => L.integrable_comp (hi s))
    hr hc ap aπ ac hπ hprice hreset M bc bπ).1
  have ce : ∀ᵐ ω ∂μ, μ[P (t + 1) | ℱ t] ω 1 = μ[fun η => P (t + 1) η 1 | ℱ t] ω :=
    L.comp_condExp_comm (hi (t + 1))
  filter_upwards [pc, cost, ce] with ω h c e
  rw [e, add_assoc, ← c]
  exact h

end ThreeEquationNK
end
end Economics
