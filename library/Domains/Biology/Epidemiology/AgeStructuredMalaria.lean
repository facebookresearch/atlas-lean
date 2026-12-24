/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSEQIR.Model
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The age-structured SIRS–SI malaria model

The human state consists of susceptible, infectious and recovered age densities in `L¹`;
the mosquito state consists of two real counts. The integrated equation represents the
age derivative by an `L¹` derivative of the time-integrated human state, rather than assuming
that its initial age densities have a pointwise derivative or a boundary value.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace Domains.Biology.Epidemiology.AgeStructuredMalaria

/-- Lebesgue measure restricted to the nonnegative age axis. Including age zero does not alter
Lebesgue integrals or `L¹` classes.

Source: Djaoue et al., [arXiv:2603.15201v1, §2.2](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def ageMeasure : Measure ℝ := volume.restrict (Ici 0)

/-- Real integrable age profiles, modulo equality almost everywhere.

Source: Djaoue et al., [arXiv:2603.15201v1, §2.2](https://arxiv.org/abs/2603.15201v1). -/
noncomputable abbrev Density := Lp ℝ 1 ageMeasure

/-- The human coordinates `(s,i,r)` and mosquito coordinates `(S,I)` of the physical state.
The product sup norm has the same topology as the sum norm on this finite product.

Source: Djaoue et al., [arXiv:2603.15201v1, §§2.2 and 2.4](https://arxiv.org/abs/2603.15201v1).

The finite-vector indexing and equivalent product norm are conventions of this formalization. -/
noncomputable abbrev State := (Fin 3 → Density) × (Fin 2 → ℝ)

/-- The scalar recruitment and vector mortality rates, and six nonnegative age-dependent
rates represented by functions. The boundedness and measurability conditions are separate.

Source: Djaoue et al., [arXiv:2603.15201v1, §§1 and 2.1, Eqs. (1)–(3)](https://arxiv.org/abs/2603.15201v1).

Using nonnegative representatives of the six almost-everywhere nonnegative coefficients is a
convention of this formalization. Their values outside the age domain do not enter the model. -/
structure Rates where
  /-- Human recruitment into the susceptible class at age zero. -/
  Λh : ℝ
  /-- Mosquito recruitment into the susceptible class. -/
  Λv : ℝ
  /-- Mosquito natural mortality. -/
  μv : ℝ
  /-- Mosquito-to-human transmission coefficient by human age. -/
  βv : ℝ → ℝ≥0
  /-- Human-to-mosquito transmission coefficient by human age. -/
  βh : ℝ → ℝ≥0
  /-- Natural human mortality by age. -/
  μh : ℝ → ℝ≥0
  /-- Parasite-induced human mortality by age. -/
  δ : ℝ → ℝ≥0
  /-- Human recovery rate by age. -/
  r₁ : ℝ → ℝ≥0
  /-- Human immunity-loss rate by age. -/
  r₂ : ℝ → ℝ≥0

private noncomputable def liftDensity (f : ℝ → ℝ) : Density := by
  classical
  exact if h : MemLp f 1 ageMeasure then h.toLp f else 0

namespace Rates

/-- For a common bound `μ₀ > 0`, the natural human mortality is at least `μ₀` almost
 everywhere and vector mortality is at least `μ₀`. Both recruitment rates and vector mortality
are positive; each of the six nonnegative age-dependent rates is in `L∞`.

Source: Djaoue et al., [arXiv:2603.15201v1, §2.1, Assumption 1](https://arxiv.org/abs/2603.15201v1). -/
structure Admissible (p : Rates) (μ₀ : ℝ) : Prop where
  /-- The common mortality lower bound is positive. -/
  lower_pos : 0 < μ₀
  /-- Natural human mortality has the lower bound almost everywhere. -/
  human_lower : ∀ᵐ a ∂ageMeasure, μ₀ ≤ (p.μh a : ℝ)
  /-- Natural mosquito mortality has the same lower bound. -/
  vector_lower : μ₀ ≤ p.μv
  /-- Human recruitment is positive. -/
  human_recruitment_pos : 0 < p.Λh
  /-- Mosquito recruitment is positive. -/
  vector_recruitment_pos : 0 < p.Λv
  /-- Mosquito mortality is positive. -/
  vector_mortality_pos : 0 < p.μv
  /-- Mosquito-to-human transmission is in `L∞`. -/
  mosquitoTransmission_memLp : MemLp (fun a => (p.βv a : ℝ)) ⊤ ageMeasure
  /-- Human-to-mosquito transmission is in `L∞`. -/
  humanTransmission_memLp : MemLp (fun a => (p.βh a : ℝ)) ⊤ ageMeasure
  /-- Natural human mortality is in `L∞`. -/
  humanMortality_memLp : MemLp (fun a => (p.μh a : ℝ)) ⊤ ageMeasure
  /-- Parasite-induced mortality is in `L∞`. -/
  parasiteMortality_memLp : MemLp (fun a => (p.δ a : ℝ)) ⊤ ageMeasure
  /-- Recovery is in `L∞`. -/
  recovery_memLp : MemLp (fun a => (p.r₁ a : ℝ)) ⊤ ageMeasure
  /-- Immunity loss is in `L∞`. -/
  waning_memLp : MemLp (fun a => (p.r₂ a : ℝ)) ⊤ ageMeasure

/-- The two transmission coefficients yield a strictly positive integral when weighted
by the common exponential mortality bound.

Source: Djaoue et al., [arXiv:2603.15201v1, §3.1, Assumption 2](https://arxiv.org/abs/2603.15201v1). -/
def PositiveTransmission (p : Rates) (μ₀ : ℝ) : Prop :=
  0 < ∫ s, (∫ a, (p.βh (a + s) : ℝ) * p.βv a * Real.exp (-(μ₀ * (a + s)))
    ∂ageMeasure) ∂ageMeasure

/-- The nonnegative-axis susceptible density at the parasite-free state is
`Λh exp(−∫₀ᵃ μh)`. The defining interval integral is totalized by Mathlib.

Source: Djaoue et al., [arXiv:2603.15201v1, §3, opening paragraph](https://arxiv.org/abs/2603.15201v1).

The implementation reuses the age-structured SEQIR exponential profile with multiplier one. -/
noncomputable def parasiteFreeHuman (p : Rates) (a : ℝ) : ℝ :=
  p.Λh * AgeStructuredSEQIR.susceptibleProfile (fun u => (p.μh u : ℝ)) 1 a

/-- The parasite-free human susceptible profile evaluates to the recruitment rate times the
natural survival factor, with the same totalized interval integral as the definition.

Source: Djaoue et al., [arXiv:2603.15201v1, §3, opening paragraph](https://arxiv.org/abs/2603.15201v1). -/
theorem parasiteFreeHuman_eq (p : Rates) (a : ℝ) :
    p.parasiteFreeHuman a = p.Λh * Real.exp (-∫ u in 0..a, (p.μh u : ℝ)) := by
  rw [parasiteFreeHuman, AgeStructuredSEQIR.susceptibleProfile_eq, one_mul]

/-- The parasite-free susceptible mosquito count is `Λv / μv`, with division totalized to zero
at zero mortality.

Source: Djaoue et al., [arXiv:2603.15201v1, §3, opening paragraph](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def parasiteFreeMosquito (p : Rates) : ℝ := p.Λv / p.μv

/-- The parasite-free state has human profiles `(s⁰,0,0)` and mosquito counts `(S⁰,0)`.
The first profile is taken as an `L¹` class, or set to zero if the profile is not integrable.

Source: Djaoue et al., [arXiv:2603.15201v1, §3, opening paragraph](https://arxiv.org/abs/2603.15201v1).

Outside the paper's integrable setting, the zero fallback is a convention of this formalization. -/
noncomputable def parasiteFreeState (p : Rates) : State :=
  (![liftDensity p.parasiteFreeHuman, 0, 0], ![p.parasiteFreeMosquito, 0])

/-- Incidence pressure on susceptible mosquitoes: the age integral of the human-to-mosquito
coefficient times the human infectious density.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (3)](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def vectorForce (p : Rates) (x : State) : ℝ :=
  ∫ a, (p.βh a : ℝ) * (x.1 1) a ∂ageMeasure

/-- The right-hand side of the three human equations after moving age transport to the left.
Each integrable reaction is taken as an `L¹` class. An unsupported nonintegrable reaction
is totalized to zero.

Source: Djaoue et al., [arXiv:2603.15201v1, Eqs. (1) and (3)](https://arxiv.org/abs/2603.15201v1).

The zero fallback is a convention for rates outside the source's `L∞` setting. -/
noncomputable def humanReaction (p : Rates) (x : State) (k : Fin 3) : Density :=
  liftDensity fun a =>
    let inf := (p.βv a : ℝ) * x.2 1 * (x.1 0) a
    ![-inf - (p.μh a : ℝ) * (x.1 0) a + (p.r₂ a : ℝ) * (x.1 2) a,
      inf - ((p.μh a : ℝ) + p.δ a + p.r₁ a) * (x.1 1) a,
      (p.r₁ a : ℝ) * (x.1 1) a - ((p.r₂ a : ℝ) + p.μh a) * (x.1 2) a] k

/-- The right-hand side of the two mosquito equations, in `(S,I)` order.

Source: Djaoue et al., [arXiv:2603.15201v1, Eqs. (1) and (3)](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def vectorReaction (p : Rates) (x : State) : Fin 2 → ℝ :=
  let inf := p.vectorForce x * x.2 0
  ![p.Λv - inf - p.μv * x.2 0, inf - p.μv * x.2 1]

/-- Definitional expansion of the mosquito reaction, in `(S,I)` order.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (1)](https://arxiv.org/abs/2603.15201v1). -/
theorem vectorReaction_eq (p : Rates) (x : State) : p.vectorReaction x =
    ![p.Λv - p.vectorForce x * x.2 0 - p.μv * x.2 0,
      p.vectorForce x * x.2 0 - p.μv * x.2 1] := by
  rw [vectorReaction]

/-- If the human infectious age density is zero as an `L¹` class, the force on mosquitoes is
zero. Derived here by almost-everywhere equality of the integrand to zero.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (3)](https://arxiv.org/abs/2603.15201v1), for the force. -/
theorem vectorForce_eq_zero_of_infectious_eq_zero (p : Rates) (x : State) (h : x.1 1 = 0) :
    p.vectorForce x = 0 := by
  have hz : (x.1 1 : ℝ → ℝ) =ᵐ[ageMeasure] 0 := by
    rw [h]
    exact Lp.coeFn_zero ℝ 1 ageMeasure
  calc
    p.vectorForce x = ∫ a, (0 : ℝ) ∂ageMeasure := by
      unfold vectorForce
      apply integral_congr_ae
      filter_upwards [hz] with a ha
      change (x.1 1) a = 0 at ha
      rw [ha, mul_zero]
    _ = 0 := by simp

/-- A continuous forward solution in the integrated sense. At time `t` the time-integrated
human profiles are absolutely continuous in age, represented by an `L¹` age derivative `d`
and the boundary values `t · (Λh,0,0)`. The change in the human profiles is `−d` plus the
integrated reaction; the mosquito counts change by their integrated reaction. In particular
this does not require pointwise derivatives or boundary traces of the initial `L¹` state.

Source: Djaoue et al., [arXiv:2603.15201v1, §2.3, Proposition 3 and Eqs. (1)–(7)](https://arxiv.org/abs/2603.15201v1).

The primitive representation of the integrated age derivative is this formalization's
expression of the source's `W¹,¹` domain and its boundary equation. -/
def IsMildSolution (p : Rates) (x : State) (u : ℝ≥0 → State) : Prop :=
  Continuous u ∧ u 0 = x ∧ ∀ t : ℝ≥0,
    (∃ d : Fin 3 → Density, ∀ k,
      (fun a => (∫ s in 0..(t : ℝ), (u (Real.toNNReal s)).1 k : Density) a)
        =ᵐ[ageMeasure] (fun a => (t : ℝ) * (![p.Λh, 0, 0] : Fin 3 → ℝ) k +
          ∫ b in 0..a, d k b) ∧
      IntervalIntegrable (fun s => p.humanReaction (u (Real.toNNReal s)) k) volume 0 t ∧
      (u t).1 k = x.1 k - d k + ∫ s in 0..(t : ℝ), p.humanReaction (u (Real.toNNReal s)) k) ∧
    ∀ j,
      IntervalIntegrable (fun s => p.vectorReaction (u (Real.toNNReal s)) j) volume 0 t ∧
      (u t).2 j = x.2 j + ∫ s in 0..(t : ℝ), p.vectorReaction (u (Real.toNNReal s)) j

/-- On nonnegative states, the map is a continuous semiflow and its trajectories are the
unique nonnegative mild solutions. Its values on other initial states are not constrained.
The initial condition and hence the time-zero law are included in `IsMildSolution`.

Source: Djaoue et al., [arXiv:2603.15201v1, §2.4, Theorem 1](https://arxiv.org/abs/2603.15201v1). -/
def IsSolutionSemiflow (p : Rates) (Φ : ℝ≥0 → State → State) : Prop :=
  ContinuousOn (Function.uncurry Φ) (univ ×ˢ Ici (0 : State)) ∧
    (∀ s t x, 0 ≤ x → Φ (s + t) x = Φ s (Φ t x)) ∧
    ∀ x, 0 ≤ x → (∀ t, 0 ≤ Φ t x) ∧ p.IsMildSolution x (fun t => Φ t x) ∧
      ∀ u, (∀ t, 0 ≤ u t) → p.IsMildSolution x u → u = fun t => Φ t x

/-- The infection-survival age integral in Eq. (15) before multiplication by `S⁰/μv`.
The outer integral is over elapsed time since infection; the inner integral is over human
age at infection. Both are Lebesgue integrals on the nonnegative axis.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15)](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def humanLoopIntegral (p : Rates) : ℝ :=
  ∫ s, (∫ a, (p.βh (a + s) : ℝ) * p.βv a * p.parasiteFreeHuman a *
    Real.exp (-∫ u in a..(a + s), ((p.μh u : ℝ) + p.r₁ u + p.δ u)) ∂ageMeasure) ∂ageMeasure

/-- The radicand of Eq. (15) is the human-loop integral times `S⁰/μv`.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15)](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def cycleGain (p : Rates) : ℝ :=
  (p.parasiteFreeMosquito / p.μv) * p.humanLoopIntegral

/-- The paper's basic reproduction number, the square root of the two-host cycle gain.
Mathlib's real square root is zero on negative arguments.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15) and Theorem 2](https://arxiv.org/abs/2603.15201v1). -/
noncomputable def R0 (p : Rates) : ℝ := Real.sqrt p.cycleGain

/-- If recruitment is nonnegative, the cycle gain in Eq. (15) is nonnegative. Derived here
from the nonnegative integrand and the nonnegative prefactor `Λv/μv²`.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15)](https://arxiv.org/abs/2603.15201v1), for the formula. -/
theorem cycleGain_nonneg {p : Rates} (hh : 0 ≤ p.Λh) (hv : 0 ≤ p.Λv) : 0 ≤ p.cycleGain := by
  have hi : 0 ≤ p.humanLoopIntegral := by
    unfold humanLoopIntegral
    apply integral_nonneg fun s => integral_nonneg fun a => ?_
    rw [parasiteFreeHuman_eq]
    positivity
  have hdiv : 0 ≤ p.parasiteFreeMosquito / p.μv := by
    simp only [parasiteFreeMosquito, div_eq_mul_inv, mul_assoc]
    exact mul_nonneg hv (mul_self_nonneg _)
  exact mul_nonneg hdiv hi

/-- At nonnegative recruitment rates, the square of the reproduction number is the cycle gain.
This algebraic identity is derived here.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15)](https://arxiv.org/abs/2603.15201v1), for the formula. -/
theorem R0_sq {p : Rates} (hh : 0 ≤ p.Λh) (hv : 0 ≤ p.Λv) : p.R0 ^ 2 = p.cycleGain :=
  Real.sq_sqrt (cycleGain_nonneg hh hv)

/-- The closed threshold `R₀ ≤ 1` is equivalent to `cycleGain ≤ 1`, including equality;
this algebraic equivalence is derived here for all real scalar parameter values.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15) and Theorem 5](https://arxiv.org/abs/2603.15201v1). -/
theorem R0_le_one_iff (p : Rates) : p.R0 ≤ 1 ↔ p.cycleGain ≤ 1 := by
  rw [R0, Real.sqrt_le_iff]
  simp

/-- The strict threshold `R₀ < 1` is equivalent to `cycleGain < 1`. This is derived here
from the corresponding strict inequality for the real square root.

Source: Djaoue et al., [arXiv:2603.15201v1, Eq. (15) and Proposition 4](https://arxiv.org/abs/2603.15201v1). -/
theorem R0_lt_one_iff (p : Rates) : p.R0 < 1 ↔ p.cycleGain < 1 := by
  rw [R0, Real.sqrt_lt' zero_lt_one, one_pow]

open Matrix MathlibExt.Biology.Epidemiology in
/-- The finite two-channel next-generation calculation reproduces `R₀` for nonnegative
recruitment rates. Its two off-diagonal blocks are `1/μv` and the human-loop integral times
`S⁰`; the transition matrix is the identity because these are lifetime production quantities.
This finite calculation does not identify the matrix with the full operator on `L¹ × ℝ`.

Source: Djaoue et al., [arXiv:2603.15201v1, §3.1](https://arxiv.org/abs/2603.15201v1), for the two
blocks in the age-structured operator and the formula for `R₀`.

The finite matrix calculation is derived here from the off-diagonal spectral-radius identity. -/
theorem R0_eq_nextGenerationMatrix {p : Rates} (hh : 0 ≤ p.Λh) (hv : 0 ≤ p.Λv) :
    p.R0 = NextGenerationMatrix.R0
      (fromBlocks 0 (p.μv⁻¹ • (1 : Matrix Unit Unit ℝ))
        ((p.parasiteFreeMosquito * p.humanLoopIntegral) • (1 : Matrix Unit Unit ℝ)) 0) 1 := by
  let A : Matrix Unit Unit ℝ := p.μv⁻¹ • 1
  let B : Matrix Unit Unit ℝ := (p.parasiteFreeMosquito * p.humanLoopIntegral) • 1
  have hAB : A * B = p.cycleGain • 1 := by
    dsimp only [A, B]
    rw [smul_mul_smul, Matrix.mul_one]
    congr 1
    rw [cycleGain, div_eq_mul_inv]
    ring
  have hscalar := NextGenerationMatrix.R0_smul_one_of_nonneg (ι := Unit) (γ := 1)
    (cycleGain_nonneg hh hv) zero_lt_one
  have hsq : (NextGenerationMatrix.R0 (fromBlocks 0 A B 0) 1) ^ 2 = p.cycleGain := by
    unfold NextGenerationMatrix.R0
    rw [inv_one, Matrix.mul_one, ← ENNReal.toReal_pow, fromBlocks_map,
      Matrix.map_zero _ (map_zero _), spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq,
      ← Matrix.map_mul, hAB]
    unfold NextGenerationMatrix.R0 at hscalar
    simpa only [one_smul, inv_one, Matrix.mul_one, div_one] using hscalar
  have hr : 0 ≤ NextGenerationMatrix.R0 (fromBlocks 0 A B 0) 1 := ENNReal.toReal_nonneg
  change p.R0 = NextGenerationMatrix.R0 (fromBlocks 0 A B 0) 1
  rw [R0, ← hsq, Real.sqrt_sq hr]

/-- A fixed state in a trajectory that converges to the parasite-free state equals that state.
Derived here by uniqueness of limits; this is the no-other-equilibrium consequence of global
attraction, not an independent hypothesis on the semiflow.

Source: Djaoue et al., [arXiv:2603.15201v1, Theorem 3](https://arxiv.org/abs/2603.15201v1), for the
convergence premise. -/
theorem fixedState_eq_of_tendsto_parasiteFree (p : Rates) (Φ : ℝ≥0 → State → State) (x : State)
    (hx : ∀ t, Φ t x = x) (h : Tendsto (fun t => Φ t x) atTop (𝓝 p.parasiteFreeState)) :
    x = p.parasiteFreeState := by
  have ht : Tendsto (fun _ : ℝ≥0 => x) atTop (𝓝 p.parasiteFreeState) := by
    simpa only [hx] using h
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Rates

end Domains.Biology.Epidemiology.AgeStructuredMalaria
