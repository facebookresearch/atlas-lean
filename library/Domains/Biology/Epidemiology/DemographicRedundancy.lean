/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Demographic redundancy for fractional SIR dynamics

First compute the derivative of each fraction for an arbitrary compartment field. The
projection law and the mass-action example then only require algebra. For the master model,
collect the terms in the derivative into three shifted rates, and construct representatives
by varying the infected death rate while keeping those shifted rates fixed.
-/

@[expose] public section

namespace WantedExt.Biology.DemographicRedundancyWanted

/-- Compartment abundances or fractions indexed by `Fin n`. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- Total abundance. -/
noncomputable def population {n : ℕ} (Y : State n) : ℝ := ∑ i, Y i

/-- Nonnegative abundances with strictly positive total population. -/
def PopulationState {n : ℕ} (Y : State n) : Prop :=
  (∀ i, 0 ≤ Y i) ∧ 0 < population Y

/-- Population fractions; normalization is used only at positive total population. -/
noncomputable def fractions {n : ℕ} (Y : State n) : State n :=
  fun i => Y i / population Y

/-- Nill's tensor (Section 2, Lemma 1):
`Q^i_{jk}(ν) = (δ_ij * (ν k - ν j) + δ_ik * (ν j - ν k)) / 2` with Kronecker deltas `δ_ij`; it is
symmetric in `j, k`. -/
noncomputable def correctionTensor {n : ℕ} (ν : State n) (i j k : Fin n) : ℝ :=
  ((if i = j then ν k - ν j else 0) + (if i = k then ν j - ν k else 0)) / 2

/-- `Q_i(Y) = ∑ j, ∑ k, Q^i_{jk}(ν) * Y j * Y k`, which equals
`Y i * (∑ k, ν k * Y k - ν i * ∑ k, Y k)` (Nill, Lemma 1). -/
noncomputable def correction {n : ℕ} (ν Y : State n) : State n :=
  fun i => ∑ j, ∑ k, correctionTensor ν i j k * Y j * Y k

/-- `F i = V(Y) i - ν i * Y i - Q_i(Y) / N(Y)` with `N(Y) = ∑ k, Y k`; when
`∑ i, V(Y) i = ∑ i, ν i * Y i`, this is `V - (N'/N) • Y`, the projection of `V` onto the leaves of
constant population (Nill, Section 2, eq. (2)). -/
noncomputable def projectedField {n : ℕ} (ν : State n) (V : State n → State n)
    (Y : State n) : State n :=
  fun i => V Y i - ν i * Y i - correction ν Y i / population Y

/-- Velocity of population fractions computed by differentiating `Y_i / N`. -/
noncomputable def normalizedVelocity {n : ℕ} (V : State n → State n)
    (Y : State n) : State n :=
  fun i => (V Y i - Y i * population (V Y) / population Y) / population Y

/-- For all `n`, `ν : ℝⁿ` and `V : ℝⁿ → ℝⁿ` with `∑ i, V(Y) i = ∑ i, ν i * Y i` at every `Y ≥ 0`
with `N(Y) = ∑ i, Y i > 0`: at each such `Y`, `(∑ j, ν j * Y j) / N * Y i = ν i * Y i + Q_i(Y) / N`,
the projected field `F` has `∑ i, F i = 0`, and the fraction velocity equals `F(Y) / N`; along any
curve with `Y' = V(Y)` at a time where `Y ≥ 0` and `N > 0`, `(Y i / N)' = F_i(Y) / N`; and if
`V(c • Y) = c • V(Y)` for all `c > 0` on that cone, then `F(c • Y) = c • F(Y)`, the fraction
velocity equals `F(Y / N)`, and `(Y i / N)' = F_i(Y / N)`. -/
def ProjectionLaw : Prop :=
  ∀ (n : ℕ) (ν : State n) (V : State n → State n),
    (∀ Y, PopulationState Y → population (V Y) = ∑ i, ν i * Y i) →
    (∀ Y, PopulationState Y →
      (∀ i, (∑ j, ν j * Y j) / population Y * Y i =
        ν i * Y i + correction ν Y i / population Y) ∧
      population (projectedField ν V Y) = 0 ∧
      normalizedVelocity V Y = fun i => projectedField ν V Y i / population Y) ∧
    (∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
      ∀ i, HasDerivAt (fun s => fractions (Y s) i)
        (projectedField ν V (Y t) i / population (Y t)) t) ∧
    ((∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        V (fun i => c * Y i) = fun i => c * V Y i) →
      (∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        projectedField ν V (fun i => c * Y i) =
          fun i => c * projectedField ν V Y i) ∧
      (∀ Y, PopulationState Y → normalizedVelocity V Y =
        projectedField ν V (fractions Y)) ∧
      ∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
        (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
        ∀ i, HasDerivAt (fun s => fractions (Y s) i)
          (projectedField ν V (fractions (Y t)) i) t)

/-- Two-compartment mass-action incidence without births or deaths. -/
noncomputable def massAction (β : ℝ) (Y : State 2) : State 2 :=
  ![-β * Y 0 * Y 1, β * Y 0 * Y 1]

/-- The statement that, for `V = massAction β`: every solution of `Y' = V(Y)` on all of `ℝ` keeps
`N = Y 0 + Y 1` constant; and at a time with `β ≠ 0`, `Y ≥ 0`, `N > 0`, `N ≠ 1` and `Y 0 * Y 1 ≠ 0`,
the projected field with `ν = 0` equals `V`, `(Y 0 / N)' = -β * N * y 0 * y 1` for `y = Y / N`, and
this differs from `V(y) 0 = -β * y 0 * y 1`. -/
def MassActionLaw : Prop :=
  (∀ (β : ℝ) (Y : ℝ → State 2),
    (∀ t i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)) ∧
  ∀ (β : ℝ) (Y : ℝ → State 2) (t : ℝ),
    β ≠ 0 → PopulationState (Y t) → population (Y t) ≠ 1 → Y t 0 * Y t 1 ≠ 0 →
    (∀ i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    projectedField 0 (massAction β) (Y t) = massAction β (Y t) ∧
    HasDerivAt (fun s => fractions (Y s) 0)
      (-β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1) t ∧
    -β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1 ≠
      massAction β (fractions (Y t)) 0

/-! ## Projection and the homogeneity hypothesis -/

section

variable {n : ℕ} {Y : ℝ → State n} {t : ℝ} {V : State n → State n}

private lemma hasDerivAt_population (h : ∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) :
    HasDerivAt (fun s => population (Y s)) (population (V (Y t))) t :=
  HasDerivAt.fun_sum (A := fun i s => Y s i) (fun i _ => h i)

private lemma hasDerivAt_fractions (hY : PopulationState (Y t))
    (h : ∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) (i : Fin n) :
    HasDerivAt (fun s => fractions (Y s) i) (normalizedVelocity V (Y t) i) t := by
  unfold fractions
  convert (h i).fun_div (hasDerivAt_population h) hY.2.ne' using 1
  unfold normalizedVelocity
  field_simp [hY.2.ne']

private lemma population_constant (hV : ∀ X, population (V X) = 0)
    (h : ∀ t i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) (t : ℝ) :
    population (Y t) = population (Y 0) := by
  apply is_const_of_deriv_eq_zero (f := fun s => population (Y s))
  · exact fun s => (hasDerivAt_population (h s)).differentiableAt
  · exact fun s => (hasDerivAt_population (h s)).deriv.trans (hV _)

-- The two Kronecker terms differ only by interchanging the summation indices.
private lemma correction_eq (ν X : State n) (i : Fin n) :
    correction ν X i = X i * ((∑ k, ν k * X k) - ν i * population X) := by
  let f (j k : Fin n) := (if i = j then ν k - ν j else 0) * X k * X j
  have h (j k) : correctionTensor ν i j k * X j * X k = (f j k + f k j) / 2 := by
    unfold correctionTensor f
    ring
  simp only [correction, h, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [show (∑ j, ∑ k, f k j) = ∑ j, ∑ k, f j k from Finset.sum_comm]
  simp [f, ite_mul, Finset.sum_ite_irrel, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, population]
  ring

end

private lemma projection_law : ProjectionLaw := by
  intro n ν V hV
  have proj (Y : State n) (hY : PopulationState Y) :
      projectedField ν V Y = fun i => V Y i - Y i * population (V Y) / population Y := by
    funext i
    rw [projectedField, correction_eq, hV Y hY]
    field_simp [hY.2.ne']
    ring
  have vel (Y : State n) (hY : PopulationState Y) :
      normalizedVelocity V Y = fun i => projectedField ν V Y i / population Y := by
    rw [proj Y hY]
    rfl
  refine ⟨fun Y hY => ⟨?_, ?_, vel Y hY⟩, ?_, ?_⟩
  · intro i
    rw [correction_eq]
    field_simp [hY.2.ne']
    ring
  · rw [proj Y hY]
    change (∑ i, (V Y i - Y i * population (V Y) / population Y)) = 0
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    change population (V Y) - population Y * population (V Y) / population Y = 0
    rw [mul_div_cancel_left₀ _ hY.2.ne', sub_self]
  · intro Y t hY h i
    simpa only [vel _ hY] using hasDerivAt_fractions hY h i
  intro hom
  have scale (c : ℝ) (hc : 0 < c) (Y : State n) (hY : PopulationState Y) :
      projectedField ν V (fun i => c * Y i) = fun i => c * projectedField ν V Y i := by
    have total (X : State n) : population (fun i => c * X i) = c * population X :=
      (Finset.mul_sum ..).symm
    have hs : PopulationState (fun i => c * Y i) :=
      ⟨fun i => mul_nonneg hc.le (hY.1 i), by rw [total]; exact mul_pos hc hY.2⟩
    rw [proj _ hs, proj Y hY, hom c hc Y hY, total, total]
    funext i
    field_simp [hc.ne', hY.2.ne']
  have unit (Y : State n) (hY : PopulationState Y) :
      normalizedVelocity V Y = projectedField ν V (fractions Y) := by
    have hf : fractions Y = fun i => (population Y)⁻¹ * Y i := by
      funext i
      exact div_eq_inv_mul ..
    rw [vel Y hY, hf, scale _ (inv_pos.mpr hY.2) Y hY]
    funext i
    exact div_eq_inv_mul ..
  refine ⟨scale, unit, ?_⟩
  intro Y t hY h i
  rw [← unit _ hY]
  exact hasDerivAt_fractions hY h i

private lemma mass_action_law : MassActionLaw := by
  have total (β : ℝ) (X : State 2) : population (massAction β X) = 0 := by
    simp [population, Fin.sum_univ_two, massAction]
  refine ⟨fun β _ h => population_constant (total β) h, ?_⟩
  intro β Y t hβ hY hN hprod h
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [projectedField, correction_eq]
  · convert hasDerivAt_fractions hY h 0 using 1
    rw [normalizedVelocity, total]
    simp only [fractions, massAction, Matrix.cons_val_zero]
    field_simp [hY.2.ne']
    ring
  · have hxy : -β * fractions (Y t) 0 * fractions (Y t) 1 ≠ 0 := by
      rw [mul_assoc, fractions, fractions, div_mul_div_comm]
      exact mul_ne_zero (neg_ne_zero.mpr hβ) (div_ne_zero hprod (mul_ne_zero hY.2.ne' hY.2.ne'))
    intro heq
    apply hN
    apply mul_right_cancel₀ hxy
    rw [one_mul]
    exact (show _ = -β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1 by
      ring).trans heq

/-! ## The master model -/

/-- Parameters of Nill's master model. Susceptibles have indices `0,1`, infecteds index `2`.
`α, β, γ` are switching, transmission, recovery; `δ, μ` are birth and death rates;
`q` allocates susceptible births and `pI` is the infected-birth fraction. -/
structure Params where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ
  δ : State 3
  μ : State 3
  q : Fin 2 → ℝ
  pI : ℝ

/-- Nonnegative rates and birth-allocation probabilities. Shifted transmission is unrestricted. -/
def Params.Admissible (p : Params) : Prop :=
  (∀ i, 0 ≤ p.α i ∧ 0 ≤ p.β i ∧ 0 ≤ p.γ i ∧ 0 ≤ p.q i) ∧
  (∀ i, 0 ≤ p.δ i ∧ 0 ≤ p.μ i) ∧ p.q 0 + p.q 1 = 1 ∧ 0 ≤ p.pI ∧ p.pI ≤ 1

/-- Net per-capita demographic growth. -/
noncomputable def Params.netGrowth (p : Params) : State 3 := fun i => p.δ i - p.μ i

/-- `netGrowth 0 - netGrowth 2 = (δ 0 - μ 0) - (δ 2 - μ 2)`, Nill's `Δν_I` (Proposition 1); it is
the excess mortality `μ 2 - μ 0` of infecteds when `δ 0 = δ 2`. -/
noncomputable def Params.excessMortality (p : Params) : ℝ := p.netGrowth 0 - p.netGrowth 2

/-- Nill's master model (Section 3, eqs (7)–(9)): for `N = Y 0 + Y 1 + Y 2 > 0` and
`B = δ 0 * Y 0 + δ 1 * Y 1 + (1 - pI) * δ 2 * Y 2`,
`Y 0' = q 0 * B - (μ 0 + α 0 + β 0 * Y 2 / N) * Y 0 + α 1 * Y 1 + γ 0 * Y 2`,
`Y 1' = q 1 * B - (μ 1 + α 1 + β 1 * Y 2 / N) * Y 1 + α 0 * Y 0 + γ 1 * Y 2`,
`Y 2' = (β 0 * Y 0 / N + β 1 * Y 1 / N - γ 0 - γ 1 - μ 2 + pI * δ 2) * Y 2`. -/
noncomputable def Params.field (p : Params) (Y : State 3) : State 3 :=
  let B := p.δ 0 * Y 0 + p.δ 1 * Y 1 + (1 - p.pI) * p.δ 2 * Y 2
  ![p.q 0 * B - p.μ 0 * Y 0 - p.α 0 * Y 0 + p.α 1 * Y 1 + p.γ 0 * Y 2
      - p.β 0 * Y 0 * Y 2 / population Y,
    p.q 1 * B - p.μ 1 * Y 1 + p.α 0 * Y 0 - p.α 1 * Y 1 + p.γ 1 * Y 2
      - p.β 1 * Y 1 * Y 2 / population Y,
    (p.β 0 * Y 0 + p.β 1 * Y 1) * Y 2 / population Y
      - (p.γ 0 + p.γ 1) * Y 2 + (p.pI * p.δ 2 - p.μ 2) * Y 2]

/-- Parameters remaining after demographic rates are absorbed. -/
structure ReducedParams where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ

/-- `α~ = (α 0 + q 1 * δ 0, α 1 + q 0 * δ 1)`, `β~ i = β i + netGrowth 2 - netGrowth 0`,
`γ~ i = γ i + q i * (1 - pI) * δ 2`: Nill's eq. (12) with the first susceptible class's net growth
in both transmission shifts, so equal to eq. (12) when `netGrowth 0 = netGrowth 1`. -/
noncomputable def Params.shifted (p : Params) : ReducedParams :=
  { α := ![p.α 0 + p.q 1 * p.δ 0, p.α 1 + p.q 0 * p.δ 1]
    β := fun i => p.β i + p.netGrowth 2 - p.netGrowth 0
    γ := fun i => p.γ i + p.q i * (1 - p.pI) * p.δ 2 }

/-- Nill's normalized system (14), for real coefficients of either sign:
`x 0' = -α 0 * x 0 + α 1 * x 1 + γ 0 * x 2 - β 0 * x 0 * x 2`,
`x 1' = α 0 * x 0 - α 1 * x 1 + γ 1 * x 2 - β 1 * x 1 * x 2`,
`x 2' = (β 0 * x 0 + β 1 * x 1 - γ 0 - γ 1) * x 2`. -/
noncomputable def ReducedParams.field (a : ReducedParams) (x : State 3) : State 3 :=
  ![-a.α 0 * x 0 + a.α 1 * x 1 + a.γ 0 * x 2 - a.β 0 * x 0 * x 2,
    a.α 0 * x 0 - a.α 1 * x 1 + a.γ 1 * x 2 - a.β 1 * x 1 * x 2,
    (a.β 0 * x 0 + a.β 1 * x 1) * x 2 - (a.γ 0 + a.γ 1) * x 2]

/-- The population-fraction simplex, including its boundary. -/
def Simplex (x : State 3) : Prop := (∀ i, 0 ≤ x i) ∧ population x = 1

/-- A simplex-valued fraction curve solving the normalized master model on a time set. -/
def IsFractionSolution (p : Params) (J : Set ℝ) (x : ℝ → State 3) : Prop :=
  ∀ t ∈ J, Simplex (x t) ∧
    ∀ i, HasDerivAt (fun s => x s i) (normalizedVelocity p.field (x t) i) t

/-- Identity isomorphism of fractional dynamics: equal simplex fields and equal solution sets.
No equivalence of abundance trajectories is asserted. -/
def EquivalentFractionalDynamics (p r : Params) : Prop :=
  (∀ x, Simplex x → normalizedVelocity p.field x = normalizedVelocity r.field x) ∧
  ∀ (J : Set ℝ) (x : ℝ → State 3), IsFractionSolution p J x ↔ IsFractionSolution r J x

/-- Population is constant along every abundance solution defined on the whole real line. -/
def ConstantPopulation (p : Params) : Prop :=
  ∀ (Y : ℝ → State 3),
    (∀ t i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)

/-- `r` represents `p` as an SI(R)S model with infected excess mortality `d`: `r` is admissible, has
no births (`δ = 0`) and deaths only among infecteds at rate `d` (`μ = (0, 0, d)`), switching and
recovery rates `p.shifted.α` and `p.shifted.γ`, transmissions `(β 0 - β 1, 0)` of `p`, equal
susceptible net growth, excess mortality `d`, the same shifted coefficients and the same fractional
dynamics as `p` (`EquivalentFractionalDynamics p r`), and `N' = -d * Y 2` on nonnegative states with
positive population. The recovery coefficients may vanish. -/
def SIRSRepresentative (p r : Params) (d : ℝ) : Prop :=
  r.Admissible ∧ r.δ = 0 ∧ r.μ = ![0, 0, d] ∧
  r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧ r.β = ![p.β 0 - p.β 1, 0] ∧
  r.netGrowth 0 = r.netGrowth 1 ∧ r.excessMortality = d ∧
  r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧
  ∀ Y, PopulationState Y → population (r.field Y) = -d * Y 2

-- This cancellation does not require positive population, even at the singularity of
-- standard incidence. This matters for `ConstantPopulation`, which quantifies over all curves.
private lemma population_field {p : Params} (hP : p.Admissible) (Y : State 3) :
    population (p.field Y) = ∑ i, p.netGrowth i * Y i := by
  have hq : p.q 1 = 1 - p.q 0 := by linarith [hP.2.2.1]
  simp [population, Fin.sum_univ_three, Params.field, Params.netGrowth, hq]
  ring

private lemma velocity_shifted {p : Params} (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1) (Y : State 3) (hY : PopulationState Y) :
    normalizedVelocity p.field Y = p.shifted.field (fractions Y) := by
  -- Only infected abundance contributes a deviation from the common susceptible growth.
  have total : population (p.field Y) =
      p.netGrowth 0 * population Y + (p.netGrowth 2 - p.netGrowth 0) * Y 2 := by
    rw [population_field hP, Fin.sum_univ_three, ← hGrowth, population, Fin.sum_univ_three]
    ring
  have hq : p.q 1 = 1 - p.q 0 := by linarith [hP.2.2.1]
  have hμ : p.μ 1 = p.δ 1 - (p.δ 0 - p.μ 0) := by
    unfold Params.netGrowth at hGrowth
    linarith
  funext i
  rw [normalizedVelocity, total]
  fin_cases i <;>
    simp [Params.field, Params.shifted, ReducedParams.field, Params.netGrowth, fractions,
      hq, hμ] <;>
    field_simp [hY.2.ne'] <;> rw [population, Fin.sum_univ_three] <;> ring

private lemma equivalent_of_shifted {p r : Params} (hP : p.Admissible)
    (hp : p.netGrowth 0 = p.netGrowth 1) (hR : r.Admissible)
    (hr : r.netGrowth 0 = r.netGrowth 1) (heq : r.shifted = p.shifted) :
    EquivalentFractionalDynamics p r := by
  have fields (x : State 3) (hx : Simplex x) :
      normalizedVelocity p.field x = normalizedVelocity r.field x := by
    have h : PopulationState x := ⟨hx.1, by rw [hx.2]; exact zero_lt_one⟩
    rw [velocity_shifted hP hp x h, velocity_shifted hR hr x h, heq]
  refine ⟨fields, fun J x => ⟨?_, ?_⟩⟩
  · intro h t ht
    obtain ⟨hs, hd⟩ := h t ht
    exact ⟨hs, by rw [← fields _ hs]; exact hd⟩
  · intro h t ht
    obtain ⟨hs, hd⟩ := h t ht
    exact ⟨hs, by rw [fields _ hs]; exact hd⟩

/-! ## Representatives without births -/

-- With only infected deaths at rate `d`, the shift subtracts `d` from each transmission.
private noncomputable def representative (p : Params) (b : State 2) (d : ℝ) : Params :=
  ⟨p.shifted.α, b, p.shifted.γ, 0, ![0, 0, d], p.q, p.pI⟩

private lemma representative_spec {p : Params} (hP : p.Admissible)
    (hp : p.netGrowth 0 = p.netGrowth 1) {b : State 2} {d : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hd : 0 ≤ d) (hshift : ∀ i, b i - d = p.shifted.β i) :
    let r := representative p b d
    r.Admissible ∧ r.netGrowth 0 = r.netGrowth 1 ∧ r.excessMortality = d ∧
    r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧
    ∀ Y, population (r.field Y) = -d * Y 2 := by
  let r := representative p b d
  have hR : r.Admissible := by
    refine ⟨fun i => ⟨?_, hb i, ?_, (hP.1 i).2.2.2⟩, ?_, hP.2.2⟩
    · change 0 ≤ p.shifted.α i
      fin_cases i
      · exact add_nonneg (hP.1 0).1 (mul_nonneg (hP.1 1).2.2.2 (hP.2.1 0).1)
      · exact add_nonneg (hP.1 1).1 (mul_nonneg (hP.1 0).2.2.2 (hP.2.1 1).1)
    · exact add_nonneg (hP.1 i).2.2.1 (mul_nonneg
        (mul_nonneg (hP.1 i).2.2.2 (sub_nonneg.mpr hP.2.2.2.2)) (hP.2.1 2).1)
    · intro i
      fin_cases i <;> simp [r, representative, hd]
  have hr : r.netGrowth 0 = r.netGrowth 1 := rfl
  have hs : r.shifted = p.shifted := by
    have hα : r.shifted.α = p.shifted.α := by
      funext i
      fin_cases i <;> simp [r, representative, Params.shifted]
    have hβ : r.shifted.β = p.shifted.β := by
      funext i
      simpa [r, representative, Params.shifted, Params.netGrowth, sub_eq_add_neg] using hshift i
    have hγ : r.shifted.γ = p.shifted.γ := by
      funext i
      simp [r, representative, Params.shifted]
    change ReducedParams.mk r.shifted.α r.shifted.β r.shifted.γ = p.shifted
    rw [hα, hβ, hγ]
  refine ⟨hR, hr, ?_, hs, equivalent_of_shifted hP hp hR hr hs, ?_⟩
  · simp [representative, Params.excessMortality, Params.netGrowth]
  · intro Y
    rw [population_field hR]
    simp [r, representative, Fin.sum_univ_three, Params.netGrowth]

/-- **Redundancy of birth and death rates in homogeneous SIR-type models.**
The projection law records the demographic correction and fraction derivatives; the autonomous
form requires degree-one homogeneity. The mass-action example includes the necessary condition
`β ≠ 0`, in addition to nonunit population and nonzero compartment product; this example is not in
the source.

For the admissible master model with equal susceptible net growth, normalization gives exactly
the field with `p.shifted` coefficients. Models sharing these coefficients have identical
fractional fields and solution sets. This includes SIRS, SIS, and vaccination specializations
of the master model, and is the criterion for the literature identifications in Section 4.
For strictly ordered shifted transmission, the three excess-mortality cases give respectively
a constant-population representative with positive transmissions, an SI(R)S representative
with positive infected excess mortality, and a constant-population SI(R)S representative.
Variable population in the middle case means `N' = -d I`; it is strictly decreasing where
infecteds are present. Nonnegativity and positive population are explicit normalization domains.

Source: Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic
SIR Models", Fractal and Fractional 7 (2023), 313, Sections 2–4,
https://doi.org/10.3390/fractalfract7040313; arXiv:2302.04223, Sections 2–4,
https://doi.org/10.48550/arXiv.2302.04223. -/
public theorem demographic_redundancy (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1) :
    ProjectionLaw ∧ MassActionLaw ∧
    (∀ Y, PopulationState Y →
      population (p.field Y) = ∑ i, p.netGrowth i * Y i) ∧
    (∀ Y, PopulationState Y →
      normalizedVelocity p.field Y = p.shifted.field (fractions Y)) ∧
    (∀ (Y : ℝ → State 3) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
      Simplex (fractions (Y t)) ∧
      ∀ i, HasDerivAt (fun s => fractions (Y s) i) (p.shifted.field (fractions (Y t)) i) t) ∧
    (∀ (r : Params), r.Admissible → r.netGrowth 0 = r.netGrowth 1 →
      r.shifted = p.shifted → EquivalentFractionalDynamics p r) ∧
    (p.shifted.β 1 < p.shifted.β 0 →
      (p.excessMortality < p.β 1 → ∃ r : Params,
        r.Admissible ∧ r.δ = 0 ∧ r.μ = 0 ∧
        r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧
        (∀ i, r.β i = p.β i - p.excessMortality ∧ 0 < r.β i) ∧
        r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧ ConstantPopulation r) ∧
      (p.β 1 < p.excessMortality → ∃ r : Params,
        SIRSRepresentative p r (p.excessMortality - p.β 1) ∧
        0 < r.excessMortality ∧
        ∀ Y, PopulationState Y → 0 < Y 2 → population (r.field Y) < 0) ∧
      (p.excessMortality = p.β 1 → ∃ r : Params,
        SIRSRepresentative p r 0 ∧ ConstantPopulation r)) := by
  refine ⟨projection_law, mass_action_law, fun Y _ => population_field hP Y,
    velocity_shifted hP hGrowth, ?_, fun _ => equivalent_of_shifted hP hGrowth, ?_⟩
  · intro Y t hY h
    refine ⟨⟨fun i => div_nonneg (hY.1 i) hY.2.le, ?_⟩, ?_⟩
    · change (∑ i, Y t i / population (Y t)) = 1
      rw [← Finset.sum_div]
      exact div_self hY.2.ne'
    · rw [← velocity_shifted hP hGrowth _ hY]
      exact hasDerivAt_fractions hY h
  intro order
  have shift (i) : p.shifted.β i = p.β i - p.excessMortality := by
    unfold Params.shifted Params.excessMortality
    dsimp
    ring
  rw [shift, shift] at order
  have hβ : p.β 1 < p.β 0 := by linarith
  -- At and above the threshold the same construction works, including at `d = 0`.
  have sirs (d : ℝ) (hd : 0 ≤ d) (he : d = p.excessMortality - p.β 1) :
      ∃ r : Params, SIRSRepresentative p r d ∧ ∀ Y, population (r.field Y) = -d * Y 2 := by
    let b : State 2 := ![p.β 0 - p.β 1, 0]
    have hb (i) : 0 ≤ b i := by
      fin_cases i
      · exact sub_nonneg.mpr hβ.le
      · exact le_rfl
    have hs (i) : b i - d = p.shifted.β i := by
      rw [shift, he]
      fin_cases i <;> simp [b]
    obtain ⟨ha, hg, hm, hshift, hequiv, ht⟩ := representative_spec hP hGrowth hb hd hs
    exact ⟨representative p b d, ⟨ha, rfl, rfl, rfl, rfl, rfl, hg, hm, hshift, hequiv,
      fun Y _ => ht Y⟩, ht⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have pos (i) : 0 < p.shifted.β i := by
      rw [shift]
      apply sub_pos.mpr
      fin_cases i
      · exact h.trans hβ
      · exact h
    obtain ⟨ha, _, _, hs, hequiv, ht⟩ := representative_spec hP hGrowth
      (fun i => (pos i).le) (le_refl 0) (fun i => sub_zero _)
    refine ⟨representative p p.shifted.β 0, ha, rfl, ?_, rfl, rfl, fun i => ⟨shift i, pos i⟩,
      hs, hequiv, fun _ hY => population_constant (fun X => ?_) hY⟩
    · funext i
      fin_cases i <;> rfl
    · rw [ht, neg_zero, zero_mul]
  · intro h
    obtain ⟨r, hr, ht⟩ := sirs _ (sub_nonneg.mpr h.le) rfl
    refine ⟨r, hr, ?_, fun Y _ hi => ?_⟩
    · rw [hr.2.2.2.2.2.2.2.1]
      exact sub_pos.mpr h
    · rw [ht]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h)) hi
  · intro h
    obtain ⟨r, hr, ht⟩ := sirs 0 le_rfl (sub_eq_zero.mpr h).symm
    refine ⟨r, hr, fun _ hY => population_constant (fun X => ?_) hY⟩
    rw [ht, neg_zero, zero_mul]

end WantedExt.Biology.DemographicRedundancyWanted
