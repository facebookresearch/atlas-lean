/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SVIRTrinomial
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # Age-stratified SVIR states and the early expected total

The current state contains the susceptible cohort and the two vectors of ages of immunity
and infectiousness. The next state is fixed once the two new counts are known. For an interval
without recoveries, conditioning on the initial state gives a telescoping expectation.

Source: D. Wanduku, <https://arxiv.org/abs/1901.05315v1>, §3 and Theorem 6.1.
-/

@[expose] public section

open MeasureTheory

namespace Domains.Biology.Epidemiology.SVIRTrinomial

/-- State `B(t)`: susceptible count and counts in the vaccination and infectious age
classes. The last index of each age vector is the last step in that class.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equations (3.3)–(3.8). -/
structure CohortState (T₁ T₂ : ℕ) where
  susceptible : ℕ
  vaccinated : Fin T₁ → ℕ
  infectious : Fin T₂ → ℕ

/-- The infectious total, summing over the age classes of the current state.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, §3, equations (3.3)–(3.4). -/
def infectiousTotal {T₁ T₂ : ℕ} (b : CohortState T₁ T₂) : ℕ := ∑ k, b.infectious k

/-- Advance one step with `y` new vaccinations and `z` new infections. Age zero contains the
new counts, other cohorts advance by one, and the oldest cohorts leave their classes.
Vaccinated people whose immunity expires join the susceptibles, not the recovered class.

Derived here: the `s - y - z` in the trinomial law counts those remaining from the old
susceptible cohort; the total susceptible count also includes the deterministic returns.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equations (3.3)–(3.10) and Theorem 3.1. -/
def advanceCohorts {T₁ T₂ : ℕ} (b : CohortState (T₁ + 1) (T₂ + 1))
    (y z : ℕ) : CohortState (T₁ + 1) (T₂ + 1) where
  susceptible := b.susceptible - y - z + b.vaccinated (Fin.last T₁)
  vaccinated := Fin.cons y (fun k => b.vaccinated k.castSucc)
  infectious := Fin.cons z (fun k => b.infectious k.castSucc)

/-- The mass formula for the two new counts, using `q = I/(n-1)` from the present state. It
depends on the present state, not earlier states. For `p`, `φ` and `q` in `[0,1]`, and individual
outcomes (vaccinated, infected or neither) that are conditionally independent given the present
state with the stated fixed-contact cell laws, it is their conditional probability given that state;
outside this range it is only a formula.

Derived here: the vaccination cell uses the evaluated sum (4.5), not its printed
simplification (4.6). For a nonempty susceptible cohort the population interpretation
uses `n > 1` and `I ≤ n - 1`; real division is total in the formula.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 3.1 and equations (4.4)–(4.7). -/
noncomputable def cohortCountMass {T₁ T₂ : ℕ} (n N : ℕ) (p φ : ℝ)
    (b : CohortState T₁ T₂) (y z : ℕ) : ℝ :=
  let q := (infectiousTotal b : ℝ) / ((n : ℝ) - 1)
  transitionMass b.susceptible (vaccinationProbability N p q φ) (infectionProbability N p q) y z

/-- The state transition mass is the count mass when the deterministic age update matches
and zero otherwise. The age-zero coordinates uniquely determine the two new counts.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 3.1, equation (3.9). -/
noncomputable def cohortTransitionMass {T₁ T₂ : ℕ} (n N : ℕ) (p φ : ℝ)
    (b b' : CohortState (T₁ + 1) (T₂ + 1)) : ℝ := by
  classical
  exact if b' = advanceCohorts b (b'.vaccinated 0) (b'.infectious 0) then
    cohortCountMass n N p φ b (b'.vaccinated 0) (b'.infectious 0) else 0

/-- The age-stratified one-step transition mass at the state produced by `y,z` is exactly
its count mass.

Derived here by reading the age-zero coordinates of the deterministic update.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 3.1, equation (3.9). -/
theorem cohortTransitionMass_advance {T₁ T₂ : ℕ} (n N : ℕ) (p φ : ℝ)
    (b : CohortState (T₁ + 1) (T₂ + 1)) (y z : ℕ) :
    cohortTransitionMass n N p φ b (advanceCohorts b y z) = cohortCountMass n N p φ b y z := by
  have hy : (advanceCohorts b y z).vaccinated 0 = y := by simp [advanceCohorts]
  have hz : (advanceCohorts b y z).infectious 0 = z := by simp [advanceCohorts]
  simp [cohortTransitionMass, hy, hz]

/-- The count probabilities from the current state sum to one whenever the contact,
transmission, and conditional vaccination probabilities lie in `[0,1]`.

Derived here from the corrected contact cells and the normalized trinomial law.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorems 3.1 and 4.1. -/
theorem cohortCountMass_probability {T₁ T₂ : ℕ} (n N : ℕ) (p φ : unitInterval)
    (b : CohortState T₁ T₂)
    (hq : (infectiousTotal b : ℝ) / ((n : ℝ) - 1) ∈ Set.Icc 0 1) :
    (∀ y z, 0 ≤ cohortCountMass n N p φ b y z) ∧
    (∑ y ∈ Finset.range (b.susceptible + 1), ∑ z ∈ Finset.range (b.susceptible - y + 1),
      cohortCountMass n N p φ b y z) = 1 :=
  transitionMass_probability (validCells_fixedContacts N p ⟨_, hq⟩ φ) b.susceptible

/-- The two new counts are recovered uniquely from the next age-stratified state, so
summing over feasible count pairs counts each reachable state once.

Derived here by reading the age-zero coordinates.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 3.1, equation (3.9). -/
theorem advanceCohorts_injective {T₁ T₂ : ℕ} (b : CohortState (T₁ + 1) (T₂ + 1)) :
    Function.Injective (fun c : ℕ × ℕ => advanceCohorts b c.1 c.2) := by
  intro a c h
  apply Prod.ext
  · simpa [advanceCohorts] using congrArg (fun s => s.vaccinated 0) h
  · simpa [advanceCohorts] using congrArg (fun s => s.infectious 0) h

/-- For `p` and `φ` in `[0,1]`, on a state with a valid mixing probability, the state-dependent
transition mass is nonnegative and sums to one over the distinct reachable next states. When the
individual outcomes are conditionally independent given the full history, with those cell laws
depending only on the present state, this is the discrete Markov transition rule: the present
age-stratified state determines all probabilities.

Derived here from the trinomial count law, deterministic age advance, and its injectivity.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorems 3.1 and 4.1. -/
theorem cohortTransitionMass_probability {T₁ T₂ : ℕ} (n N : ℕ) (p φ : unitInterval)
    (b : CohortState (T₁ + 1) (T₂ + 1))
    (hq : (infectiousTotal b : ℝ) / ((n : ℝ) - 1) ∈ Set.Icc 0 1) :
    (∀ b', 0 ≤ cohortTransitionMass n N p φ b b') ∧
      (∑ y ∈ Finset.range (b.susceptible + 1), ∑ z ∈ Finset.range (b.susceptible - y + 1),
        cohortTransitionMass n N p φ b (advanceCohorts b y z)) = 1 := by
  have hc := cohortCountMass_probability n N p φ b hq
  constructor
  · intro b'
    unfold cohortTransitionMass
    split
    · exact hc.1 _ _
    · exact le_rfl
  · simpa only [cohortTransitionMass_advance] using hc.2

/-- The conditional mean of the infectious total at horizon `t` before any infectious
cohort has exited. `F k` is the history through time `k`, `S k` and `I k` are the current
counts, and `Y k` is the new count in the step ending at `k+1`. The initial total is
known under `F 0`. Assume the no-exit recurrence and the binomial conditional mean in
each step before `t`. The backward-indexed sum starts at zero, including the step ending
at `t`.

Derived here by the tower property and summing all the no-exit increments. The printed
(6.8) omits the latest term even though it appears in the cohort decomposition (6.10).

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 6.1 and its proof,
equations (6.8) and (6.10)–(6.12); compare Corollary 6.1. -/
theorem early_condExp_infectious {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : ℕ → MeasurableSpace Ω) (hmono : Monotone F)
    (hF : ∀ k, F k ≤ m) (n N t : ℕ) (p : ℝ) (S I Y : ℕ → Ω → ℝ)
    (hI₀ : StronglyMeasurable[F 0] (I 0)) (hI : ∀ k, Integrable (I k) μ)
    (hY : ∀ k, Integrable (Y k) μ)
    (hadd : ∀ k < t, I (k + 1) = I k + Y k)
    (hmean : ∀ k < t, μ[Y k | F k] =ᵐ[μ]
      fun ω => S k ω * infectionProbability N p (I k ω / ((n : ℝ) - 1))) :
    μ[I t | F 0] =ᵐ[μ] fun ω => I 0 ω + ∑ k ∈ Finset.range t,
      (μ[(fun w => S (t - k - 1) w *
        infectionProbability N p (I (t - k - 1) w / ((n : ℝ) - 1))) | F 0]) ω := by
  let A : ℕ → Ω → ℝ := fun k ω => S k ω * infectionProbability N p (I k ω / ((n : ℝ) - 1))
  have hforward : μ[I t | F 0] =ᵐ[μ] fun ω => I 0 ω +
      ∑ k ∈ Finset.range t, (μ[A k | F 0]) ω := by
    induction t with
    | zero =>
      rw [condExp_of_stronglyMeasurable (hF 0) hI₀ (hI 0)]
      simp
    | succ t ih =>
      have hpast := ih (fun k hk => hadd k (by omega)) (fun k hk => hmean k (by omega))
      have htower : μ[Y t | F 0] =ᵐ[μ] μ[A t | F 0] :=
        (condExp_condExp_of_le (f := Y t) (hmono (Nat.zero_le t)) (hF t)).symm.trans
          (condExp_congr_ae (hmean t (Nat.lt_succ_self t)))
      rw [hadd t (Nat.lt_succ_self t)]
      filter_upwards [condExp_add (hI t) (hY t) (F 0), hpast, htower] with ω h₁ h₂ h₃
      simpa only [Finset.sum_range_succ, Pi.add_apply, add_assoc] using
        h₁.trans (congrArg₂ (· + ·) h₂ h₃)
  change μ[I t | F 0] =ᵐ[μ] fun ω => I 0 ω +
    ∑ k ∈ Finset.range t, (μ[A (t - k - 1) | F 0]) ω
  filter_upwards [hforward] with ω hω
  rw [hω]
  congr 1
  simpa only [Nat.sub_right_comm] using
    (Finset.sum_range_reflect (fun k => (μ[A k | F 0]) ω) t).symm

/-- Subtracting the printed (6.8) sum (indices `1` through `t-1`) from the corrected sum
(indices `0` through `t-1`) leaves the most recent term, `E(t-1)`, for `0 < t`.

Derived here by separating the index zero. Thus the printed expression is not an
identity: it fails whenever the latest expected increment is positive.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equation (6.8), as printed. -/
theorem printedExpectation_missing_latest (t : ℕ) (ht : 0 < t) (E : ℕ → ℝ) :
    (∑ k ∈ Finset.range t, E (t - k - 1)) -
      (∑ k ∈ (Finset.range t).erase 0, E (t - k - 1)) = E (t - 1) := by
  have h := Finset.sum_erase_add (Finset.range t) (fun k => E (t - k - 1))
    (Finset.mem_range.2 ht)
  rw [← h, Nat.sub_zero]
  ring

end Domains.Biology.Epidemiology.SVIRTrinomial
