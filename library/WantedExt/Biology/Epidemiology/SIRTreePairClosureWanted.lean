/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact pair closure for the stochastic SIR model on tree networks

A finite population forms a transmission network with rate parameters `T i j ≥ 0`: while `j`
is infectious and `i` is susceptible, infection passes from `j` to `i` at rate `T i j`, and an
infectious individual `i` is removed at rate `γ i ≥ 0`. All events are Poisson, so the
configuration of the population, a map from individuals to `Health`, is the continuous-time
Markov chain with rate matrix `rateMatrix T γ`; `stateProb` is the probability that the
configuration at a time satisfies a given condition. The diagonal of `T` does not enter the
dynamics, since an individual is infected only while it is susceptible.

`pair_closure_exact` is the result of Sharkey, Kiss, Wilkinson and Simon that, on a network
whose underlying undirected graph has no cycles and from a deterministic initial configuration,
the triples that the individual-level pair equations generate factorise through the pairs.

## References

* K. J. Sharkey, I. Z. Kiss, R. R. Wilkinson and P. L. Simon, "Exact equations for SIR epidemics
  on tree graphs", arXiv:1212.2172, published as Bulletin of Mathematical Biology 77(4) (2015),
  614–645.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRTreePairClosureWanted

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state of an individual in the SIR model. -/
inductive Health where
  /-- The individual is susceptible. -/
  | susceptible
  /-- The individual is infectious. -/
  | infectious
  /-- The individual is removed. -/
  | removed
  deriving DecidableEq

instance : Fintype Health where
  elems := {.susceptible, .infectious, .removed}
  complete x := by cases x <;> simp

instance : MeasurableSpace Health := ⊤

instance : MeasurableSingletonClass Health := ⟨fun _ => trivial⟩

/-- A configuration of the population: the state of every individual. -/
abbrev Config (V : Type*) := V → Health

variable {T : V → V → ℝ} {γ : V → ℝ}

/-- The rate at which the individual `i` is infected in the configuration `σ`: the sum of the
transmission rates `T i j` over the individuals `j` that are infectious in `σ`. -/
noncomputable def infectionRate (T : V → V → ℝ) (σ : Config V) (i : V) : ℝ :=
  ∑ j, if σ j = Health.infectious then T i j else 0

-- The rate at which an individual is infected is nonnegative when the transmission rates are.
-- A supporting fact of `isRateMatrix_rateMatrix`, not a result of its own.
omit [DecidableEq V] in
theorem infectionRate_nonneg (hT : ∀ i j, 0 ≤ T i j) (σ : Config V) (i : V) :
    0 ≤ infectionRate T σ i := by
  refine Finset.sum_nonneg fun j _ => ?_
  split
  · exact hT i j
  · exact le_rfl

/-- The rate of the jump from the configuration `σ` to the configuration `τ` in the
individual-level SIR model with transmission rates `T` and removal rates `γ`: it is
`infectionRate T σ i` if `τ` is `σ` with a susceptible individual `i` made infectious, it is
`γ i` if `τ` is `σ` with an infectious individual `i` removed, and it is `0` for every other
`τ`, `σ` itself included. -/
noncomputable def jumpRate (T : V → V → ℝ) (γ : V → ℝ) (σ τ : Config V) : ℝ :=
  ∑ i, ((if σ i = Health.susceptible ∧ τ = Function.update σ i Health.infectious then
          infectionRate T σ i else 0) +
        (if σ i = Health.infectious ∧ τ = Function.update σ i Health.removed then γ i else 0))

-- The jump rates are nonnegative when the transmission and removal rates are. A supporting
-- fact of `isRateMatrix_rateMatrix`, not a result of its own.
theorem jumpRate_nonneg (hT : ∀ i j, 0 ≤ T i j) (hγ : ∀ i, 0 ≤ γ i) (σ τ : Config V) :
    0 ≤ jumpRate T γ σ τ := by
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · split
    · exact infectionRate_nonneg hT σ i
    · exact le_rfl
  · split
    · exact hγ i
    · exact le_rfl

-- A configuration has no jump to itself: every jump changes the state of one individual.
-- A supporting fact of `isRateMatrix_rateMatrix`, not a result of its own.
theorem jumpRate_self (σ : Config V) : jumpRate T γ σ σ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  cases h : σ i <;> simp [h]

/-- The rate matrix of the individual-level SIR model with transmission rates `T` and removal
rates `γ`: its off-diagonal entries are the jump rates, and each diagonal entry is minus the
total jump rate out of that configuration. -/
noncomputable def rateMatrix (T : V → V → ℝ) (γ : V → ℝ) : Matrix (Config V) (Config V) ℝ :=
  fun σ τ => if σ = τ then -∑ ρ, jumpRate T γ σ ρ else jumpRate T γ σ τ

-- The matrix of the individual-level SIR model is a rate matrix when the transmission and
-- removal rates are nonnegative, so that the chain below is the one the model describes. A
-- supporting fact of `pair_closure_exact`, not a result of its own.
theorem isRateMatrix_rateMatrix (hT : ∀ i j, 0 ≤ T i j) (hγ : ∀ i, 0 ≤ γ i) :
    IsRateMatrix (rateMatrix T γ) where
  nonneg_of_ne σ τ hne := by
    have h : rateMatrix T γ σ τ = jumpRate T γ σ τ := by simp [rateMatrix, hne]
    rw [h]
    exact jumpRate_nonneg hT hγ σ τ
  sum_row σ := by
    have key : ∀ τ : Config V, rateMatrix T γ σ τ =
        (if σ = τ then -∑ ρ, jumpRate T γ σ ρ - jumpRate T γ σ τ else 0) + jumpRate T γ σ τ := by
      intro τ
      simp only [rateMatrix]
      split <;> ring
    simp_rw [key]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [jumpRate_self]

/-- The probability that the configuration of the chain satisfies `p` at time `t`, for the
individual-level SIR chain started at the configuration `σ₀`; `hQ` records that `rateMatrix T γ`
is a rate matrix, which the chain is built from. -/
noncomputable def stateProb (hQ : IsRateMatrix (rateMatrix T γ)) (σ₀ : Config V) (t : ℝ≥0)
    (p : Config V → Prop) : ℝ :=
  (ctmcInputMeasure hQ).real {ω | p (ctmcPath (rateMatrix T γ) σ₀ ω t)}

/-- The underlying undirected graph of the transmission network `T`: two distinct individuals
are adjacent when at least one of them can infect the other. -/
def network (T : V → V → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (T i j ≠ 0 ∨ T j i ≠ 0)
  symm := ⟨fun _ _ ⟨hne, hlink⟩ => ⟨Ne.symm hne, hlink.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Pair closure is exact for the stochastic SIR model on tree networks** (Sharkey, Kiss,
Wilkinson and Simon, Theorem 1.1). Run the individual-level SIR model with nonnegative
transmission rates `T` and removal rates `γ` from the initial configuration `σ₀`, which has
probability one. Assume the underlying undirected graph of the network has no cycles, which is
what the source calls a tree. Then at every time `t`, writing `⟨·⟩` for the probability of a
condition on the configuration at time `t`, and calling `j` a neighbour of `i` when `j` has a
link towards `i`, that is when `T i j ≠ 0`:

`⟨S_j⟩ ⟨S_i S_j I_k⟩ = ⟨S_i S_j⟩ ⟨S_j I_k⟩` for every individual `i`, every neighbour `j` of `i`
and every neighbour `k` of `j` with `i ≠ k`, and

`⟨S_i⟩ ⟨I_k S_i I_j⟩ = ⟨I_k S_i⟩ ⟨S_i I_j⟩` for every individual `i` and all neighbours `j` and
`k` of `i` with `j ≠ k`.

Source: K. J. Sharkey, I. Z. Kiss, R. R. Wilkinson and P. L. Simon, "Exact equations for SIR
epidemics on tree graphs", arXiv:1212.2172, Section 1.2, Theorem 1.1 (restated as Corollary 3.1
in Section 3), with the model of Section 1.2 and Definitions 2.1 and 2.2; published as Bulletin
of Mathematical Biology 77(4) (2015), 614–645,
https://doi.org/10.1007/s11538-013-9923-5. -/
theorem_wanted pair_closure_exact (T : V → V → ℝ) (γ : V → ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (hγ : ∀ i, 0 ≤ γ i) (hacyclic : (network T).IsAcyclic) (σ₀ : Config V) (t : ℝ≥0) :
    (∀ i j k : V, T i j ≠ 0 → T j k ≠ 0 → i ≠ k →
        stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ => σ j = Health.susceptible) *
            stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ i = Health.susceptible ∧ σ j = Health.susceptible ∧ σ k = Health.infectious) =
          stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ i = Health.susceptible ∧ σ j = Health.susceptible) *
            stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ j = Health.susceptible ∧ σ k = Health.infectious)) ∧
      (∀ i j k : V, T i j ≠ 0 → T i k ≠ 0 → j ≠ k →
        stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ => σ i = Health.susceptible) *
            stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ k = Health.infectious ∧ σ i = Health.susceptible ∧ σ j = Health.infectious) =
          stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ k = Health.infectious ∧ σ i = Health.susceptible) *
            stateProb (isRateMatrix_rateMatrix hT hγ) σ₀ t (fun σ =>
              σ i = Health.susceptible ∧ σ j = Health.infectious))

end WantedExt.Biology.Epidemiology.SIRTreePairClosureWanted
