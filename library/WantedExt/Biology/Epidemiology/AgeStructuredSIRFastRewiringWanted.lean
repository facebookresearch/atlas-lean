/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# Fast-rewiring limit of an age-structured network SIR epidemic

Parasnis, Kato, Sakhale, Franceschetti and Touri study a continuous-time SIR epidemic on a
random dynamic directed network. The population is split into finitely many groups. A present
edge from an infected member of group `j` to a susceptible member of group `i` transmits at
rate `B i j`, infected members of group `i` recover at rate `γ i`, and in a population of size
`N` each directed edge is redrawn at rate `lam`, independently becoming present with probability
`ρ i j / N`. Edges join distinct individuals only, and the probabilistic interpretation throughout
is for `0 ≤ ρ i j ≤ N` and nonnegative rates.

`NetworkState` includes a parity bit for every edge redraw, as in the source's augmented state
space. Thus every redraw is a genuine transition even when it selects the edge's current value.
`rateMatrix` is the generator of the finite-state continuous-time Markov chain. Initial disease
states are deterministic, while initial contacts between distinct individuals are independent
Bernoulli variables with the post-redraw probabilities `ρ i j / (n₀ + n)`.

The main declaration is a modified target based on Theorems 1 and 2: unlike the fixed initial state
in Remark 3 it randomises initial contacts, and it restricts the converse to a positive finite limit
and intervals of positive length. Under the theorem's rate, group and initial convergence
hypotheses, if the redraw rates tend to infinity, the susceptible and infected fractions converge
uniformly in mean square on every finite time horizon to the age-structured SIR ODE with contact
matrix `A i j = ρ i j * B i j`. Conversely, if the redraw rates tend to a positive finite limit,
then on every nondegenerate interval `[t₁, t₂]`, `t₁ < t₂`, where all limiting susceptible and
infected fractions are positive, some group's fractions fail to converge uniformly in probability
to that ODE solution.

Source: Rohit Parasnis, Ryosuke Kato, Amol Sakhale, Massimo Franceschetti and Behrouz Touri,
"Usefulness of the Age-Structured SIR Dynamics in Modelling COVID-19", IEEE Conference on
Decision and Control (2021), 5508--5513, Theorems 1 and 2;
https://doi.org/10.1109/CDC45484.2021.9683725. Expanded preprint arXiv:2203.05111,
Sections 2--4.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRFastRewiringWanted

/-- A state of the finite dynamic-network epidemic: the disease state of every individual
(`0` susceptible, `1` infected, `2` recovered), the directed contact edges, and one parity bit
per edge that flips at every redraw. -/
structure NetworkState (n : ℕ) where
  /-- Disease state of each individual: `0` susceptible, `1` infected, `2` recovered. -/
  disease : Fin n → Fin 3
  /-- Indicator of each directed contact edge. -/
  contact : Fin n → Fin n → Bool
  /-- A bit that flips whenever the corresponding edge is redrawn. -/
  redrawParity : Fin n → Fin n → Bool
  deriving DecidableEq, Fintype

/-- Discrete measurable structure on the finite epidemic state space. -/
@[instance_reducible]
def networkStateMeasurableSpace {n : ℕ} : MeasurableSpace (NetworkState n) := ⊤

attribute [local instance] networkStateMeasurableSpace

instance networkStateDiscreteMeasurableSpace {n : ℕ} :
    DiscreteMeasurableSpace (NetworkState n) :=
  ⟨fun _ => trivial⟩

/-- Change susceptible individual `a` to infected. -/
def infect {n : ℕ} (x : NetworkState n) (a : Fin n) : NetworkState n :=
  { x with disease := Function.update x.disease a 1 }

/-- Change infected individual `a` to recovered. -/
def recover {n : ℕ} (x : NetworkState n) (a : Fin n) : NetworkState n :=
  { x with disease := Function.update x.disease a 2 }

/-- Redraw the directed edge from `b` to `a` to the value `e`, flipping its parity bit so that
the redraw is a state transition even when `e` is its old value. -/
def redraw {n : ℕ} (x : NetworkState n) (a b : Fin n) (e : Bool) : NetworkState n where
  disease := x.disease
  contact := Function.update x.contact a (Function.update (x.contact a) b e)
  redrawParity := Function.update x.redrawParity a
    (Function.update (x.redrawParity a) b (!x.redrawParity a b))

/-- Total rate at which susceptible individual `a` is infected in state `x`: the sum of
`B_(i,j)` over the present incoming contacts from infected members of group `j`, where `i` is
the group of `a`. -/
noncomputable def infectionRate {m n : ℕ} (group : Fin n → Fin m)
    (B : Fin m → Fin m → ℝ) (x : NetworkState n) (a : Fin n) : ℝ :=
  ∑ b, if x.disease b = 1 ∧ x.contact a b = true then B (group a) (group b) else 0

/-- Off-diagonal rate of one transition of the dynamic-network SIR epidemic. Susceptible
individuals are infected along present incoming edges, infected individuals recover, and every
directed edge between distinct individuals is redrawn at rate `lam`, becoming present with
probability `ρ_(i,j) / n`. This is a jump rate when `0 ≤ ρ i j ≤ n` and all rates are nonnegative;
otherwise a weight can be negative. -/
noncomputable def jumpRate {m n : ℕ} (group : Fin n → Fin m)
    (B : Fin m → Fin m → ℝ) (γ : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ) (lam : ℝ)
    (x y : NetworkState n) : ℝ :=
  (∑ a, if x.disease a = 0 ∧ y = infect x a then infectionRate group B x a else 0) +
  (∑ a, if x.disease a = 1 ∧ y = recover x a then γ (group a) else 0) +
  ∑ a, ∑ b, if a = b then 0 else
    (if y = redraw x a b true then lam * (ρ (group a) (group b) / (n : ℝ)) else 0) +
    (if y = redraw x a b false then lam * (1 - ρ (group a) (group b) / (n : ℝ)) else 0)

/-- Rate matrix of the finite dynamic-network SIR epidemic: `jumpRate` off the diagonal and
minus the total outgoing rate on the diagonal. -/
noncomputable def rateMatrix {m n : ℕ} (group : Fin n → Fin m)
    (B : Fin m → Fin m → ℝ) (γ : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ) (lam : ℝ) :
    Matrix (NetworkState n) (NetworkState n) ℝ := fun x y =>
  if y = x then -∑ z ∈ univ.erase x, jumpRate group B γ ρ lam x z
  else jumpRate group B γ ρ lam x y

/-- Fraction of the whole population belonging to group `i` and disease state `c`, for a
disease-state assignment `z`. Division by zero follows Lean's convention. -/
noncomputable def diseaseFraction {m n : ℕ} (group : Fin n → Fin m) (i : Fin m)
    (c : Fin 3) (z : Fin n → Fin 3) : ℝ :=
  ((univ.filter fun a => group a = i ∧ z a = c).card : ℝ) / (n : ℝ)

/-- Fraction of the whole population belonging to group `i` and disease state `c` in a full
network state. -/
noncomputable def compartmentFraction {m n : ℕ} (group : Fin n → Fin m) (i : Fin m)
    (c : Fin 3) (x : NetworkState n) : ℝ :=
  diseaseFraction group i c x.disease

/-- Fraction of the whole population belonging to group `i`. -/
noncomputable def groupFraction {m n : ℕ} (group : Fin n → Fin m) (i : Fin m) : ℝ :=
  ((univ.filter fun a => group a = i).card : ℝ) / (n : ℝ)

/-- Initial full state with disease assignment `z`, contact configuration `e`, and every redraw
parity bit set to `false`. -/
def initialState {n : ℕ} (z : Fin n → Fin 3) (e : Fin n → Fin n → Bool) : NetworkState n where
  disease := z
  contact := e
  redrawParity := fun _ _ => false

/-- Probability of an initial contact configuration. Contacts between distinct individuals are
independent, and the edge from a group-`j` individual to a group-`i` individual is present with
probability `ρ i j / n`. Self-contacts are deterministically absent. These are probabilities when
`0 ≤ ρ i j ≤ n`. -/
noncomputable def initialContactWeight {m n : ℕ} (group : Fin n → Fin m)
    (ρ : Fin m → Fin m → ℝ) (e : Fin n → Fin n → Bool) : ℝ :=
  ∏ a, ∏ b, if a = b then (if e a b = false then 1 else 0)
    else if e a b = true then ρ (group a) (group b) / (n : ℝ)
    else 1 - ρ (group a) (group b) / (n : ℝ)

/-- `(y,w)` solves the age-structured SIR ODE with initial susceptible fractions `s₀`, initial
infected fractions `β₀`, contact matrix `A i j = ρ i j * B i j`, and recovery rates `γ i`, on
nonnegative time. -/
structure IsMeanFieldSolution {m : ℕ} (B ρ : Fin m → Fin m → ℝ) (γ s₀ β₀ : Fin m → ℝ)
    (y w : Fin m → ℝ → ℝ) : Prop where
  /-- The susceptible fractions start at `s₀`. -/
  susceptible_zero : ∀ i, y i 0 = s₀ i
  /-- The infected fractions start at `β₀`. -/
  infected_zero : ∀ i, w i 0 = β₀ i
  /-- Susceptible fractions satisfy `yᵢ' = -yᵢ ∑ⱼ ρᵢⱼ Bᵢⱼ wⱼ`. -/
  hasDerivAt_susceptible : ∀ i t, 0 ≤ t →
    HasDerivAt (y i) (-(y i t * ∑ j, ρ i j * B i j * w j t)) t
  /-- Infected fractions satisfy `wᵢ' = yᵢ ∑ⱼ ρᵢⱼ Bᵢⱼ wⱼ - γᵢ wᵢ`. -/
  hasDerivAt_infected : ∀ i t, 0 ≤ t →
    HasDerivAt (w i) (y i t * ∑ j, ρ i j * B i j * w j t - γ i * w i t) t

/-- Squared Euclidean deviation of one group's susceptible-infected fraction pair from the
mean-field pair at time `t`. -/
noncomputable def sqDeviation {m n : ℕ} (group : Fin n → Fin m) (i : Fin m)
    (x : NetworkState n) (y w : Fin m → ℝ → ℝ) (t : ℝ) : ℝ :=
  (compartmentFraction group i 0 x - y i t) ^ 2 +
    (compartmentFraction group i 1 x - w i t) ^ 2

/-- Expected squared deviation of one group at time `t`, averaged over independent initial
contacts of distinct individuals with probabilities `ρ i j / n`, for `0 ≤ ρ i j ≤ n`, and over the
continuous-time Markov chain with generator `Q`. The initial disease assignment `z₀` is
deterministic. -/
noncomputable def meanSquareDeviation {m n : ℕ} (group : Fin n → Fin m)
    (ρ : Fin m → Fin m → ℝ) (i : Fin m)
    (Q : Matrix (NetworkState n) (NetworkState n) ℝ) (hQ : IsRateMatrix Q)
    (z₀ : Fin n → Fin 3) (y w : Fin m → ℝ → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ e : Fin n → Fin n → Bool, initialContactWeight group ρ e *
    ∫ ω, sqDeviation group i (ctmcPath Q (initialState z₀ e) ω t) y w t ∂(ctmcInputMeasure hQ)

/-- Probability that one group's susceptible-infected fraction pair has squared deviation more
than `ε²` from the mean-field pair at time `t`, averaged over independent initial contacts of
distinct individuals, for `0 ≤ ρ i j ≤ n`, and over the continuous-time Markov chain. -/
noncomputable def deviationProb {m n : ℕ} (group : Fin n → Fin m)
    (ρ : Fin m → Fin m → ℝ) (i : Fin m)
    (Q : Matrix (NetworkState n) (NetworkState n) ℝ) (hQ : IsRateMatrix Q)
    (z₀ : Fin n → Fin 3) (y w : Fin m → ℝ → ℝ) (t : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ∑ e : Fin n → Fin n → Bool, ENNReal.ofReal (initialContactWeight group ρ e) *
    ctmcInputMeasure hQ
      {ω | ε ^ 2 < sqDeviation group i (ctmcPath Q (initialState z₀ e) ω t) y w t}

/-- **Age-structured SIR is the fast-rewiring mean-field limit of the dynamic-network epidemic**
(modified target after Parasnis et al., Theorems 1 and 2).

Let populations of sizes `n₀ + n` be partitioned into `m` groups whose population fractions
tend to positive limits. The transmission, recovery, contact-density, and redraw rates are
positive, and `ρ i j ≤ n₀` makes every initial contact probability valid. Start from
deterministic disease assignments whose susceptible and infected group fractions converge to
`s₀` and `β₀`, with the initial contacts drawn independently at their post-redraw probabilities.
Let `(y,w)` solve the age-structured SIR ODE with contact matrix `ρ i j * B i j` and those initial
values. (`hQ` records that the displayed generators are rate matrices.)

If `lam n → ∞`, then on every finite horizon the expected squared distance of each group's
susceptible-infected fraction pair from `(y,w)` tends uniformly to zero. Conversely, if
`lam n` tends to a positive finite `lamInf`, then on every nondegenerate interval
`[t₁, t₂]`, with `t₁ < t₂`, where every `y_i` and `w_i` remains positive, there are a group `q`
and `ε > 0` for which the liminf, as `n → ∞`, of the supremum over the interval of the probability
of deviation by more than `ε` is positive.

Source: Parasnis et al. (2021), Theorems 1 and 2; expanded preprint arXiv:2203.05111,
Sections 2--4. -/
theorem_wanted fastRewiring_meanField_and_converse
    {m : ℕ} (n₀ : ℕ)
    (group : (n : ℕ) → Fin (n₀ + n) → Fin m)
    (B ρ : Fin m → Fin m → ℝ) (γ : Fin m → ℝ) (lam : ℕ → ℝ)
    (hB : ∀ i j, 0 < B i j) (hρ : ∀ i j, 0 < ρ i j)
    (hρle : ∀ i j, ρ i j ≤ n₀) (hγ : ∀ i, 0 < γ i) (hlam : ∀ n, 0 < lam n)
    (z₀ : (n : ℕ) → Fin (n₀ + n) → Fin 3)
    (hQ : ∀ n, IsRateMatrix (rateMatrix (group n) B γ ρ (lam n)))
    (p s₀ β₀ : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (hgroup : ∀ i, Tendsto (fun n => groupFraction (group n) i) atTop (𝓝 (p i)))
    (hs₀ : ∀ i, Tendsto (fun n => diseaseFraction (group n) i 0 (z₀ n)) atTop (𝓝 (s₀ i)))
    (hβ₀ : ∀ i, Tendsto (fun n => diseaseFraction (group n) i 1 (z₀ n)) atTop (𝓝 (β₀ i)))
    (y w : Fin m → ℝ → ℝ) (hsol : IsMeanFieldSolution B ρ γ s₀ β₀ y w) :
    (Tendsto lam atTop atTop →
      ∀ i (T : ℝ≥0),
        TendstoUniformlyOn (fun n t => meanSquareDeviation (group n) ρ i
          (rateMatrix (group n) B γ ρ (lam n)) (hQ n) (z₀ n) y w t)
          (fun _ : ℝ≥0 => 0) atTop (Icc 0 T)) ∧
    (∀ lamInf : ℝ, 0 < lamInf → Tendsto lam atTop (𝓝 lamInf) →
      ∀ t₁ t₂ : ℝ≥0, t₁ < t₂ →
        (∀ i (t : ℝ≥0), t ∈ Icc t₁ t₂ → 0 < y i t ∧ 0 < w i t) →
        ∃ q : Fin m, ∃ ε : ℝ, 0 < ε ∧
          0 < liminf (fun n => ⨆ t : Icc t₁ t₂,
            deviationProb (group n) ρ q (rateMatrix (group n) B γ ρ (lam n)) (hQ n)
              (z₀ n) y w t ε) atTop)

end WantedExt.Biology.Epidemiology.AgeStructuredSIRFastRewiringWanted
