/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Mean-field limit of an agent-based SEIR model with individual reproduction numbers

Rousse, Carlsson, Ögren and Wellander study an agent-based epidemic model
(AB-model 1) in which each of `N` agents carries a personal reproduction number
drawn i.i.d. from an offspring distribution `X` with mean `R₀`, and agents move
between susceptible, exposed, infected and recovered states in daily steps.
Each day, every infected agent contributes `γ xₖ` potentially infectious
contacts to a global pool capped at `N`; `Nₜ` agents are drawn uniformly at
random without replacement and the susceptible ones become exposed; each
exposed agent becomes infected with probability `σ`; and each infected agent
recovers with probability `γ`. Their Theorem 3.1, made rigorous in Theorem 5.1,
says that when `X` has finite variance, the population fractions converge in
probability, as `N → ∞`, to the discrete-time SEIR recursion with `α = γ R₀`,
started from `(1 - ε, 0, ε, 0)` with `⌊εN⌋` initially infected agents chosen
uniformly at random, provided the deterministic infected fraction satisfies
`α * i < 1` up to the horizon `T` (the page's `i < 1 / α` for `α > 0`).

States are coded `0` (susceptible), `1` (exposed), `2` (infected) and `3`
(recovered). The uniform draws are driven by uniform random permutations: the
first `n` entries of a uniform permutation form a uniform `n`-subset, which is
the hypergeometric law used in the source proof. The hypotheses that `X` is
almost surely nonnegative and almost surely supported on natural-number casts
are the source's standing offspring-distribution assumption: `X` counts
secondary cases, and the continuous distribution is explicitly discretized.
The page's instance is the pushforward of the offspring law on `ℕ` under the
cast into `ℝ`. Following the page, the bound `α * i < 1` is required for every
`t ∈ {0, …, T}`; it is equivalent to the page's condition for `α > 0` and
holds trivially for `α = 0` (where, in Lean, `1 / 0 = 0` would make the
division form contradictory), and `α ≥ 0` follows from `0 ≤ γ` and the mean of
a nonnegative `X`.

Sources: F. Rousse, M. Carlsson, M. Ögren and B. Kalischer Wellander,
"The role of super-spreaders in modeling of SARS-CoV-2", Infectious Disease
Modelling 7 (2022), 778-794, Section 2, Theorems 3.1 and 5.1,
https://doi.org/10.1016/j.idm.2022.10.003 (preprint arXiv:2212.04545).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgentSEIRMeanFieldWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology

/-! ### The deterministic SEIR recursion -/

/-- One step of the deterministic discrete-time SEIR recursion with infection
rate `α`, incubation rate `σ` and recovery rate `γ`: it sends `(s, e, i, r)` to
`(s - α s i, e + α s i - σ e, i + σ e - γ i, r + γ i)`. -/
noncomputable def seirStep (α σ γ : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (v.1 - α * v.1 * v.2.2.1,
    v.2.1 + α * v.1 * v.2.2.1 - σ * v.2.1,
    v.2.2.1 + σ * v.2.1 - γ * v.2.2.1,
    v.2.2.2 + γ * v.2.2.1)

/-- The deterministic discrete-time SEIR recursion from `(1 - ε, 0, ε, 0)`: the sequence
`v₀ = (1 - ε, 0, ε, 0)`, `v_{t+1} = (s - α s i, e + α s i - σ e, i + σ e - γ i, r + γ i)` for
`v_t = (s, e, i, r)`. -/
noncomputable def seirDet (α σ γ ε : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (1 - ε, 0, ε, 0)
  | t + 1 => seirStep α σ γ (seirDet α σ γ ε t)

/-! ### The agent-based model -/

/-- The fraction of the `N` agents in state `c` (`0` susceptible, `1` exposed,
`2` infected, `3` recovered). -/
noncomputable def stateFrac (N : ℕ) (z : Fin N → Fin 4) (c : Fin 4) : ℝ :=
  ((Finset.univ.filter (fun k => z k = c)).card : ℝ) / (N : ℝ)

/-- The capped pool of potentially infectious contacts of step 1:
`min (⌊γ ∑ₖ xₖ 1[zₖ = I]⌋, N)`. -/
noncomputable def poolSize (γ : ℝ) (N : ℕ) (X : Fin N → ℝ) (z : Fin N → Fin 4) :
    ℕ :=
  min (Nat.floor (γ * ∑ k, (if z k = 2 then X k else 0))) N

/-- The set of agents drawn in step 2: the first `n` agents in the order of the
permutation `p`. For a uniform `p` this is a uniform `n`-subset. -/
def drawnSet {N : ℕ} (p : Equiv.Perm (Fin N)) (n : ℕ) : Finset (Fin N) :=
  Finset.image p (Finset.univ.filter (fun j : Fin N => (j : ℕ) < n))

/-- The next-day state of one agent from steps 2-4: a susceptible agent becomes
exposed iff drawn; an exposed agent becomes infected iff its `σ`-coin falls
true; an infected agent recovers iff its `γ`-coin falls true; recovered agents
stay recovered. -/
noncomputable def stepState {N : ℕ} (γ : ℝ) (X : Fin N → ℝ) (zt : Fin N → Fin 4)
    (p : Equiv.Perm (Fin N)) (UEk UIk : Bool) (k : Fin N) : Fin 4 :=
  let Nt := poolSize γ N X zt
  if zt k = 0 then (if k ∈ drawnSet p Nt then 1 else 0)
  else if zt k = 1 then (if UEk then 2 else 1)
  else if zt k = 2 then (if UIk then 3 else 2)
  else 3

/-! ### The driving noise -/

/-- The index set of the driving noise: one reproduction number per agent, the initial
permutation, one draw permutation per day, and one exposure coin and one recovery coin per
agent and day. -/
inductive NoiseIdx (N T : ℕ) where
  | rep : Fin N → NoiseIdx N T
  | init : NoiseIdx N T
  | perm : Fin T → NoiseIdx N T
  | exp : Fin N → Fin T → NoiseIdx N T
  | rcv : Fin N → Fin T → NoiseIdx N T

/-- The value set of each noise variable: a real number for each reproduction number, a
permutation of the agents for the initial draw and for each daily draw, and a Boolean for each
exposure coin and each recovery coin. -/
def NoiseTy (N T : ℕ) (i : NoiseIdx N T) : Type :=
  match i with
  | .rep _ => ℝ
  | .init => Equiv.Perm (Fin N)
  | .perm _ => Equiv.Perm (Fin N)
  | .exp _ _ => Bool
  | .rcv _ _ => Bool

set_option warn.classDefReducibility false in
/-- Canonical measurable structures on the noise targets: Borel on `ℝ`,
discrete elsewhere. -/
noncomputable def NoiseMeas (N T : ℕ) (i : NoiseIdx N T) :
    MeasurableSpace (NoiseTy N T i) :=
  match i with
  | .rep _ => borel ℝ
  | .init => ⊤
  | .perm _ => ⊤
  | .exp _ _ => ⊤
  | .rcv _ _ => ⊤

/-- The discrete measurable structure on permutations of the agents. -/
@[instance_reducible]
def permMeasSpace {N : ℕ} : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

attribute [local instance] permMeasSpace

/-- The family that assigns to each index of the driving noise its noise variable: the
reproduction numbers, the initial and daily permutations, and the exposure and recovery coins
of each agent and day. -/
def noiseFun {Ω : Type*} {N T : ℕ} (X : Fin N → Ω → ℝ)
    (π₀ : Ω → Equiv.Perm (Fin N)) (π : Fin T → Ω → Equiv.Perm (Fin N))
    (UE UI : Fin N → Fin T → Ω → Bool) :
    (i : NoiseIdx N T) → Ω → NoiseTy N T i :=
  fun i ω => match i with
    | .rep k => X k ω
    | .init => π₀ ω
    | .perm t => π t ω
    | .exp k t => UE k t ω
    | .rcv k t => UI k t ω

/-! ### The mean-field limit -/

/-- **Mean-field limit of the agent-based SEIR model** (Rousse, Carlsson, Ögren
and Wellander 2022, Theorems 3.1 and 5.1). The offspring distribution `μX`,
supported on the naturals, has mean `R₀` and finite variance
(`MemLp id 2 μX`); the parameters satisfy `α = γ R₀`; a fraction `ε ∈ (0, 1)`
of agents starts infected; and the deterministic infected fraction satisfies
`α * i < 1` up to the horizon `T`. Then, for every `δ > 0`, the probability
that all four population fractions stay within `δ` of the deterministic
recursion for every day `t ∈ {1, …, T}` tends to `1` as `N → ∞`.

Source: Rousse, Carlsson, Ögren and Wellander (2022), Theorems 3.1 and 5.1. -/
theorem_wanted tendsto_agentSEIR_meanField
    (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (R₀ σ γ α ε : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hα : α = γ * R₀)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hXnonneg : ∀ᵐ x ∂μX, 0 ≤ x)
    (hXnat : ∀ᵐ x ∂μX, ∃ n : ℕ, x = (n : ℝ))
    (hXint : Integrable id μX)
    (hXmean : ∫ x, x ∂μX = R₀)
    (hXmem : MemLp id 2 μX)
    (T : ℕ)
    (hdet : ∀ (t : ℕ), t ≤ T → α * (seirDet α σ γ ε t).2.2.1 < 1)
    (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (hμ : ∀ (N : ℕ), IsProbabilityMeasure (μ N))
    (X : ∀ N, Fin N → Ω N → ℝ)
    (π₀ : ∀ N, Ω N → Equiv.Perm (Fin N))
    (π : ∀ N, Fin T → Ω N → Equiv.Perm (Fin N))
    (UE UI : ∀ N, Fin N → Fin T → Ω N → Bool)
    (z : ∀ N, Fin N → Fin (T + 1) → Ω N → Fin 4)
    (hindep : ∀ (N : ℕ), iIndepFun (m := fun i => NoiseMeas N T i)
      (noiseFun (X N) (π₀ N) (π N) (UE N) (UI N)) (μ N))
    (hXlaw : ∀ (N : ℕ) (k : Fin N), Measure.map (X N k) (μ N) = μX)
    (hinitlaw : ∀ (N : ℕ),
      Measure.map (π₀ N) (μ N) = Measure.uniformOfFinset Finset.univ)
    (hpermlaw : ∀ (N : ℕ) (t : Fin T),
      Measure.map (π N t) (μ N) = Measure.uniformOfFinset Finset.univ)
    (hElaw : ∀ (N : ℕ) (k : Fin N) (t : Fin T),
      Measure.map (UE N k t) (μ N) = bernoulliMeasure true false ⟨σ, hσ0, hσ1⟩)
    (hIlaw : ∀ (N : ℕ) (k : Fin N) (t : Fin T),
      Measure.map (UI N k t) (μ N) = bernoulliMeasure true false ⟨γ, hγ0, hγ1⟩)
    (hzmeas : ∀ (N : ℕ) (k : Fin N) (t : Fin (T + 1)), Measurable (z N k t))
    (hz0 : ∀ (N : ℕ) (k : Fin N) (ω : Ω N), z N k 0 ω =
      if k ∈ drawnSet (π₀ N ω) (Nat.floor (ε * (N : ℝ))) then 2 else 0)
    (hzstep : ∀ (N : ℕ) (k : Fin N) (t : Fin T) (ω : Ω N), z N k t.succ ω =
      stepState γ (fun k => X N k ω) (fun k => z N k t.castSucc ω)
        (π N t ω) (UE N k t ω) (UI N k t ω) k) :
    ∀ (δ : ℝ), 0 < δ →
      Tendsto (fun N : ℕ => μ N {ω | ∀ t : Fin T,
        |stateFrac N (fun k => z N k t.succ ω) 0 -
          (seirDet α σ γ ε (t.val + 1)).1| < δ ∧
        |stateFrac N (fun k => z N k t.succ ω) 1 -
          (seirDet α σ γ ε (t.val + 1)).2.1| < δ ∧
        |stateFrac N (fun k => z N k t.succ ω) 2 -
          (seirDet α σ γ ε (t.val + 1)).2.2.1| < δ ∧
        |stateFrac N (fun k => z N k t.succ ω) 3 -
          (seirDet α σ γ ε (t.val + 1)).2.2.2| < δ})
        atTop (𝓝 1)

end WantedExt.Biology.Epidemiology.AgentSEIRMeanFieldWanted
