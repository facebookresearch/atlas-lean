/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted

/-!
# Convergence-time bounds for NIMFA SIS dynamics

The N-intertwined mean-field approximation (NIMFA) of the susceptible-infected-susceptible (SIS)
process on a static graph `G`, with time rescaled so that the recovery rate is `1` and the
effective infection rate is `τ = β / δ`: each node `i` carries an infection probability
`vᵢ(t)` with `vᵢ' = -vᵢ + τ (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`, that is the network Levins model
`LevinsNetwork.IsSolution (τ • A) (fun _ => 1)` for the adjacency matrix `A`.

The results below are for `τ > 0` and an accuracy `0 < r < 1`, with positive degree in the
statements at the threshold.

This module records the results of Persoons, Sensi, Prasse and Van Mieghem on the *upper-transition
time* `T̄(r)`, the first time at which every NIMFA process whose initial infection probabilities all
lie in `[r, 1]` has prevalence within `r` of the steady-state prevalence `ySteady`:

* below the epidemic threshold, the prevalence is bounded by `exp ((R₀ - 1) t)`, and so
  `T̄(r) ≤ log (1 / r) / (1 - R₀)`;
* above the threshold, for `r < ySteady`, arbitrarily small positive starts keep the prevalence more
  than `r` away from `ySteady` for an arbitrarily long time, so no bound on the convergence time
  holds uniformly in the positive start;
* on a regular graph at the threshold the prevalence from the all-infected start is
  `1 / (1 + t)`; on a complete graph at the threshold `T̄(r) = (1 - r) / r`, an equality the source
  does not state (it follows from the source's Lemma 8 and monotonicity of NIMFA in the initial
  infection probabilities; the source gives only `T̄(r) ≤ (1 - r) / r`).

Source: R. Persoons, M. Sensi, B. Prasse and P. Van Mieghem, "Transition from time-variant to
static networks: Timescale separation in N-intertwined mean-field approximation of
susceptible-infectious-susceptible epidemics", Physical Review E 109 (2024), 034308,
https://doi.org/10.1103/physreve.109.034308 (preprint arXiv:2305.12446): Section II (the
definition (8) of the upper-transition time), Lemma 1, Lemma 2 and Lemma 8 of its appendix.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NIMFAConvergenceTimeWanted

open Filter Topology Set MathlibExt.Biology.Ecology

variable {V : Type*} [Fintype V]

open Classical in
/-- `v` is a NIMFA SIS solution on the graph `G` with effective infection rate `τ` (recovery
rate `1`): `vᵢ' = -vᵢ + τ (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ` for every node `i` and every `t ≥ 0`, with a
two-sided derivative at every `t ≥ 0` (see `LevinsNetwork.IsSolution`). The probability reading
is for `τ ≥ 0` and starts in `[0, 1]^V`; for `τ < 0` a solution can leave the cube. -/
def IsNimfaSolution (G : SimpleGraph V) (τ : ℝ) (v : ℝ → V → ℝ) : Prop :=
  LevinsNetwork.IsSolution (τ • G.adjMatrix ℝ) (fun _ => 1) v

/-- The prevalence `y(t) = (1 / N) ∑ᵢ vᵢ(t)` of a NIMFA process on `N ≥ 1` nodes: the average
infection probability. It is `0` on the empty graph. -/
noncomputable def prevalence (v : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  (∑ i, v t i) / Fintype.card V

open Classical in
/-- The basic reproduction number `R₀(G, τ) = τ λ₁(A)` of the NIMFA SIS process on `G` with
effective infection rate `τ`, where `λ₁(A)` is the spectral radius of the real adjacency matrix `A`
(`GraphSISExtinctionTimeWanted.adjSpectralRadius`). For a nonempty graph, whose matrix is symmetric
and nonnegative, `λ₁(A)` is the largest eigenvalue; the empty matrix has no eigenvalue. The number
is below `1` exactly when `τ` is below the NIMFA epidemic
threshold `τ_c = 1 / λ₁(A)` (with `τ_c = ∞` when `A = 0`). -/
noncomputable def basicReproductionNumber (G : SimpleGraph V) (τ : ℝ) : ℝ :=
  τ * GraphSISExtinctionTimeWanted.adjSpectralRadius G

/-- The times `t ≥ 0` at which every NIMFA process on `G` with effective infection rate `τ`
whose initial infection probabilities all lie in `[r, 1]` has prevalence within `r` of the
steady-state prevalence `ySteady`. -/
def accurateTimes (G : SimpleGraph V) (τ ySteady r : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ v : ℝ → V → ℝ, IsNimfaSolution G τ v → (∀ i, v 0 i ∈ Icc r 1) →
    |prevalence v t - ySteady| ≤ r}

/-- The **upper-transition time** `T̄(r)`, the least time in `accurateTimes G τ ySteady r` (its
infimum). It is meaningful when `accurateTimes G τ ySteady r` is nonempty. -/
noncomputable def upperTransitionTime (G : SimpleGraph V) (τ ySteady r : ℝ) : ℝ :=
  sInf (accurateTimes G τ ySteady r)

/-- **Decay of NIMFA below the epidemic threshold** (Persoons–Sensi–Prasse–Van Mieghem, Lemma 2).
Let `G` be a finite graph, `τ > 0` an effective infection rate below the epidemic threshold,
`R₀ = τ λ₁(A) < 1`, and `0 < r < 1` an accuracy tolerance. For a NIMFA process `v` with initial
infection probabilities in `[0, 1]` and the NIMFA process `w` started from the all-ones vector,
for every `t ≥ 0` the prevalence satisfies `y(t; v) ≤ y(t; w) ≤ exp ((R₀ - 1) t)`. Consequently the
upper-transition time `T̄(r)` toward the steady-state prevalence `0` is finite and at most
`log (1 / r) / (1 - R₀)`: the set `accurateTimes G τ 0 r` is nonempty and its infimum is at most
this bound. -/
theorem_wanted nimfa_decay_below_threshold (G : SimpleGraph V) (τ : ℝ) (hτ : 0 < τ)
    (hR : basicReproductionNumber G τ < 1) (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    (∀ v w : ℝ → V → ℝ, IsNimfaSolution G τ v → IsNimfaSolution G τ w →
      (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) → (∀ i, w 0 i = 1) → ∀ t, 0 ≤ t →
        prevalence v t ≤ prevalence w t ∧
          prevalence w t ≤ Real.exp ((basicReproductionNumber G τ - 1) * t)) ∧
    (accurateTimes G τ 0 r).Nonempty ∧
    upperTransitionTime G τ 0 r ≤ Real.log (1 / r) / (1 - basicReproductionNumber G τ)

/-- **No uniform convergence time above the epidemic threshold** (Persoons–Sensi–Prasse–Van
Mieghem, Lemma 1). Let `G` be a finite graph and `τ > 0` an effective infection rate above the
epidemic threshold, `R₀ = τ λ₁(A) > 1`. Let `ySteady` be the steady-state prevalence, the common
limit of the prevalence of every NIMFA process whose initial infection probabilities all lie in
`(0, 1]`. For every time horizon `horizon` and every accuracy tolerance `r` with
`0 < r < ySteady`, there is a start `ε • u`, with `0 < ε ≤ 1` and `u` the all-ones vector, for
which the prevalence stays more than `r` away from `ySteady` at every time `t ∈ [0, horizon]`.
The hypotheses `hR` and `hySteady` state the source's setting and give `ySteady` its meaning;
the conclusion needs only `r < ySteady` and `τ > 0`, which follows from `hR`. -/
theorem_wanted nimfa_slow_start_above_threshold (G : SimpleGraph V) (τ : ℝ)
    (hR : 1 < basicReproductionNumber G τ) (ySteady : ℝ)
    (hySteady : ∀ v : ℝ → V → ℝ, IsNimfaSolution G τ v → (∀ i, v 0 i ∈ Ioc (0 : ℝ) 1) →
      Tendsto (prevalence v) atTop (𝓝 ySteady))
    (horizon r : ℝ) (hr₀ : 0 < r) (hr : r < ySteady) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ v : ℝ → V → ℝ, IsNimfaSolution G τ v → (∀ i, v 0 i = ε) →
      ∀ t, 0 ≤ t → t ≤ horizon → r < |prevalence v t - ySteady|

open Classical in
/-- **Prevalence on a regular graph at the epidemic threshold** (Persoons–Sensi–Prasse–Van
Mieghem, Lemma 8 of the appendix). Let `G` be a `d`-regular graph with `d ≥ 1` on a nonempty
finite vertex set, so that its NIMFA epidemic threshold is `1 / d`, and let `τ = 1 / d`. Then the
NIMFA process started from the all-ones vector has the same infection probability `1 / (1 + t)`
at every node, and its prevalence is `y(t) = 1 / (1 + t)`, for every `t ≥ 0`. -/
theorem_wanted nimfa_prevalence_regular_graph_at_threshold [Nonempty V] (G : SimpleGraph V)
    (d : ℕ) (hd : 1 ≤ d) (hG : G.IsRegularOfDegree d) (τ : ℝ) (hτ : τ = 1 / d)
    (v : ℝ → V → ℝ) (hv : IsNimfaSolution G τ v) (h0 : ∀ i, v 0 i = 1) :
    ∀ t, 0 ≤ t → (∀ i, v t i = 1 / (1 + t)) ∧ prevalence v t = 1 / (1 + t)

/-- **Upper-transition time of the complete graph at the epidemic threshold** (Persoons–Sensi–
Prasse–Van Mieghem). Let `G` be the complete graph on `N ≥ 2` nodes, with NIMFA epidemic threshold
`1 / (N - 1)`, let `τ = 1 / (N - 1)`, so `R₀ = 1`, and let `0 < r < 1`. With steady-state
prevalence `0`, the upper-transition time is finite: `(1 - r) / r` is the least time in
`accurateTimes G τ 0 r`, so that `T̄(r) = (1 - r) / r`. The source does not prove this equality.
Its Lemma 8 gives the prevalence `1 / (1 + t)` from the all-ones start, and its Eq. (11), derived
for every graph from its Conjectures 1 and 2, gives only `T̄(r) ≤ (1 - r) / r`. The equality here
follows from Lemma 8 and the monotonicity of NIMFA in the initial infection probabilities (the
source's Theorem 1, which it quotes from the literature without proof). -/
theorem_wanted nimfa_upperTransitionTime_complete_graph (hN : 2 ≤ Fintype.card V)
    (τ : ℝ) (hτ : τ = 1 / ((Fintype.card V : ℝ) - 1)) (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsLeast (accurateTimes (⊤ : SimpleGraph V) τ 0 r) ((1 - r) / r) ∧
      upperTransitionTime (⊤ : SimpleGraph V) τ 0 r = (1 - r) / r

end WantedExt.Biology.Epidemiology.NIMFAConvergenceTimeWanted
