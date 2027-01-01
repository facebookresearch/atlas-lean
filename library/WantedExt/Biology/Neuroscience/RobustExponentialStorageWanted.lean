/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.EnergyBased.Hopfield
public import MathlibExt.Probability.Decision.ExpectedImprovement
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Robust exponential storage of cliques in Hopfield networks

Neurons are the edges of the complete graph on `v` vertices, so a state is a graph and a
`k`-clique is a stored pattern. In the three-parameter family of weights, one parallel update
restores a `p`-corrupted clique with probability tending to one, which gives Hopfield networks
on `n = binom(2k, 2)` neurons storing all `binom(2k, k)` cliques of size `k` with the maximal
robustness index. The minimum probability flow objective is convex, characterizes the sets of
attractors, and over the sparse subfamily has a unique minimizer.

The dynamics here is the page's: a neuron turns on when its input exceeds its threshold and off
otherwise, so a tie sets it to zero. The repository's `Cslib.MachineLearning.Hopfield.step`
keeps the current bit at a tie, so it is not used for stability; `localField`,
`energyWithThreshold` and `Fair` are.

## Source

C. J. Hillar and N. M. Tran, "Robust exponential memory in Hopfield networks", *Journal of
Mathematical Neuroscience* 8 (2018), 1, doi:10.1186/s13408-017-0056-2: Background (Eqs. (2)–(5)),
Section 3 (Eqs. (6)–(8), Theorems 1–2) and Section 5 (Proposition 1, Corollary 1 and the proofs
of Theorems 1–2).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace WantedExt.Biology.Neuroscience.RobustExponentialStorageWanted

/-- An edge of the complete graph on `v` vertices. States of a clique network are graphs on
`v` vertices: one neuron per edge. -/
abbrev Edge (v : ℕ) : Type := {e : Finset (Fin v) // e.card = 2}

/-- The three-parameter clique weights, carried to neurons by a numbering `ι` of the edges:
`x` on two edges sharing one vertex, `y` on two disjoint edges, and `0` on the diagonal. -/
noncomputable def weights {v n : ℕ} (ι : Edge v ≃ Fin n) (x y : ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else if ((ι.symm i : Edge v).1 ∩ (ι.symm j : Edge v).1).card = 1
    then x else y

/-- The constant thresholds `θ_e = z`. -/
def thresholds (n : ℕ) (z : ℝ) : Fin n → ℝ := fun _ => z

/-- The state of the clique on the vertex set `K`: the edges inside `K` are on. -/
def cliqueState {v n : ℕ} (ι : Edge v ≃ Fin n) (K : Finset (Fin v)) : Fin n → Bool :=
  fun i => decide ((ι.symm i : Edge v).1 ⊆ K)

/-- One update attempt at neuron `i` in the convention of the page: the bit becomes `1` when the
input exceeds the threshold and `0` otherwise, so a tie sets it to `0`. (The repository's
`Cslib.MachineLearning.Hopfield.step` keeps the current bit at a tie instead.) -/
noncomputable def stepHT {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (i : Fin n)
    (w : Fin n → Bool) : Fin n → Bool :=
  Function.update w i (decide (U i < Cslib.MachineLearning.Hopfield.localField T w i))

/-- A state fixed by every single-neuron update of `stepHT`: an attractor in the page's sense. -/
def StableHT {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (w : Fin n → Bool) : Prop :=
  ∀ i, stepHT T U i w = w

/-- One parallel update: every neuron applies the rule of `stepHT` at once. -/
noncomputable def parallelUpdate {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ)
    (w : Fin n → Bool) : Fin n → Bool :=
  fun i => decide (U i < Cslib.MachineLearning.Hopfield.localField T w i)

/-- The law of one bit flip with probability `p`: notation for the law of a coin. -/
noncomputable abbrev flipLaw (p : ℝ) : Measure Bool :=
  MathlibExt.Probability.Decision.ExpectedImprovement.coin p

/-- The law of the independent flips of a `p`-corruption of an `n`-neuron state. -/
noncomputable def corruptionLaw (n : ℕ) (p : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n => flipLaw p

/-- The `p`-corruption of `w` by the flip pattern `f`. -/
def corrupt {n : ℕ} (w f : Fin n → Bool) : Fin n → Bool := fun i => xor (w i) (f i)

/-- `w` is `(1 - ε)`-tolerant to `p`-corruption: one parallel update carries the corrupted state
back to `w` with probability at least `1 - ε`. The source proves recovery in one parallel
update, which is what the page's theorem asserts. -/
def TolerantTo {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (w : Fin n → Bool)
    (p ε : ℝ) : Prop :=
  ENNReal.ofReal (1 - ε) ≤
    corruptionLaw n p {f | parallelUpdate T U (corrupt w f) = w}

/-- The family of networks `T k, U k` storing the state sets `X k` has robustness index at least
`α`: every corruption level below `α` is tolerated, to every accuracy, by all but finitely many
members of the family. This is a sufficient condition for the page's index
`α = lim_{ε → 0⁺} lim_{k → ∞} inf {α(X_k, ε), …}` to be at least `α`. -/
def RobustnessIndexAtLeast (nOf : ℕ → ℕ) (T : ∀ k, Fin (nOf k) → Fin (nOf k) → ℝ)
    (U : ∀ k, Fin (nOf k) → ℝ) (X : ∀ k, Set (Fin (nOf k) → Bool)) (α : ℝ) : Prop :=
  ∀ q < α, ∀ ε > 0, ∀ᶠ k in atTop, ∀ w ∈ X k, TolerantTo (T k) (U k) w q ε

/-- The clique states on `k` vertices, among the states of the edge network on `v` vertices. -/
def cliqueStates {v n : ℕ} (ι : Edge v ≃ Fin n) (k : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ K : Finset (Fin v), K.card = k ∧ w = cliqueState ι K}

/-- The clique states on `k` vertices, as a finite set of states. -/
noncomputable def cliqueFinset {v n : ℕ} (ι : Edge v ≃ Fin n) (k : ℕ) :
    Finset (Fin n → Bool) :=
  (Finset.univ.powersetCard k).image (cliqueState ι)

/-- The minimum probability flow objective of the page, for a finite set `X` of patterns:
`K(W, θ) = (1/|X|) ∑_{w ∈ X} ∑_{w' ∈ N(w)} exp ((E_w - E_{w'}) / 2)`, where `N(w)` is the set of
states at Hamming distance one from `w`. -/
noncomputable def mpf {n : ℕ} (X : Finset (Fin n → Bool)) (T : Fin n → Fin n → ℝ)
    (U : Fin n → ℝ) : ℝ :=
  (X.card : ℝ)⁻¹ * ∑ w ∈ X, ∑ e : Fin n,
    Real.exp ((Cslib.MachineLearning.Hopfield.energyWithThreshold T U w -
      Cslib.MachineLearning.Hopfield.energyWithThreshold T U
        (Function.update w e (!w e))) / 2)

/-- The single-flip energy change `ΔE_e = E_{w^(e)} - E_w`. -/
noncomputable def flipEnergy {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ)
    (w : Fin n → Bool) (e : Fin n) : ℝ :=
  Cslib.MachineLearning.Hopfield.energyWithThreshold T U (Function.update w e (!w e)) -
    Cslib.MachineLearning.Hopfield.energyWithThreshold T U w

/-- **One parallel update restores a corrupted clique** (the step toward Theorem 2 of the
source). Fix
`p ∈ [0, 1/2)`, take `v = 2k`, `y = 0`, `z = 1` and `x = (3 + 2p) / (4k(1 + 2p))`. For any
numbering of the edges and any choice of `k` of the `2k` vertices, the probability that one
parallel update carries the `p`-corrupted clique back to the clique tends to `1` as `k → ∞`, and
the family of clique networks has robustness index at least `p`.

Source: Hillar and Tran, Section 3 (the paragraph before Theorem 2) and Section 5 (proofs of
Theorems 1, 2). -/
theorem_wanted parallel_update_restores_corrupted_clique
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    (ι : ∀ k : ℕ, Edge (2 * k) ≃ Fin ((2 * k).choose 2))
    (K : ∀ k : ℕ, Finset (Fin (2 * k))) (hK : ∀ k, (K k).card = k) :
    let nOf : ℕ → ℕ := fun k => (2 * k).choose 2
    let x : ℕ → ℝ := fun k => (3 + 2 * p) / (4 * k * (1 + 2 * p))
    let T : ∀ k : ℕ, Fin (nOf k) → Fin (nOf k) → ℝ := fun k => weights (ι k) (x k) 0
    let U : ∀ k : ℕ, Fin (nOf k) → ℝ := fun k => thresholds (nOf k) 1
    Tendsto (fun k => corruptionLaw (nOf k) p
        {f | parallelUpdate (T k) (U k) (corrupt (cliqueState (ι k) (K k)) f) =
          cliqueState (ι k) (K k)}) atTop (𝓝 1) ∧
      RobustnessIndexAtLeast nOf T U (fun k => cliqueStates (ι k) k) p

/-- **Maximal robustness** (Theorem 2 of the source). For `0 < δ < 1/2` and
`p(k) = 1/2 - k^(δ - 1/2)`, the clique networks on `n = binom(2k, 2)` neurons with
`x = (3 + 2p(k)) / (4k(1 + 2p(k)))`, `y = 0` and `z = 1` store all cliques of size `k` with
robustness index at least `1/2`, hence exactly `1/2`, the largest possible.

Source: Hillar and Tran, Theorem 2 and its proof in Section 5. -/
theorem_wanted maximal_robustness_index_of_clique_networks
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (ι : ∀ k : ℕ, Edge (2 * k) ≃ Fin ((2 * k).choose 2)) :
    let nOf : ℕ → ℕ := fun k => (2 * k).choose 2
    let pseq : ℕ → ℝ := fun k => 1 / 2 - (k : ℝ) ^ (δ - 1 / 2)
    let x : ℕ → ℝ := fun k => (3 + 2 * pseq k) / (4 * k * (1 + 2 * pseq k))
    RobustnessIndexAtLeast nOf (fun k => weights (ι k) (x k) 0)
      (fun k => thresholds (nOf k) 1) (fun k => cliqueStates (ι k) k) (1 / 2)

/-- **The capacity of the clique networks.** On `n = binom(2k, 2)` neurons the number of stored
cliques is `binom(2k, k)`, which is asymptotically `2^(√(2n) + 3/4) / (n^(1/4) √π)`. The source
prints the exponent as `√(2n) + 1/4` (Eq. (1), Theorem 2), off by a factor `√2`. -/
theorem_wanted central_binomial_capacity_asymptotic :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (((2 * k).choose k : ℝ)))
      (fun k : ℕ => (2 : ℝ) ^ (Real.sqrt (2 * (((2 * k).choose 2 : ℕ) : ℝ)) + 3 / 4) /
        ((((2 * k).choose 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi))

/-- **The minimum probability flow objective is convex** in the weights and thresholds.

Source: Hillar and Tran, Background, after Eq. (5). -/
theorem_wanted mpf_convexOn (n : ℕ) (X : Finset (Fin n → Bool)) :
    ConvexOn ℝ univ fun TU : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => mpf X TU.1 TU.2

/-- **The objective characterizes the sets of attractors.** A finite set `X` of states consists
of attractors of some symmetric network, in the page's sense that every single-neuron update
fixes them, exactly when the objective can be made arbitrarily small over symmetric networks.

Source: Hillar and Tran, Background, after Eq. (5). -/
theorem_wanted mpf_small_iff_attractors (n : ℕ) (X : Finset (Fin n → Bool)) :
    (∃ T : Fin n → Fin n → ℝ, ∃ U : Fin n → ℝ, Matrix.IsSymm (Matrix.of T) ∧
        ∀ w ∈ X, StableHT T U w) ↔
      ∀ ε > 0, ∃ T : Fin n → Fin n → ℝ, ∃ U : Fin n → ℝ, Matrix.IsSymm (Matrix.of T) ∧
        mpf X T U < ε

/-- **The sparse minimizer and its robustness index.** On `v = 2k - 2` vertices, over the sparse
subfamily `(x, 0, z)` with `z > 0` fixed, the objective of the set of all `k`-cliques has the
unique minimizer `x = 2z / (3k - 5)`, and those networks store all `k`-cliques with robustness
index `1/4`.

Source: Hillar and Tran, Section 3 (Eq. (7) and Theorem 1) and Section 5 (Corollary 1, proofs
of Theorems 1, 2). -/
theorem_wanted sparse_minimizer_and_quarter_index
    (z : ℝ) (hz : 0 < z) (ι : ∀ j : ℕ, Edge (2 * j - 2) ≃ Fin ((2 * j - 2).choose 2)) :
    (∀ k : ℕ, 3 ≤ k →
      IsMinOn (fun q : ℝ => mpf (cliqueFinset (ι k) k) (weights (ι k) q 0)
          (thresholds ((2 * k - 2).choose 2) z)) univ (2 * z / (3 * k - 5)) ∧
        ∀ q : ℝ, IsMinOn (fun r : ℝ => mpf (cliqueFinset (ι k) k) (weights (ι k) r 0)
          (thresholds ((2 * k - 2).choose 2) z)) univ q → q = 2 * z / (3 * k - 5)) ∧
    RobustnessIndexAtLeast (fun j => (2 * j - 2).choose 2)
      (fun j => weights (ι j) (2 * z / (3 * j - 5)) 0)
      (fun j => thresholds ((2 * j - 2).choose 2) z)
      (fun j => cliqueStates (ι j) j) (1 / 4)

/-- **No minimizer over the full three-parameter family.** For the `k`-cliques on `2k - 2`
vertices the objective comes arbitrarily close to `0` over the three parameters `(x, y, z)` and
attains no minimum.

The source does not state or prove it; its sentence before Eq. (7) holds only on the sparse
subfamily `y = 0`. -/
theorem_wanted mpf_infimum_zero_no_minimizer
    (k : ℕ) (hk : 3 ≤ k) (ι : Edge (2 * k - 2) ≃ Fin ((2 * k - 2).choose 2)) :
    (∀ ε > 0, ∃ a b c : ℝ, mpf (cliqueFinset ι k) (weights ι a b)
        (thresholds ((2 * k - 2).choose 2) c) < ε) ∧
      ¬ ∃ abc : ℝ × ℝ × ℝ, IsMinOn (fun r : ℝ × ℝ × ℝ =>
        mpf (cliqueFinset ι k) (weights ι r.1 r.2.1)
          (thresholds ((2 * k - 2).choose 2) r.2.2)) univ abc

/-- **The gradient of the objective for one pattern.** With `Δw_e = 1 - 2 w_e` and the
single-flip energy change `ΔE_e` of `flipEnergy`, the partial derivative of `mpf {w}` in the
single entry `T_ef` is `(1/4)(Δw_e w_f exp(-ΔE_e/2) + w_e Δw_f exp(-ΔE_f/2))`, and in `U_e` it
is `-(1/2) Δw_e exp(-ΔE_e/2)`. Gradient descent therefore gives the page's local learning rule
`ΔU_e ∝ Δw_e exp(-ΔE_e/2)`, and its `ΔT_ef ∝ -w_f Δw_e exp(-ΔE_e/2)` is the part of the
derivative belonging to `e`, which is the source's Eq. (8) before its symmetrization of the
weights.

Source: Hillar and Tran, Section 3 (Eq. (8)). -/
theorem_wanted mpf_single_pattern_derivatives
    (n : ℕ) (w : Fin n → Bool) (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (e f : Fin n)
    (hef : e ≠ f) :
    HasDerivAt (fun t => mpf {w} (Function.update T e (Function.update (T e) f t)) U)
        (1 / 4 * ((1 - 2 * ((w e).toNat : ℝ)) * ((w f).toNat : ℝ) *
            Real.exp (-flipEnergy T U w e / 2) +
          ((w e).toNat : ℝ) * (1 - 2 * ((w f).toNat : ℝ)) *
            Real.exp (-flipEnergy T U w f / 2))) (T e f) ∧
      HasDerivAt (fun u => mpf {w} T (Function.update U e u))
        (-(1 / 2) * (1 - 2 * ((w e).toNat : ℝ)) * Real.exp (-flipEnergy T U w e / 2)) (U e)

end WantedExt.Biology.Neuroscience.RobustExponentialStorageWanted
