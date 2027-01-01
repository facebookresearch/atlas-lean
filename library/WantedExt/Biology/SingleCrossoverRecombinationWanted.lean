/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.FiniteProductMarginal
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-! # Explicit solution for single-crossover recombination -/

@[expose] public section

namespace WantedExt.Biology.SingleCrossoverRecombinationWanted

open Convexity Finset ProbabilityTheory MathlibExt.Probability.FiniteProductMarginal

variable {n : ℕ} {X : Fin (n + 1) → Type*} [_hX : ∀ i, Fintype (X i)]

local notation "𝓟" => Finpartition (univ : Finset (Fin (n + 1)))

open Classical in
/-- **Explicit solution for single-crossover recombination.** On a nonempty finite line of
sites, the interval partitions correspond bijectively to sets of gaps: $\mathcal S(G)$ is
the interval partition whose neighbouring sites lie in different blocks exactly at the gaps
in $G$. Write $\mathcal A_k=\mathcal S(\{k\})$. The partition rates are nonnegative, and
only the single-cut partitions $\mathcal A_k$ may have positive rate. The finite allele
sets allow each block marginal of the initial law $\omega_0$ to be computed by a finite sum.

Starting from one block, the partitioning process assigns zero probability to noninterval
partitions. Given any cut set observed with positive probability, existing cuts persist and
each remaining gap $k$ independently stays uncut for a further time $t\ge 0$ with probability
$q_k(t)=\exp(-t\varrho(\mathcal A_k))$. In particular, the probability of cut set $G$ at
time $t$ from the one-block partition is
$w_t(G)=\bigl(\prod_{k\in G}(1-q_k(t))\bigr)\bigl(\prod_{k\notin G}q_k(t)\bigr)$.

Writing $R_{\mathcal C}(p)=\bigotimes_{B\in\mathcal C}p^B$ for the product of block
marginals, the mean of $R_{\mathcal C}(\omega_0)$ under the partitioning process is the
probability law $\omega_t=\sum_G w_t(G)R_{\mathcal S(G)}(\omega_0)$. It starts at
$\omega_0$ and solves the recombination equation, with a right derivative at zero.

Source: E. Baake and M. Baake, “Ancestral lines under recombination”, in
*Probabilistic Structures in Evolution* (2021), doi:10.4171/ECR/17-1/17; locations in
arXiv:2002.08658v1, §4, Corollary 4.2. -/
public theorem_wanted explicit_solution_of_single_crossover
    (p₀ : StdSimplex ℝ (∀ i, X i)) :
    let isInterval (C : 𝓟) : Prop :=
      ∀ B ∈ C.parts, Set.OrdConnected (B : Set (Fin (n + 1)))
    let cuts (C : 𝓟) : Finset (Fin n) :=
      univ.filter fun k : Fin n => C.part k.castSucc ≠ C.part k.succ
    let R (C : 𝓟) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
      ∏ B ∈ C.parts, marginalAt B p x
    ∃ e : Finset (Fin n) ≃ {C : 𝓟 // isInterval C},
      let S (G : Finset (Fin n)) : 𝓟 := (e G).1
      (∀ G, cuts (S G) = G) ∧
      ∀ (ρ : 𝓟 → ℝ) (_hρ : ∀ A, 0 ≤ ρ A)
          (_hsingle : ∀ A, 0 < ρ A → ∃ k : Fin n, A = S {k}),
        let Q : Matrix 𝓟 𝓟 ℝ := Matrix.of fun P T =>
          ∑ B ∈ P.parts, ∑ A : 𝓟, ρ A *
            ((if T.parts = P.parts.erase B ∪ (A.restrict (subset_univ B)).parts
              then 1 else 0) - (if T = P then 1 else 0))
        let a (t : ℝ) (C : 𝓟) : ℝ := ctmcTransition Q t ⊤ C
        let q (t : ℝ) (k : Fin n) : ℝ := Real.exp (-(t * ρ (S {k})))
        let w (t : ℝ) (G H : Finset (Fin n)) : ℝ :=
          if G ⊆ H then
            (∏ k ∈ H \ G, (1 - q t k)) * (∏ k ∈ Hᶜ, q t k)
          else 0
        let ω (t : ℝ) := ∑ C : 𝓟, a t C • R C p₀.weights
        ω 0 = p₀.weights ∧
          ∀ t : ℝ, 0 ≤ t →
            (∀ C : 𝓟, a t C = if isInterval C then w t ∅ (cuts C) else 0) ∧
            (∀ (u : ℝ) (G H : Finset (Fin n)), 0 ≤ u → 0 < a u (S G) →
              ctmcTransition Q t (S G) (S H) = w t G H) ∧
            ω t = (∑ G : Finset (Fin n), w t ∅ G • R (S G) p₀.weights) ∧
            (∀ x, 0 ≤ ω t x) ∧ (∑ x, ω t x = 1) ∧
            HasDerivWithinAt ω (∑ A : 𝓟, ρ A • (R A (ω t) - ω t)) (Set.Ici 0) t

end WantedExt.Biology.SingleCrossoverRecombinationWanted
