/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Domination of event intensities in individual-based population models

A population of `n` individuals `I_1, …, I_n`, each an individual `I = (τ, x)` with birth date `τ`
and characteristics `x`, is the point measure `Z = ∑_k δ_{I_k}`. An event type whose individual
intensity is `λ(t, I)` (no interaction) has the global intensity `∑_k λ(t, I_k)`, and one whose
individual intensity is `∑_j W(t, I, I_j)` for a pairwise interaction kernel `W` has the global
intensity `∑_k ∑_j W(t, I_k, I_j)`.

## Main results

* `globalIntensity_le`: for every population of `n` individuals and every horizon `T`,
  * if `λ(t, I) ≤ λ̄` for all `t ∈ [0, T]` and all individuals `I`, then the global intensity
    without interaction is at most `λ̄ n` at every `t ∈ [0, T]`;
  * if `W(t, I, J) ≤ W̄` for all `t ∈ [0, T]` and all individuals `I, J`, then the global
    intensity with interaction is at most `W̄ n²` at every `t ∈ [0, T]`.
-/

public section

set_option autoImplicit false

open Set

namespace Domains.Biology.PopulationDynamics.IndividualBasedIntensities

/-- **Domination of the global event intensities of an individual-based population.** Let $X$ be
a set of characteristics, so that an individual $I = (\tau, x) \in \mathbb{R} \times X$ carries a
birth date $\tau$ and characteristics $x$. Let $I_1, \dots, I_n$ be a population of $n$
individuals, with point measure $Z = \sum_{k=1}^{n} \delta_{I_k}$, and let $T$ be a real horizon.

1. Let $\lambda(t, I)$ be a real individual event intensity, without interaction. If
   $\lambda(t, I) \le \bar\lambda$ for all $t \in [0, T]$ and all individuals $I$, then at every
   $t \in [0, T]$ the global intensity $\sum_{k=1}^{n} \lambda(t, I_k)$ is at most
   $\bar\lambda\, n$.
2. Let $W(t, I, J)$ be a real pairwise interaction kernel, so that the individual intensity of $I$
   is $\sum_{j=1}^{n} W(t, I, I_j)$. If $W(t, I, J) \le \bar W$ for all $t \in [0, T]$ and all
   individuals $I, J$, then at every $t \in [0, T]$ the global intensity
   $\sum_{k=1}^{n} \sum_{j=1}^{n} W(t, I_k, I_j)$ is at most $\bar W\, n^2$.

Source: as stated on the repository page [Exact thinning algorithm for individual-based population
models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/thinning-simulation-of-individual-based-population-models/exact-thinning-algorithm-for-individual-based-population-models.md),
which credits [D. Giorgi, S. Kaakai and V. Lemaire, *Efficient simulation of individual-based
population models* (intensity assumptions)][giorgi2023efficient] (not read; unverified). -/
theorem globalIntensity_le {X : Type*} {n : ℕ} (ind : Fin n → ℝ × X) (T : ℝ) :
    (∀ (lam : ℝ → ℝ × X → ℝ) (lamBar : ℝ), (∀ t ∈ Icc 0 T, ∀ I, lam t I ≤ lamBar) →
      ∀ t ∈ Icc 0 T, ∑ k, lam t (ind k) ≤ lamBar * n) ∧
    (∀ (W : ℝ → ℝ × X → ℝ × X → ℝ) (Wbar : ℝ), (∀ t ∈ Icc 0 T, ∀ I J, W t I J ≤ Wbar) →
      ∀ t ∈ Icc 0 T, ∑ k, ∑ j, W t (ind k) (ind j) ≤ Wbar * n ^ 2) := by
  refine ⟨fun lam lamBar hle t ht => ?_, fun W Wbar hle t ht => ?_⟩
  · have h := Finset.sum_le_card_nsmul Finset.univ (fun k => lam t (ind k)) lamBar
      fun k _ => hle t ht (ind k)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  · have hrow : ∀ k, ∑ j, W t (ind k) (ind j) ≤ n * Wbar := fun k => by
      have h := Finset.sum_le_card_nsmul Finset.univ (fun j => W t (ind k) (ind j)) Wbar
        fun j _ => hle t ht (ind k) (ind j)
      rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h := Finset.sum_le_card_nsmul Finset.univ (fun k => ∑ j, W t (ind k) (ind j)) (n * Wbar)
      fun k _ => hrow k
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    calc ∑ k, ∑ j, W t (ind k) (ind j) ≤ n * (n * Wbar) := h
      _ = Wbar * n ^ 2 := by ring

end Domains.Biology.PopulationDynamics.IndividualBasedIntensities
