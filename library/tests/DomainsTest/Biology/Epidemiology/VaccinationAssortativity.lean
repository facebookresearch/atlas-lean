/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VaccinationAssortativity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the assortativity coefficient and coverage-preserving swaps

The coefficient is computed on small networks. Swapping two statuses is checked to keep the
number of vaccinated nodes on five nodes; the swap step is run on an example whose swap would leave
the domain of the coefficient, and is checked to keep the number of vaccinated nodes for any
statuses on four nodes.
-/

open Finset Domains.Biology.Epidemiology.VaccinationAssortativity

-- Two nodes of different types joined in both directions: every edge joins different types, and
-- the coefficient is `-1`.
example : assortativityCoefficient ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) id (by decide) =
    -1 := by
  rw [assortativityCoefficient_eq]
  simp only [Fin.sum_univ_two]
  rw [show #({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = 2 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.1 = 0 ∧ id p.2 = 0} = 0 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.1 = 1 ∧ id p.2 = 1} = 0 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.1 = 0} = 1 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.1 = 1} = 1 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.2 = 0} = 1 by decide,
    show #{p ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) | id p.2 = 1} = 1 by decide]
  norm_num

-- Edges that each join two nodes of the same type give the coefficient `1`.
example : assortativityCoefficient ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) id (by decide) =
    1 :=
  (assortativity_le_one_eq_one_iff_eq_zero _ _ _).2.1.mpr (by decide)

-- All four ordered pairs of two types: the types are mixed at random, and the coefficient is `0`.
example : assortativityCoefficient (univ : Finset (Fin 2 × Fin 2)) id (by decide) = 0 :=
  (assortativity_le_one_eq_one_iff_eq_zero _ _ _).2.2 (by decide)

-- Swapping the statuses of a vaccinated and an unvaccinated node keeps the number vaccinated.
example (τ : Fin 5 → Bool) (u v : Fin 5) :
    #{w | τ (Equiv.swap u v w) = true} = #{w | τ w = true} :=
  card_status_swap τ u v true

-- One edge `(0, 1)` on three nodes, with `0` and `2` vaccinated: swapping the statuses of `1` and
-- `2` would make the only edge join two vaccinated nodes, outside the domain of the coefficient, so
-- the step rejects the swap and keeps the statuses.
private abbrev oneEdge : Finset (Fin 3 × Fin 3) := {(0, 1)}

private abbrev status₀ : Fin 3 → Bool := ![true, false, true]

open Classical in
example (τ₁ : Fin 3 → Bool)
    (hstep : τ₁ = if ∃ h' : ∑ i, #{p ∈ oneEdge | (status₀ ∘ Equiv.swap 1 2) p.1 = i} *
        #{p ∈ oneEdge | (status₀ ∘ Equiv.swap 1 2) p.2 = i} < #oneEdge ^ 2,
        assortativityCoefficient oneEdge status₀ (by decide) <
          assortativityCoefficient oneEdge (status₀ ∘ Equiv.swap 1 2) h'
      then status₀ ∘ Equiv.swap 1 2 else status₀) :
    τ₁ = status₀ := by
  have hout : ¬ ∑ i, #{p ∈ oneEdge | (status₀ ∘ Equiv.swap 1 2) p.1 = i} *
      #{p ∈ oneEdge | (status₀ ∘ Equiv.swap 1 2) p.2 = i} < #oneEdge ^ 2 := by
    decide
  rw [hstep]
  exact ite_eq_right_iff.mpr fun ⟨h', _⟩ => absurd h' hout

-- The step keeps the number of vaccinated nodes whether or not it accepts the swap.
open Classical in
example (E : Finset (Fin 4 × Fin 4)) (τ : Fin 4 → Bool)
    (h : ∑ i, #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} < #E ^ 2) (u v : Fin 4)
    (τ₁ : Fin 4 → Bool)
    (hstep : τ₁ = if ∃ h' : ∑ i, #{p ∈ E | (τ ∘ Equiv.swap u v) p.1 = i} *
        #{p ∈ E | (τ ∘ Equiv.swap u v) p.2 = i} < #E ^ 2,
        assortativityCoefficient E τ h < assortativityCoefficient E (τ ∘ Equiv.swap u v) h'
      then τ ∘ Equiv.swap u v else τ) :
    #{w | τ₁ w = true} = #{w | τ w = true} :=
  (swap_step_card_eq_and_lt E τ h u v τ₁ hstep).1 true
