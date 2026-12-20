/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.PebblingUpperBound

/-!
# Tests for the resolution upper bounds on pebbling formulas

For a directed acyclic graph with a unique sink and in-degree at most $2$ (main's `Dag`) and a
non-constant Boolean function (main's `Block`), listing the clauses of the pebbling formula or of
the substituted pebbling formula gives formulas to which the bounds apply; by soundness they are
unsatisfiable; the page's statement yields one constant for all graphs; and the derivation step
refutes $x_0 \land \lnot x_0$ by one decision.
-/

namespace Cslib.Logic.LegacyPL.Pebbling.UpperBoundTests

open CNF

/-- Listing the clauses of a finite-set formula, each as a list of literals, represents it. -/
theorem image_toFinset_map_toList (F : Formula) :
    (F.toList.map Finset.toList).toFinset.image List.toFinset = F := by
  ext D
  simp

/-- For a directed acyclic graph with $n$ vertices, a unique sink and in-degree at most $2$, the
listed pebbling formula has a resolution refutation of at most $7n + 4$ lines, each of width at
most $3$. -/
example {n : ℕ} (G : Dag n) :
    ∃ π, IsResolutionRefutation (G.formula.toList.map Finset.toList) π ∧
      π.length ≤ 7 * n + 4 ∧ derivationWidth π ≤ 3 :=
  G.exists_refutation_formula _ (image_toFinset_map_toList _)

/-- For such a graph and a non-constant Boolean function $f$ of arity $\ell$, the listed
substituted pebbling formula has a resolution refutation of at most $2^{3\ell + 2} n$ lines, each
of width at most $3\ell$. -/
example {ℓ n : ℕ} (f : Block ℓ) (G : Dag n) :
    ∃ π, IsResolutionRefutation ((f.substitute G.formula).toList.map Finset.toList) π ∧
      π.length ≤ 2 ^ (3 * ℓ + 2) * n ∧ derivationWidth π ≤ 3 * ℓ :=
  f.exists_refutation_substitute G _ (image_toFinset_map_toList _)

/-- By soundness of resolution, the listed pebbling formula of such a graph is unsatisfiable. -/
example {n : ℕ} (G : Dag n) : ¬ CNFSat (G.formula.toList.map Finset.toList) := by
  obtain ⟨π, hπ, -, -⟩ := G.exists_refutation_formula _ (image_toFinset_map_toList _)
  exact not_cnfSat_of_isResolutionRefutation hπ

/-- One constant $C$ bounds the refutation size of the listed pebbling formulas of all such graphs
by $C n$, with every line of width at most $3$. -/
example : ∃ C : ℕ, ∀ (n : ℕ) (G : Dag n),
    ∃ π, IsResolutionRefutation (G.formula.toList.map Finset.toList) π ∧
      π.length ≤ C * n ∧ derivationWidth π ≤ 3 := by
  obtain ⟨⟨C, hC⟩, -⟩ := pebblingFormula_refutation_upper_bound
  exact ⟨C, fun n G => hC n G _ (image_toFinset_map_toList _)⟩

/-- Deciding $x_0$ derives the empty clause from $x_0 \land \lnot x_0$ in at most three lines. -/
example : ∃ σ : List CNFClause, IsResolutionDerivation [[(0, true)], [(0, false)]] σ ∧
    σ.length ≤ 3 ∧ [] ∈ σ := by
  obtain ⟨σ, hσ, hlen, -, D, hD, hfal⟩ := exists_derivation_falsified
    [[(0, true)], [(0, false)]] [0] [] [] (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun τ hτ => by
      rcases hτ 0 List.mem_cons_self with h | h
      · exact ⟨[(0, false)], by simp, by simpa using h⟩
      · exact ⟨[(0, true)], by simp, by simpa using h⟩)
  have hD' : D = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by simpa using hfal l hl
  exact ⟨σ, by simpa using hσ, by simpa using hlen, by simpa [hD'] using hD⟩

end Cslib.Logic.LegacyPL.Pebbling.UpperBoundTests
