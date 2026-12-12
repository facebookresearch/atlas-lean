/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChaseImplication
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Tests for join-dependency implication and lossless decomposition

Variables are in `ℕ`. Every case chases `jdTableau ⟨tri⟩ _ x y` with `x b = b` and
`y i b = 3 * (i + 1) + b`: with `0 → 1` one fd step puts the summary among the rows, so the
decomposition is lossless; with no dependencies the tableau is terminal without its summary,
so the decomposition is lossy; with `⋈[tri]` itself and no functional dependencies one jd step
adds the summary.
-/

namespace Cslib.Databases.TableauChase.ImplicationTests

open Cslib.Databases Cslib.Databases.TableauChase

/-- The decomposition of three attributes into the schemes `{0, 1}`, `{1, 2}` and `{0, 2}`. -/
def tri : List (Finset (Fin 3)) := [{0, 1}, {1, 2}, {0, 2}]

/-- The functional dependency `0 → 1` over three attributes. -/
def fd01 : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩}

/-- Distinguished variables for the `tri` tableau: the identity into `ℕ`. -/
private def x : Fin 3 → ℕ := fun b => b

/-- Nondistinguished variables for the `tri` tableau. -/
private def y : Fin tri.length → Fin 3 → ℕ := fun i b => 3 * ((i : ℕ) + 1) + (b : ℕ)

/-- The schemes of `tri` cover all three attributes. -/
private theorem hltri : (⟨tri⟩ : JD (Fin 3)).IsOver Finset.univ := by
  simp only [JD.IsOver]
  decide

/-- With `0 → 1`, the decomposition `tri` is lossless (decided by the chase test). -/
example : LosslessDecomposition ℕ fd01 tri := by
  have hxy : Function.Injective (Sum.elim x
      fun p : Fin tri.length × Fin 3 => y p.1 p.2) := by
    unfold Function.Injective
    decide
  have hstep : ChaseStep fd01 ∅ (jdTableau ⟨tri⟩ hltri x y) _ :=
    ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 5]) (v := ![0, 10, 2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨q', hq', hmem⟩ : ∃ q', Relation.ReflTransGen (ChaseStep fd01 ∅)
      (jdTableau ⟨tri⟩ hltri x y) q' ∧ q'.summary ∈ q'.rows :=
    ⟨_, Relation.ReflTransGen.single hstep, by decide⟩
  have himp : ImpliesJD ℕ Finset.univ fd01 ∅ ⟨tri⟩ :=
    impliesJD_of_summary_mem (J := ∅) (by simp) hltri hxy hq' hmem
  exact (losslessDecomposition_iff_impliesJD hltri).mpr himp

/-- With no dependencies, the decomposition `tri` is lossy (decided by the chase test). -/
example : ¬ LosslessDecomposition ℕ ∅ tri := by
  have hxy : Function.Injective (Sum.elim x
      fun p : Fin tri.length × Fin 3 => y p.1 p.2) := by
    unfold Function.Injective
    decide
  have ht : IsTerminal (∅ : Finset (FD (Fin 3))) (∅ : Finset (JD (Fin 3)))
      (jdTableau ⟨tri⟩ hltri x y) := by
    intro q' h
    cases h with
    | fd hf _ _ _ _ _ => exact Finset.notMem_empty _ hf
    | jd hj _ _ => exact Finset.notMem_empty _ hj
  have hmem : (jdTableau ⟨tri⟩ hltri x y).summary ∉ (jdTableau ⟨tri⟩ hltri x y).rows := by
    decide
  rw [losslessDecomposition_iff_summary_mem (Function.Embedding.refl ℕ) hltri hxy
    Relation.ReflTransGen.refl ht]
  exact hmem

/-- With the join dependency `⋈[tri]` and no functional dependencies, one jd step adds the
summary to the `tri` tableau, so the chase test proves the (trivial) implication of `⋈[tri]`. -/
example : ImpliesJD ℕ Finset.univ (∅ : Finset (FD (Fin 3))) {⟨tri⟩} ⟨tri⟩ := by
  have hxy : Function.Injective (Sum.elim x
      fun p : Fin tri.length × Fin 3 => y p.1 p.2) := by
    unfold Function.Injective
    decide
  have hstep : ChaseStep (∅ : Finset (FD (Fin 3))) {⟨tri⟩} (jdTableau ⟨tri⟩ hltri x y) _ :=
    ChaseStep.jd (j := ⟨tri⟩) (u := x) (Finset.mem_singleton_self _) (by decide) (by decide)
  have hJ : ∀ j' ∈ ({⟨tri⟩} : Finset (JD (Fin 3))), j'.IsOver Finset.univ := by
    simpa using hltri
  exact impliesJD_of_summary_mem hJ hltri hxy (Relation.ReflTransGen.single hstep)
    (by decide)

end Cslib.Databases.TableauChase.ImplicationTests
