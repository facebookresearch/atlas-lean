/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PedigreePeeling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.StatisticalGenetics.PedigreePeeling`

A four-instruction straight-line program evaluates as expected; the empty program, and a program
whose one instruction reads a position that is not earlier, output zero. The likelihood of a
single founder is the sum over its genotype assignments of prior times penetrance, and the factor
of the child of a trio is its transmission term times its penetrance. In a trio the two parents
are adjacent in the moral graph, the child is adjacent to its parent pair in the marriage graph,
and one parent lies in the other's peeling cutset; two unrelated founders are not adjacent in the
moral graph, and no two individuals are adjacent in a marriage graph.
-/

@[expose] public section

open MathlibExt.Biology.StatisticalGenetics.Kinship
open Domains.Biology.StatisticalGenetics.PedigreePeeling

namespace DomainsTest.Biology.StatisticalGenetics.PedigreePeelingTest

/-! ### Straight-line programs -/

/-- The program that reads the input $x$, writes $2$, multiplies the two and adds $x$. -/
private def threeX : List (SLPInstr Unit) := [.input (), .const 2, .mul 0 1, .add 2 0]

/-- The program computes $x \cdot 2 + x$. -/
private theorem slpOutput_threeX (x : Unit → ℝ) : slpOutput threeX x = x () * 2 + x () := by
  simp [slpOutput, threeX, SLPInstr.value]

example : slpOutput threeX (fun _ => 5) = 15 := by
  rw [slpOutput_threeX]
  norm_num

example (x : Unit → ℝ) : slpOutput ([] : List (SLPInstr Unit)) x = 0 := by
  simp [slpOutput]

example (x : Unit → ℝ) : slpOutput [SLPInstr.add 0 0] x = 0 := by
  simp [slpOutput, SLPInstr.value]

/-! ### The pedigree likelihood -/

/-- A single founder. -/
private def oneFounder : Pedigree 1 where
  parents := fun _ => none
  parents_lt := by simp

example {γ : Type} [Fintype γ] (x : PedigreeParam 1 γ → ℝ) :
    pedigreeLikelihood oneFounder x =
      ∑ g : Fin 1 → γ, x (.founderPrior 0 (g 0)) * x (.penetrance 0 (g 0)) := by
  rw [pedigreeLikelihood]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- Founders $0$ (the father) and $1$ (the mother) and their child $2$. -/
private def trio : Pedigree 3 where
  parents := ![none, none, some ![0, 1]]
  parents_lt := by
    intro i g h k
    fin_cases i <;> simp at h <;> subst h <;> fin_cases k <;> decide

example {γ : Type} (x : PedigreeParam 3 γ → ℝ) (g : Fin 3 → γ) :
    likelihoodFactor trio x g 2 =
      x (.transmission (g 0) (g 1) (g 2)) * x (.penetrance 2 (g 2)) :=
  rfl

/-! ### Marriage and moral graphs -/

/-- The two parents of a trio are adjacent in its moral graph. -/
private theorem trio_moralGraph_adj : (moralGraph trio).Adj 0 1 := by
  rw [moralGraph, SimpleGraph.fromRel_adj]
  exact ⟨by decide, Or.inl ⟨2, ![0, 1], rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩

example : (marriageGraph trio).Adj (.inl 2) (.inr (0, 1)) := by
  rw [marriageGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl ⟨2, 0, 1, rfl, rfl, ⟨2, rfl⟩, Or.inr (Or.inr rfl)⟩⟩

example {n : ℕ} (P : Pedigree n) (i j : Fin n) : ¬ (marriageGraph P).Adj (.inl i) (.inl j) := by
  rw [marriageGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩⟩ <;> simp at h

/-- Two unrelated founders. -/
private def twoFounders : Pedigree 2 where
  parents := fun _ => none
  parents_lt := by simp

example : ¬ (moralGraph twoFounders).Adj 0 1 := by
  rw [moralGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩⟩ <;> simp [twoFounders] at h

/-! ### Peeling cutsets -/

example : (1 : Fin 3) ∈ peelingCutset trio (Equiv.refl _) 0 := by
  simp only [peelingCutset, Set.mem_setOf_eq, Equiv.refl_apply]
  exact ⟨by decide, .cons trio_moralGraph_adj .nil, by simp⟩

end DomainsTest.Biology.StatisticalGenetics.PedigreePeelingTest
