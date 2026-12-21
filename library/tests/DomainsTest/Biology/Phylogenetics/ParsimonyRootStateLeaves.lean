/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves

/-! # Tests for the leaves needed to fix a maximum parsimony root state

* With two states, the leaves needed for an unambiguous root state are the Fibonacci numbers
  $1, 2, 3, 5, 8$ on the trees of heights $0$ to $4$.
* With four states, $f_2 = 2$, $f_3 = 3$ and $f_5 = f_3 + f_2 = 5$; a root set of two states on the
  tree of height $3$ needs as many leaves in state $a$ as $\{a\}$ on the tree of height $2$.
* With ten states, $f_{12} = 5$ and $f_7 + f_6 = 6$: the printed recursion of Herbst and Fischer's
  Main Theorem 2 gives 6 where the kernel computation gives 5.
* On the full binary tree of height $3$, Fitch's root set is the set of maximum parsimony root
  states.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.ParsimonyRootStateLeaves

open Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open Finset

-- Two states: the Fibonacci numbers.
example :
    minLeaves false 0 {false} = 1 ∧ minLeaves false 1 {false} = 2 ∧
      minLeaves false 2 {false} = 3 ∧ minLeaves false 3 {false} = 5 ∧
      minLeaves false 4 {false} = 8 := by
  have hS : Fintype.card Bool = 2 * 1 := rfl
  obtain ⟨h0, -, h2, -⟩ := minLeaves_singleton_initial false
  obtain ⟨h1, h2', -⟩ := h2 1 hS
  have hf1 : minLeaves false 1 {false} = 2 := h1 1 le_rfl le_rfl
  have hfib := (minLeaves_singleton_two_four false).1 rfl
  have hf3 : minLeaves false 3 {false} = 5 := by
    rw [hfib 2 (by norm_num), h2', hf1]
    norm_num
  refine ⟨h0, hf1, h2', hf3, ?_⟩
  rw [hfib 3 (by norm_num), hf3, h2']
  norm_num

-- Four states: the initial values, Main Theorem 2 at height 4, and the reduction of a root set of
-- two states.
example :
    minLeaves (0 : Fin 4) 2 {0} = 2 ∧ minLeaves (0 : Fin 4) 3 {0} = 3 ∧
      minLeaves (0 : Fin 4) 5 {0} = 5 ∧
      minLeaves (0 : Fin 4) 3 {0, 1} = minLeaves (0 : Fin 4) 2 {0} := by
  have hS : Fintype.card (Fin 4) = 2 * 2 := rfl
  obtain ⟨h2, h3, -⟩ := (minLeaves_singleton_initial (0 : Fin 4)).2.2.1 2 hS
  have hf2 : minLeaves (0 : Fin 4) 2 {0} = 2 := h2 2 (by norm_num) le_rfl
  refine ⟨hf2, h3, ?_, ?_⟩
  · rw [(minLeaves_singleton_two_four (0 : Fin 4)).2 rfl 4 le_rfl]
    simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, h3, hf2]
    norm_num
  · exact (minLeaves_succ_eq (0 : Fin 4) 2 (A := {0, 1}) (B := {0}) (i := 2) le_rfl (by norm_num)
      (by simp) (by simp) (by decide) (by decide)).1

-- Ten states: the printed recursion of Herbst and Fischer's Main Theorem 2 gives 6 where the
-- kernel computation gives 5.
example : minLeaves (0 : Fin 10) 12 {0} = 5 ∧
    minLeaves (0 : Fin 10) 7 {0} + minLeaves (0 : Fin 10) 6 {0} = 6 := by
  obtain ⟨h12, h7, h6⟩ := (minLeaves_singleton_values (0 : Fin 10)).2.2.1 rfl
  refine ⟨h12, ?_⟩
  rw [h7, h6]
  norm_num

-- On the tree of height 3, every state of Fitch's root set is a maximum parsimony root state.
example (σ : (Fin 3 → Bool) → Fin 4) (s : Fin 4) (hs : s ∈ (fitch σ (fullTree 3)).1) (s' : Fin 4) :
    sankoff σ (fullTree 3) s ≤ sankoff σ (fullTree 3) s' := by
  rw [fitch_fullTree_eq_optimal] at hs
  simp only [mem_filter, mem_univ, true_and] at hs
  exact hs s'

end DomainsTest.Biology.Phylogenetics.ParsimonyRootStateLeaves
