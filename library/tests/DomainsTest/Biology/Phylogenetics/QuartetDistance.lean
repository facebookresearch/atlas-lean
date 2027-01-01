/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.QuartetDistance

/-! Tests for the action on labels and the boundary with just one free leaf. -/

namespace DomainsTest.Biology.Phylogenetics.QuartetDistance

open Domains.Biology.Phylogenetics.QuartetDistance
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

variable {k m : ℕ}

example (T : UnrootedBinaryTree (Fin k ⊕ Fin m)) (σ : Equiv.Perm (Fin m))
    (a : Fin k) (x : Fin m) :
    (completion T σ).label (.inl a) = T.label (.inl a) ∧
    (completion T σ).label (.inr x) = T.label (.inr (σ x)) := ⟨rfl, rfl⟩

example (T : UnrootedBinaryTree (Fin k ⊕ Fin m)) :
    minExp k m ≤ expectedDistance T ∧ expectedDistance T ≤ maxExp k m := by
  let hT : Nonempty (UnrootedBinaryTree (Fin k ⊕ Fin m)) := ⟨T⟩
  obtain ⟨hmin, hmax⟩ := extrema_attained k m
  exact ⟨hmin.2 ⟨T, rfl⟩, hmax.2 ⟨T, rfl⟩⟩

-- When the two pins are separated, both orders of the only free pair count.
example (T : UnrootedBinaryTree (Fin 2 ⊕ Fin 2))
    (h : ¬ DisplaysQuartet T (.inl 0) (.inl 1) (.inr 0) (.inr 1)) :
    separationProb T 0 1 = 1 := by
  classical
  have h' : ¬ DisplaysQuartet T (.inl 0) (.inl 1) (.inr 1) (.inr 0) := by
    rintro ⟨A, hA, ha, hb, hx, hy⟩
    exact h ⟨A, hA, ha, hb, hy, hx⟩
  have hp : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  unfold separationProb
  rw [hp]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const (by simp) 1)
  intro p hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl
  · exact ite_eq_right h
  · exact ite_eq_right h'

example (T : UnrootedBinaryTree (Fin k ⊕ Fin 1)) (a b : Fin k) :
    separationProb T a b = 0 := by
  have h : (Finset.univ : Finset (Fin 1)).offDiag = ∅ := by decide
  simp only [separationProb, h, Finset.expect_empty]

example (T : UnrootedBinaryTree (Fin k ⊕ Fin 1)) (a b c : Fin k)
    (h : DisplaysQuartet T (.inl a) (.inl b) (.inl c) (.inr 0)) :
    tripleProb T a b c = 1 := by
  unfold tripleProb
  rw [Finset.univ_unique, Finset.expect_singleton]
  exact ite_eq_left h

-- The two independent permutations must agree, so every displayed resolution matches.
example (T : UnrootedBinaryTree (Fin k ⊕ Fin 1)) : expectedDistance T = 0 := by
  classical
  refine Finset.expect_eq_zero fun σ _ => Finset.expect_eq_zero fun τ _ => ?_
  have hστ : σ = τ := Equiv.ext fun _ => Subsingleton.elim _ _
  rw [hστ]
  unfold distance quartetScore
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun ρ hρ => ?_
  exact ite_eq_left (Finset.mem_filter.mp hρ).2

end DomainsTest.Biology.Phylogenetics.QuartetDistance
