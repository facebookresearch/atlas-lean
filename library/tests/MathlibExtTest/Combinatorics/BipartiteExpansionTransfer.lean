/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BipartiteExpansionTransfer

/-! # A side identification whose forward adjacency is not symmetric

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.1, p. 121. The numerical diagnostics here
use one stationary and two clockwise labels on three positions, with permuted reverse labels.
They distinguish left expansion from two-sided symmetrization without assuming simplicity. -/

open Finset MathlibExt.Combinatorics MathlibExt.Combinatorics.BipartiteTransfer

private abbrev Three := Fin 3
private def shift (k : Three) := if k = 0 then Equiv.refl Three else finRotate 3
private def relabel := Equiv.swap (0 : Three) 1
private def ports : Three × Three ≃ Three × Three where
  toFun p := (shift p.2 p.1, relabel p.2)
  invFun p := ((shift (relabel.symm p.2)).symm p.1, relabel.symm p.2)
  left_inv := by rintro ⟨x, k⟩; simp
  right_inv := by rintro ⟨x, k⟩; simp

private abbrev standard := identify ports (Equiv.refl Three)
private abbrev cover := tagged ports

example : cover.rot (.inl 0, 1) = (.inr 1, 0) ∧ cover.rot (.inr 1, 0) = (.inl 0, 1) := by
  decide +kernel

example : neighbors (fun p ↦ (ports p).1) {0} = {0, 1} ∧
    neighbors (fun p ↦ (ports p).1) {1} = {1, 2} ∧
    neighbors (fun p ↦ (standard.rot p).1) {0} = {0, 1, 2} := by decide +kernel

-- Real parallel multiplicities: two loops (one of each direction), two clockwise and two back.
example : (univ.filter fun i : Three ⊕ Three ↦ (standard.rot (0, i)).1 = 0).card = 2 ∧
    (univ.filter fun i : Three ⊕ Three ↦ (standard.rot (0, i)).1 = 1).card = 2 ∧
    (univ.filter fun i : Three ⊕ Three ↦ (standard.rot (0, i)).1 = 2).card = 2 := by decide +kernel

private lemma left_expands : Expands (fun p ↦ (ports p).1) 1 2 := by
  have h : ∀ S : Finset Three, S.card ≤ 1 →
      2 * S.card ≤ (neighbors (fun p ↦ (ports p).1) S).card := by
    decide +kernel
  intro S hs; exact_mod_cast h S (by exact_mod_cast hs)

example : Fintype.card (Three ⊕ Three) = 6 ∧ Expands (fun p ↦ (standard.rot p).1) 1 2 := by
  simpa using identify_expansion ports (Equiv.refl Three) left_expands

-- A nonidentity identification still preserves the cutoff and expansion factor.
example : Expands (fun p ↦ ((identify ports (finRotate 3)).rot p).1) 1 2 :=
  (identify_expansion ports (finRotate 3) left_expands).2

private def allPorts : List (Three × Three) :=
  List.ofFn (fun i : Fin 9 ↦ (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩))

example : (reverseTable ports allPorts).2 = 9 ∧
    ((reverseTable ports allPorts).1.lookup (1, 0)) = some (0, 1) := by decide +kernel
