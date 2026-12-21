/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.HMu

namespace Cslib.HMuWanted.Tests

private def paths : Assignment Unit 2 := fun p k => {_a | k = if p = 0 then 1 else 2}
private def start : Position 2 := fun p => if p = 0 then 0 else 1
private def env : Environment 2 := fun _ => ∅
private def both : SynchronousBody Unit 2 :=
  .neg (.disj (.neg (.atom () 0)) (.neg (.atom () 1)))

example : start ∈ (fixpointCalculus Unit).denote (.next 0 (.atom () 0)) paths env := by
  rw [Calculus.next_eq, Calculus.atom_eq]
  rfl

example : start ∉ (fixpointCalculus Unit).denote (.next 1 (.atom () 0)) paths env := by
  rw [Calculus.next_eq, Calculus.atom_eq]
  exact Nat.zero_ne_one

example : start ∈ (fixpointCalculus Unit).denote (Body.eventually 0 (.atom () 0)) paths env := by
  rw [Calculus.eventually_eq _ 2 0 (.atom () 0) paths env trivial, Calculus.atom_eq]
  exact ⟨1, rfl⟩

example : start ∉ (fixpointCalculus Unit).denote (Body.globally 0 (.atom () 0)) paths env := by
  rw [Calculus.globally_eq _ 2 0 (.atom () 0) paths env trivial, Calculus.atom_eq]
  exact fun h => Nat.zero_ne_one (h 0)

example : ¬ (Body.neg (.next 0 (.pred 0)) : Body Unit 2).positiveGuarded 0 true false := by
  simp [Body.positiveGuarded]

example : start ∈ (fixpointCalculus Unit).denote
    ((fixpointCalculus Unit).translate (.until (.neg (.atom () 1)) both)) paths env := by
  rw [Calculus.translate_eq]
  refine ⟨1, fun h => h.elim (fun h₀ => h₀ rfl) (fun h₁ => h₁ rfl), ?_⟩
  intro l hl
  have : l = 0 := Nat.lt_one_iff.mp hl
  subst l
  exact (by decide : (1 : ℕ) ≠ 2)

example : (fun _ => 0) ∉ (fixpointCalculus Unit).denote
    ((fixpointCalculus Unit).translate (.until (.neg (.atom () 1)) both)) paths env := by
  rw [Calculus.translate_eq]
  rintro ⟨k, hk, _⟩
  change ¬ ((¬ (0 : ℕ) + k = 1) ∨ ¬ (0 : ℕ) + k = 2) at hk
  classical
  simp only [Nat.zero_add, not_or, not_not] at hk
  exact (by decide : (1 : ℕ) ≠ 2) (hk.1.symm.trans hk.2)

end Cslib.HMuWanted.Tests
