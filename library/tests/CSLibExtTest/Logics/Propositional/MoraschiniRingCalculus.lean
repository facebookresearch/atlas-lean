/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.MoraschiniRingCalculus

open FirstOrder Cslib.Logic.Moraschini

private def x : Language.ring.Term ℕ := .var 0
private def y : Language.ring.Term ℕ := .var 1
private def z : Language.ring.Term ℕ := .var 2
private def u : Language.ring.Term ℕ := .var 3
private def w : Language.ring.Term ℕ := .var 4

example : commutativeRingRulePairs.length = 13 := rfl

-- A wrapped rule is available under simultaneous substitution.
example (σ : ℕ → Language.ring.Term ℕ) :
    commutativeRingHilbertCalculus {((w + u * ((x * y) * z)).subst σ)}
      ((w + u * (x * (y * z))).subst σ) := by
  refine ⟨(w + u * ((x * y) * z)).subst σ, by simp, .single ?_⟩
  exact ⟨w + u * ((x * y) * z), w + u * (x * (y * z)), Or.inl (.head _), σ, rfl, rfl⟩

-- The last pair is used in reverse, with no surrounding context.
example (σ : ℕ → Language.ring.Term ℕ) :
    commutativeRingHilbertCalculus {(x + y).subst σ} ((x + 1 * y).subst σ) := by
  refine ⟨(x + y).subst σ, by simp, .single ?_⟩
  refine ⟨x + y, x + 1 * y, Or.inr ?_, σ, rfl, rfl⟩
  simp [commutativeRingRulePairs, x, y]

example (t : Language.ring.Term ℕ) : ¬commutativeRingHilbertCalculus ∅ t := by
  rintro ⟨s, hs, _⟩
  exact hs
