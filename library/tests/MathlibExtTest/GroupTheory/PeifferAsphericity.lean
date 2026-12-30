/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeifferAsphericity
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Tests for Peiffer asphericity

Each Peiffer move keeps the product of the sequence, so it maps identities among the relators to
identities. The empty sequence is an identity among any relators, and a presentation without
relators is Peiffer aspherical. On the letters $a$ and $b$, the sequence $(a, a^{-1})$ is an
identity among the single relator $a$, removed by one deletion; and for the two relators $a$ and
$b$, the identity $(a, b, (b^{-1} a b)^{-1}, b^{-1})$ is reduced to the empty sequence by an
exchange followed by two deletions.
-/

namespace MathlibExtTest.GroupTheory.PeifferAsphericity

open MathlibExt.GroupTheory.PeifferAsphericity

-- Each Peiffer move maps an identity among the relators to an identity among them.
example {α : Type*} {R l l' : List (FreeGroup α)} (h : PeifferMove R l l')
    (hl : IsIdentityAmongRelators R l) : IsIdentityAmongRelators R l' := by
  rw [isIdentityAmongRelators_iff] at hl ⊢
  refine ⟨?_, h.prod_eq.trans hl.2⟩
  cases h with
  | exchange l₁ l₂ s t =>
    intro x hx
    have hs := hl.1 s (by simp)
    have ht := hl.1 t (by simp)
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · exact hl.1 x (by simp [hx])
    · exact ht
    · obtain ⟨g, r, hr, e | e⟩ := isRelatorConjugate_iff.1 hs
      · exact isRelatorConjugate_iff.2 ⟨g * t, r, hr, Or.inl (by rw [e]; group)⟩
      · exact isRelatorConjugate_iff.2 ⟨g * t, r, hr, Or.inr (by rw [e]; group)⟩
    · exact hl.1 x (by simp [hx])
  | delete l₁ l₂ s t _ =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl.1 x (by simp [hx])
    · exact hl.1 x (by simp [hx])
  | insert l₁ l₂ s t hs ht _ =>
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · exact hl.1 x (by simp [hx])
    · exact hs
    · exact ht
    · exact hl.1 x (by simp [hx])

-- The empty sequence is an identity among any relators.
example {α : Type*} (R : List (FreeGroup α)) : IsIdentityAmongRelators R [] :=
  isIdentityAmongRelators_iff.2 ⟨by simp, by simp⟩

-- A presentation without relators is Peiffer aspherical.
example {α : Type*} : IsPeifferAspherical ([] : List (FreeGroup α)) :=
  isPeifferAspherical_nil

-- The letters `a = of 0` and `b = of 1`.
local notation "a" => FreeGroup.of (0 : Fin 2)
local notation "b" => FreeGroup.of (1 : Fin 2)

-- `(a, a⁻¹)` is an identity among the single relator `a`.
example : IsIdentityAmongRelators [a] [a, a⁻¹] := by
  refine isIdentityAmongRelators_iff.2 ⟨fun x hx => ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact isRelatorConjugate_iff.2 ⟨1, a, by simp, Or.inl (by simp)⟩
  · exact isRelatorConjugate_iff.2 ⟨1, a, by simp, Or.inr (by simp)⟩

-- One deletion removes it.
example : Relation.ReflTransGen (PeifferMove [a]) [a, a⁻¹] [] :=
  Relation.ReflTransGen.single (by simpa using PeifferMove.delete (R := [a]) [] [] a a⁻¹ (by simp))

-- For the relators `a` and `b`, `(a, b, (b⁻¹ a b)⁻¹, b⁻¹)` is an identity among them.
example : IsIdentityAmongRelators [a, b] [a, b, (b⁻¹ * a * b)⁻¹, b⁻¹] := by
  refine isIdentityAmongRelators_iff.2 ⟨fun x hx => ?_, by simp [mul_assoc]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact isRelatorConjugate_iff.2 ⟨1, a, by simp, Or.inl (by simp)⟩
  · exact isRelatorConjugate_iff.2 ⟨1, b, by simp, Or.inl (by simp)⟩
  · exact isRelatorConjugate_iff.2 ⟨b, a, by simp, Or.inr (by group)⟩
  · exact isRelatorConjugate_iff.2 ⟨1, b, by simp, Or.inr (by simp)⟩

-- An exchange followed by two deletions reduces it to the empty sequence.
example : Relation.ReflTransGen (PeifferMove [a, b]) [a, b, (b⁻¹ * a * b)⁻¹, b⁻¹] [] := by
  have h₁ : PeifferMove [a, b] [a, b, (b⁻¹ * a * b)⁻¹, b⁻¹]
      [b, b⁻¹ * a * b, (b⁻¹ * a * b)⁻¹, b⁻¹] := by
    simpa using PeifferMove.exchange (R := [a, b]) [] [(b⁻¹ * a * b)⁻¹, b⁻¹] a b
  have h₂ : PeifferMove [a, b] [b, b⁻¹ * a * b, (b⁻¹ * a * b)⁻¹, b⁻¹] [b, b⁻¹] := by
    simpa using PeifferMove.delete (R := [a, b]) [b] [b⁻¹] (b⁻¹ * a * b) (b⁻¹ * a * b)⁻¹
      (mul_inv_cancel _)
  have h₃ : PeifferMove [a, b] [b, b⁻¹] [] := by
    simpa using PeifferMove.delete (R := [a, b]) [] [] b b⁻¹ (mul_inv_cancel _)
  exact .head h₁ (.head h₂ (.single h₃))

end MathlibExtTest.GroupTheory.PeifferAsphericity
