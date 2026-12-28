/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.TemporalDLLite
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Tests for the temporal description logic `T_US DL-Lite^N_bool`

Next time moves exactly one moment ahead, "some time in the future" ranges over the later
moments only, and "some time" ranges over all moments. Until is strict: a concept that holds
only now does not satisfy `⊤ U C` now. On the natural numbers, a local role relating each
element to its two successors gives `≥ 2 R` everywhere, `≥ 3 R` nowhere, and an inverse role
with no predecessor at `0`; a role with infinitely many successors satisfies every number
restriction. Rigid role names denote the same relation at all moments.
-/

set_option autoImplicit false

namespace CSLibExtTest.Logics.Modal.TemporalDLLite

open Cslib.Logic.Modal.TemporalDLLite

variable {Δ : Type} (I : Interpretation Δ)

/-- Next time is the concept one moment later. -/
example (C : Concept) (n : ℤ) : (Concept.nextTime C).interp I n = C.interp I (n + 1) := by
  ext x
  simp only [Concept.nextTime, Concept.interp, BasicConcept.interp, Set.mem_iUnion,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, Set.mem_Ioo, exists_prop]
  constructor
  · rintro ⟨k, hk, hx, hm⟩
    obtain rfl : k = n + 1 := by
      by_contra hne
      exact hm (n + 1) ⟨by omega, by omega⟩
    exact hx
  · intro hx
    exact ⟨n + 1, by omega, hx, fun m hm => by omega⟩

/-- `⊤` denotes the whole domain at every moment. -/
example (n : ℤ) : Concept.top.interp I n = Set.univ := by
  simp [Concept.top, Concept.interp, BasicConcept.interp]

/-- Some time in the future means at some strictly later moment. -/
theorem mem_sometimeFuture (C : Concept) (n : ℤ) (x : Δ) :
    x ∈ (Concept.sometimeFuture C).interp I n ↔ ∃ k > n, x ∈ C.interp I k := by
  simp [Concept.sometimeFuture, Concept.top, Concept.interp, BasicConcept.interp]

/-- Some time in the past means at some strictly earlier moment. -/
theorem mem_sometimePast (C : Concept) (n : ℤ) (x : Δ) :
    x ∈ (Concept.sometimePast C).interp I n ↔ ∃ k < n, x ∈ C.interp I k := by
  simp [Concept.sometimePast, Concept.top, Concept.interp, BasicConcept.interp]

/-- Some time means at some moment, earlier, now or later. -/
example (C : Concept) (n : ℤ) (x : Δ) :
    x ∈ (Concept.sometime C).interp I n ↔ ∃ k, x ∈ C.interp I k := by
  rw [Concept.sometime, mem_sometimeFuture]
  simp only [mem_sometimePast]
  constructor
  · rintro ⟨_, _, k, _, hx⟩
    exact ⟨k, hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨max n k + 1, by omega, k, by omega, hx⟩

/-- Rigid role names denote the same relation at all moments. -/
example (i : ℕ) (n m : ℤ) :
    (RoleName.rigidName i).interp I n = (RoleName.rigidName i).interp I m :=
  I.rigidRole_eq i n m

/-- On the natural numbers: the object names are the numbers, every concept name holds of
every element exactly at moment `0`, and every local and rigid role name relates each `x` to
`x + 1` and `x + 2`. -/
def twoSteps : Interpretation ℕ where
  object := id
  object_injective := fun _ _ h => h
  conceptName n _ := {_x | n = 0}
  localRole _ _ := {p | p.2 = p.1 + 1 ∨ p.2 = p.1 + 2}
  rigidRole _ _ := {p | p.2 = p.1 + 1 ∨ p.2 = p.1 + 2}
  rigidRole_eq _ _ _ := rfl

/-- Until is strict: `A₀` holds of every element at moment `0`, but `⊤ U A₀` holds of none
there, since `A₀` holds at no later moment. -/
example :
    (Concept.basic (.conceptName 0)).interp twoSteps 0 = Set.univ ∧
      (Concept.sometimeFuture (.basic (.conceptName 0))).interp twoSteps 0 = ∅ := by
  constructor
  · ext x
    simp [Concept.interp, BasicConcept.interp, twoSteps]
  · ext x
    simp only [mem_sometimeFuture, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, hx⟩
    simp only [Concept.interp, BasicConcept.interp, twoSteps, Set.mem_ofPred_eq] at hx
    omega

theorem successors_eq (x : ℕ) :
    {y | (x, y) ∈ (Role.name (.localName 0)).interp twoSteps 0} = {x + 1, x + 2} := by
  ext y
  simp [Role.interp, RoleName.interp, twoSteps]

/-- Every element has exactly two successors along `P₀`: it belongs to `≥ 2 P₀` but not to
`≥ 3 P₀`. -/
example (x : ℕ) :
    x ∈ (BasicConcept.atLeast 2 (.name (.localName 0))).interp twoSteps 0 ∧
      x ∉ (BasicConcept.atLeast 3 (.name (.localName 0))).interp twoSteps 0 := by
  have hcard : ({x + 1, x + 2} : Set ℕ).encard = 2 := Set.encard_pair (by omega)
  simp only [BasicConcept.interp, Set.mem_ofPred_eq, successors_eq, hcard]
  constructor
  · rfl
  · decide

/-- Along the inverse `P₀⁻`, the element `0` has no successor and `1` has one: `0` is not in
`∃P₀⁻` and `1` is. -/
example :
    (0 : ℕ) ∉ (Concept.existsRole (.inv (.localName 0))).interp twoSteps 0 ∧
      (1 : ℕ) ∈ (Concept.existsRole (.inv (.localName 0))).interp twoSteps 0 := by
  have h0 : {y | ((0 : ℕ), y) ∈ (Role.inv (.localName 0)).interp twoSteps 0} = ∅ := by
    ext y
    simp only [Role.interp, RoleName.interp, twoSteps, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    omega
  have h1 : {y | ((1 : ℕ), y) ∈ (Role.inv (.localName 0)).interp twoSteps 0} = {0} := by
    ext y
    simp only [Role.interp, RoleName.interp, twoSteps, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    omega
  simp only [Concept.existsRole, Concept.interp, BasicConcept.interp, Set.mem_ofPred_eq, h0, h1,
    Set.encard_empty, Set.encard_singleton]
  constructor
  · decide
  · rfl

/-- On the natural numbers, every local and rigid role name relates `x` to every `y ≥ x`. -/
def upwards : Interpretation ℕ where
  object := id
  object_injective := fun _ _ h => h
  conceptName _ _ := ∅
  localRole _ _ := {p | p.1 ≤ p.2}
  rigidRole _ _ := {p | p.1 ≤ p.2}
  rigidRole_eq _ _ _ := rfl

/-- With infinitely many successors, an element satisfies every number restriction. -/
example (q : ℕ+) (x : ℕ) (n : ℤ) :
    x ∈ (BasicConcept.atLeast q (.name (.rigidName 0))).interp upwards n := by
  have hinf : {y | (x, y) ∈ (Role.name (.rigidName 0)).interp upwards n}.Infinite := by
    have h : {y | (x, y) ∈ (Role.name (.rigidName 0)).interp upwards n} = Set.Ici x := by
      ext y
      simp [Role.interp, RoleName.interp, upwards]
    rw [h]
    exact Set.Ici_infinite x
  simp [BasicConcept.interp, hinf.encard_eq]

end CSLibExtTest.Logics.Modal.TemporalDLLite
