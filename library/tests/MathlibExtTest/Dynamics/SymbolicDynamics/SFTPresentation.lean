/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import MathlibExt.Dynamics.SymbolicDynamics.SFTPresentation

open SymbolicDynamics.GroupSubshift

namespace SymbolicDynamics.GroupSubshift.Tests

private abbrev C3 := Multiplicative (ZMod 3)

private def allLetters (G : Type*) [Group G] [Finite G] : GeneratingAlphabet G G where
  val := id
  closure_eq_top := by rw [Set.range_id, Subgroup.closure_univ]
  symmetric s := ⟨s⁻¹, rfl⟩

/-- Word evaluation multiplies letters in order, not in reverse, in the permutation group on
three symbols. The two transpositions do not commute. -/
example : (allLetters (Equiv.Perm (Fin 3))).evalWord [Equiv.swap 0 1, Equiv.swap 1 2] =
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
  simp [GeneratingAlphabet.evalWord, allLetters]

private def alphabet : Finset ℕ := {0, 1}
private abbrev Colour := (↑alphabet : Set ℕ)
private def off : Colour := ⟨0, by decide⟩
private def on : Colour := ⟨1, by decide⟩

private def contradicts : WordPattern C3 Colour where
  support := {[], [1]}
  colour w := if w.val = [] then off else on

private theorem contradicts_never_occurs (x : C3 → Colour) (g : C3) :
    ¬ contradicts.AppearsAt (allLetters C3) x g := by
  let u : (↑contradicts.support : Set (List C3)) := ⟨[], by simp [contradicts]⟩
  let v : (↑contradicts.support : Set (List C3)) := ⟨[1], by simp [contradicts]⟩
  apply contradicts.not_appearsAt_of_conflict (allLetters C3) x g (u := u) (v := v)
  · simp [GeneratingAlphabet.evalWord, allLetters, u, v]
  · change (if ([] : List C3) = [] then off else on) ≠ (if [1] = ([] : List C3) then off else on)
    simp only [List.cons_ne_nil, ite_false]
    decide

/-- Forbidding a word pattern that contradicts itself imposes no constraint on the full shift. -/
example : ((SFTPresentation.mk alphabet [contradicts]).toSubshift (allLetters C3)).carrier =
    Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _ p hp g
    obtain rfl := List.mem_singleton.mp hp
    exact contradicts_never_occurs x g

private def forbidOff : WordPattern C3 Colour where
  support := {[]}
  colour _ := off

-- Use the other colour as the default so that a wrong default at the constrained site fails.
private instance : Inhabited Colour := ⟨on⟩

/-- The projection drops incompatible assignments at the same group element. -/
example : contradicts.toGroupPattern (allLetters C3) = none := by
  classical
  have h : ¬ ∃ x, contradicts.AppearsAt (allLetters C3) x 1 := by
    rintro ⟨x, hx⟩
    exact contradicts_never_occurs x 1 hx
  simp only [WordPattern.toGroupPattern, dite_eq_right h]

/-- The projection of the empty-word constraint keeps exactly the identity and its colour. -/
example : ∃ q, forbidOff.toGroupPattern (allLetters C3) = some q ∧
    q.support = {1} ∧ q.config 1 = off := by
  classical
  have h : ∃ x, forbidOff.AppearsAt (allLetters C3) x 1 :=
    ⟨fun _ => off, fun _ => rfl⟩
  let y := Classical.choose h
  have hy : forbidOff.AppearsAt (allLetters C3) y 1 := Classical.choose_spec h
  have hcolour : y 1 = off := by
    simpa [GeneratingAlphabet.evalWord, forbidOff] using
      hy ⟨[], by simp [forbidOff]⟩
  have hs : @Finset.image (List C3) C3 (Classical.decEq C3)
      (allLetters C3).evalWord forbidOff.support = {1} := by
    simp [forbidOff, GeneratingAlphabet.evalWord]
  refine ⟨SymbolicDynamics.FullShift.Pattern.fromConfig y {1}, ?_, rfl, ?_⟩
  · simp only [WordPattern.toGroupPattern, dite_eq_left h, hs, y]
  · simp only [SymbolicDynamics.FullShift.Pattern.fromConfig, Finset.mem_singleton_self,
      ite_true, hcolour]

/-- Unlike an impossible pattern, an ordinary one-letter constraint excludes an actual point. -/
example : (fun _ : C3 => off) ∉
    ((SFTPresentation.mk alphabet [forbidOff]).toSubshift (allLetters C3)).carrier := by
  intro h
  exact h forbidOff (List.mem_singleton_self _) 1 (fun _ => rfl)

/-- The same presentation admits the constant configuration in the other colour. -/
example : (fun _ : C3 => on) ∈
    ((SFTPresentation.mk alphabet [forbidOff]).toSubshift (allLetters C3)).carrier := by
  intro p hp g h
  obtain rfl := List.mem_singleton.mp hp
  have hne : on ≠ off := by decide
  exact hne (h ⟨[], by simp [forbidOff]⟩)

/-- At the identity, the left shift reads coordinate two, not coordinate one, on a group of
order three. -/
example : leftShift (Multiplicative.ofAdd (1 : ZMod 3)) (fun g => g) 1 =
    Multiplicative.ofAdd (2 : ZMod 3) := by decide

/-- The empty-carrier construction does not require an inhabited alphabet. -/
example : ((SFTPresentation.mk ∅ [WordPattern.empty]).toSubshift (allLetters C3)).carrier = ∅ :=
  SFTPresentation.forbidden_emptyPattern_carrier _ _

end SymbolicDynamics.GroupSubshift.Tests
