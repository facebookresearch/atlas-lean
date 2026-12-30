/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.StructuralSubtyping

/-!
# Tests for structural subtyping

The single nullary constructor unfolds to its own square.
-/

set_option autoImplicit false

noncomputable section

namespace Cslib.Languages.LambdaCalculus.StructuralSubtyping.Tests

private def lang : FirstOrder.Language.{0, 0} :=
  ⟨fun p => PLift (p = 0), fun _ => Empty⟩

private def loop {p n : ℕ} : NamedType lang p n :=
  .func (l := 0) ⟨rfl⟩ Fin.elim0

private def sig : Signature lang where
  finite := by
    refine Finite.of_surjective (fun _ : Unit => ⟨0, ⟨rfl⟩⟩) ?_
    rintro ⟨p, ⟨hp⟩⟩
    cases hp
    exact ⟨(), rfl⟩
  body _ := .prod loop loop

/-- The recursive comparison closes after a named and a structural rule. -/
example : (subtyping sig).1 0 loop loop := by
  let R : Relations lang :=
    ⟨fun _ a b => a = loop ∧ b = loop,
      fun _ a b => a = .prod loop loop ∧ b = .prod loop loop⟩
  have h : R ≤ rules sig R := by
    constructor
    · rintro n a b ⟨rfl, rfl⟩
      change _ = StructuralType.prod loop loop ∧ _ = StructuralType.prod loop loop
      constructor <;> unfold sig loop <;>
        simp only [StructuralType.instantiate, FirstOrder.Language.Term.subst] <;>
        congr 2 <;> exact Subsingleton.elim _ _
    · rintro n a b ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  exact ((isGreatest_subtyping sig).2 h).1 0 _ _ ⟨rfl, rfl⟩

/-- A free variable substituted under a binder stays distinct from the bound variable. -/
example :
    (StructuralType.all (.var (.inl 0)) : StructuralType lang 1 0).instantiate
      (fun _ => .var (.inr 0) : Fin 1 → NamedType lang 0 1) = .all (.var (.inr 1)) := rfl

/-- A record may forget its last field. -/
example : (subtyping sig).2 0 (.record {3} (fun _ => loop)) (.record ∅ (fun _ => loop)) := by
  rw [subtyping_eq]
  exact ⟨Finset.empty_subset _, fun j => (Finset.notMem_empty _ j.property).elim⟩

/-- An empty variant may gain an alternative. -/
example : (subtyping sig).2 0 (.variant ∅ (fun _ => loop)) (.variant {3} (fun _ => loop)) := by
  rw [subtyping_eq]
  exact ⟨Finset.empty_subset _, fun i => (Finset.notMem_empty _ i.property).elim⟩

/-- Even with no labels, a record and a variant have different shapes. -/
example : ¬ (subtyping sig).2 0 (.record ∅ (fun _ => loop)) (.variant ∅ (fun _ => loop)) := by
  rw [subtyping_eq]
  exact id

private def x : NamedType lang 0 1 := .var (.inr 0)

/-- The two binders introduce a shared variable, which compares with itself. -/
example : (subtyping sig).2 0 (.all x) (.all x) := by
  rw [subtyping_eq]
  change (subtyping sig).1 1 x x
  rw [subtyping_eq]
  rfl

/-- A universal and an existential with the same body still fail to compare. -/
example : ¬ (subtyping sig).2 0 (.all x) (.ex x) := by
  rw [subtyping_eq]
  exact id

private def asymmetric : Relations lang :=
  ⟨fun _ a b => a = loop ∧ b ≠ loop, ⊥⟩

/-- With a one-way premise relation the domain reverses but the result stays covariant. -/
example : structuralRule asymmetric (.arrow x loop) (.arrow loop x) ∧
    ¬ structuralRule asymmetric (.arrow loop x) (.arrow x loop) := by
  exact ⟨⟨⟨rfl, by intro h; cases h⟩, ⟨rfl, by intro h; cases h⟩⟩, fun h => h.1.2 rfl⟩

end Cslib.Languages.LambdaCalculus.StructuralSubtyping.Tests
