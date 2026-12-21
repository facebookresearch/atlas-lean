/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.NestedDataLTL

namespace Cslib.LTL.NestedData.Tests

private abbrev A := Fin 2
private abbrev PF := PositionFormula Bool A
private abbrev CF := ClassFormula Bool A

private instance : Fact (Freeze.IsTreeQuasiOrder A) :=
  ⟨fun _ a b => le_total a b⟩

-- At position one the leaf value stays eight, but the ancestor changes from seven to nine.
private def sample : Word Bool A ℕ :=
  .finite (n := 3) (fun i =>
    ({p | (p = false ∧ (i.val = 0 ∨ i.val = 3)) ∨ (p = true ∧ i.val = 2)},
      fun a => if a = 0 then (if i.val = 1 then 9 else 7) else 8))

private def p0 : sample.Position := ⟨0, by change 0 < 4; decide⟩
private def p1 : sample.Position := ⟨1, by change 1 < 4; decide⟩
private def p2 : sample.Position := ⟨2, by change 2 < 4; decide⟩
private def p3 : sample.Position := ⟨3, by change 3 < 4; decide⟩
private def r : Freeze.PartialValuation A ℕ := sample.datum p0 1

private def root (a : A) : Set.Iic a := ⟨0, Fin.zero_le a⟩

private theorem root_le (a : A) (b : Set.Iic a) : root a ≤ b := Fin.zero_le b.val

private theorem not_class_mid : ¬ sample.InClass r p1 := by
  rintro ⟨x, e, he⟩
  have hem : e (root r.root) = root x := by
    apply le_antisymm ?_ (root_le x _)
    have h := e.monotone (root_le r.root (e.symm (root x)))
    exact (e.apply_symm_apply (root x)) ▸ h
  have hd := he (root r.root)
  rw [hem] at hd
  change (7 : ℕ) = 9 at hd
  exact (by decide : (7 : ℕ) ≠ 9) hd

private theorem class_end : sample.InClass r p2 :=
  ⟨1, OrderIso.refl _, fun a => by
    change (if (a.val : A) = 0 then 7 else 8) = if (a.val : A) = 0 then 7 else 8
    rfl⟩

private theorem class_start : sample.InClass r p0 :=
  ⟨1, Freeze.PartialValuation.equivalence.refl _⟩

private theorem next_class : sample.IsNextInClass r p0 p2 := by
  refine ⟨⟨by decide, class_end⟩, ?_⟩
  intro j hj
  change p0 < j ∧ sample.InClass r j at hj
  change p2.val ≤ j.val
  by_contra h
  have hpos : j.val = 1 := by
    have hlo : 0 < j.val := hj.1
    change ¬ 2 ≤ j.val at h
    omega
  have he : j = p1 := Subtype.ext hpos
  exact not_class_mid (he ▸ hj.2)

private theorem prev_class : sample.IsPrevInClass r p2 p0 := by
  refine ⟨⟨by decide, class_start⟩, ?_⟩
  intro j hj
  change j < p2 ∧ sample.InClass r j at hj
  change j.val ≤ 0
  by_contra h
  have hpos : j.val = 1 := by
    have hhi : j.val < 2 := hj.1
    omega
  have he : j = p1 := Subtype.ext hpos
  exact not_class_mid (he ▸ hj.2)

-- Local next and previous skip the changed ancestor, unlike whole-word moves.
example : (ClassFormula.next (.position (.atom true)) : CF).SatisfiesAt sample p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨p2, next_class, Or.inr ⟨rfl, rfl⟩⟩

example : (ClassFormula.prev (.position (.atom false)) : CF).SatisfiesAt sample p2 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨p0, prev_class, Or.inl ⟨rfl, Or.inl rfl⟩⟩

-- There is a later class position with the desired atom, but local next cannot skip p2.
example : sample.InClass r p3 ∧
    (ClassFormula.position (.atom false) : CF).SatisfiesAt sample p3 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨⟨1, OrderIso.refl _, fun _ => rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩

example : ¬ (ClassFormula.next (.position (.atom false)) : CF).SatisfiesAt sample p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  rintro ⟨j, hj, hfalse⟩
  have he : j = p2 := le_antisymm (hj.2 next_class.1) (next_class.2 hj.1)
  subst j
  change (false = false ∧ (2 = 0 ∨ 2 = 3)) ∨ (false = true ∧ 2 = 2) at hfalse
  simp at hfalse

-- A negative offset can reach zero, but the valuation was captured before moving.
example : (PositionFormula.bindClass 1 (-1) (.not (.check 1)) : PF).SatisfiesAt sample p1 := by
  simp only [PositionFormula.SatisfiesAt]
  refine ⟨p0, rfl, ?_⟩
  intro h
  exact not_class_mid ⟨1, h⟩

-- No position exists for a negative result, even when the class body otherwise holds.
example : ¬ (PositionFormula.bindClass 1 (-1) (.check 1) : PF).SatisfiesAt sample p0 := by
  simp only [PositionFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  change (j.val : ℤ) = -1 at hj
  omega

-- The final position is a legal target, but shifting one position beyond it fails.
example : (PositionFormula.bindClass 1 1 (.check 1) : PF).SatisfiesAt sample p2 := by
  simp only [PositionFormula.SatisfiesAt]
  exact ⟨p3, rfl, OrderIso.refl _, fun _ => rfl⟩

example : ¬ (PositionFormula.bindClass 1 1 (.not (.position (.atom true))) : PF).SatisfiesAt
    sample p3 := by
  simp only [PositionFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  have hbound := j.property
  change j.val < 4 at hbound
  change (j.val : ℤ) = 3 + 1 at hj
  omega

-- A local until with an immediate witness need not satisfy its left operand at all.
example : ClassFormula.SatisfiesAt sample (.until (.position (.atom true))
    (.position (.atom false))) p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨p0, le_rfl, class_start, Or.inl ⟨rfl, Or.inl rfl⟩,
    fun j h₁ h₂ _ => (not_lt_of_ge h₁ h₂).elim⟩

-- Position past is allowed in the future fragment, but embedded class past is not.
example : (PositionFormula.prev (.atom true) : PF).InFragment .future := by
  simp only [PositionFormula.InFragment]

example : ¬ ClassFormula.InFragment .future
    (.position (.bindClass 1 0 (.prev (.check 1))) : CF) := by
  simp only [ClassFormula.InFragment, PositionFormula.InFragment]
  exact fun h => ClassDirection.noConfusion h.1

private def forever : Word Bool A ℕ := .infinite ⟨fun _ => (Set.univ, fun _ => 0)⟩

example : (PositionFormula.next (.atom true) : PF).Models forever := by
  simp only [PositionFormula.Models, PositionFormula.SatisfiesAt]
  exact ⟨⟨1, trivial⟩, rfl, Set.mem_univ _⟩

private inductive Branch where
  | left
  | right

private instance : PartialOrder Branch where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private instance (a : Branch) : Unique (Set.Iic a) where
  default := ⟨a, rfl⟩
  uniq x := Subtype.ext x.property

private def branches : Word Unit Branch ℕ := .finite (n := 1) (fun i =>
  (∅, fun a => match a with
    | .left => if i.val = 0 then 7 else 9
    | .right => if i.val = 0 then 9 else 7))

-- The downsets need not have the same attribute name; equal singleton vectors match.
example : PositionFormula.SatisfiesAt branches
    (.bindClass .left 1 (.check .right)) branches.first := by
  simp only [PositionFormula.SatisfiesAt]
  let j : branches.Position := ⟨1, by change 1 < 2; decide⟩
  refine ⟨j, rfl, ?_⟩
  let e := OrderIso.ofUnique (Set.Iic Branch.right) (Set.Iic Branch.left)
  refine ⟨e, fun a => ?_⟩
  have hr : a.val = Branch.right := a.property
  have hl : (e a).val = Branch.left := (e a).property
  change (match a.val with | .left => 9 | .right => 7) =
    (match (e a).val with | .left => 7 | .right => 9)
  rw [hr, hl]

-- All class positions in the sample are 0, 2 or 3, and position 1 has no true proposition.
private theorem sample_positions (j : sample.Position) : j = p0 ∨ j = p1 ∨ j = p2 ∨ j = p3 := by
  obtain ⟨n, hn⟩ := j
  change n < 4 at hn
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))
  | n + 4, hn => omega

private theorem false_at_zero : false ∈ (sample.letter p0).1 :=
  .inl ⟨rfl, .inl rfl⟩

private theorem true_at_two : true ∈ (sample.letter p2).1 :=
  .inr ⟨rfl, rfl⟩

private theorem false_at_three : false ∈ (sample.letter p3).1 :=
  .inl ⟨rfl, .inr rfl⟩

private theorem not_true_at_one : true ∉ (sample.letter p1).1 := by
  change ¬ ((true = false ∧ (1 = 0 ∨ 1 = 3)) ∨ (true = true ∧ 1 = 2))
  decide

private theorem not_true_at_zero : true ∉ (sample.letter p0).1 := by
  change ¬ ((true = false ∧ (0 = 0 ∨ 0 = 3)) ∨ (true = true ∧ 0 = 2))
  decide

private theorem not_false_at_one : false ∉ (sample.letter p1).1 := by
  change ¬ ((false = false ∧ (1 = 0 ∨ 1 = 3)) ∨ (false = true ∧ 1 = 2))
  decide

private theorem not_false_at_two : false ∉ (sample.letter p2).1 := by
  change ¬ ((false = false ∧ (2 = 0 ∨ 2 = 3)) ∨ (false = true ∧ 2 = 2))
  decide

-- From p3, the past class step cannot jump over p2 to p0.
example : ¬ (ClassFormula.prev (.position (.atom false)) : CF).SatisfiesAt sample p3 r := by
  simp only [ClassFormula.SatisfiesAt]
  rintro ⟨j, hj, hatom⟩
  have hlo : 2 ≤ j.val := hj.2 ⟨by decide, class_end⟩
  have hhi : j.val < 3 := hj.1.1
  have he : j = p2 := Subtype.ext (by change j.val = 2; omega)
  exact not_false_at_two (he ▸ hatom)

-- Missing neighbors are failures, not evaluations at the current position.
example : ¬ (ClassFormula.prev (.check 1) : CF).SatisfiesAt sample p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  exact Nat.not_lt_zero _ hj.1.1

example : ¬ (ClassFormula.next (.check 1) : CF).SatisfiesAt sample p3 r := by
  simp only [ClassFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  have h₁ : 3 < j.val := hj.1.1
  have h₂ : j.val < 4 := j.property
  omega

-- The offset can cross a nonmatching position in either direction.
example :
    (PositionFormula.bindClass 1 (-1) (.position (.atom true)) : PF).SatisfiesAt sample p3 := by
  simp only [PositionFormula.SatisfiesAt]
  exact ⟨p2, rfl, true_at_two⟩

example : (PositionFormula.bindClass 1 2 (.position (.atom false)) : PF).SatisfiesAt sample p1 := by
  simp only [PositionFormula.SatisfiesAt]
  exact ⟨p3, rfl, false_at_three⟩

private def noAtom : PF := .and (.not (.atom true)) (.not (.atom false))

private theorem no_atom_not_in_class (j : sample.Position) (hj : sample.InClass r j) :
    ¬ (true ∉ (sample.letter j).1 ∧ false ∉ (sample.letter j).1) := by
  rcases sample_positions j with rfl | rfl | rfl | rfl
  · exact fun h => h.2 false_at_zero
  · exact False.elim (not_class_mid hj)
  · exact fun h => h.1 true_at_two
  · exact fun h => h.2 false_at_three

-- The sole position with neither atom is not a class witness in either direction.
example : ¬ (ClassFormula.until (.check 1) (.position noAtom) : CF).SatisfiesAt sample p0 r := by
  simp only [noAtom, ClassFormula.SatisfiesAt]
  rintro ⟨j, _, hj, hno, _⟩
  exact no_atom_not_in_class j hj hno

example : ¬ (ClassFormula.since (.check 1) (.position noAtom) : CF).SatisfiesAt sample p3 r := by
  simp only [noAtom, ClassFormula.SatisfiesAt]
  rintro ⟨j, _, hj, hno, _⟩
  exact no_atom_not_in_class j hj hno

-- Conversely, an out-of-class position need not satisfy the left operand.
example :
    (ClassFormula.until (.check 1) (.position (.atom true)) : CF).SatisfiesAt sample p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  refine ⟨p2, by decide, class_end, true_at_two, fun k _ hlt hk => ?_⟩
  rcases sample_positions k with rfl | rfl | rfl | rfl
  · exact Freeze.PartialValuation.equivalence.refl _
  · exact (not_class_mid hk).elim
  · exact (lt_irrefl _ hlt).elim
  · exact ((by decide : ¬ p3 < p2) hlt).elim

example :
    (ClassFormula.since (.check 1) (.position (.atom false)) : CF).SatisfiesAt sample p2 r := by
  simp only [ClassFormula.SatisfiesAt]
  refine ⟨p0, by decide, class_start, false_at_zero, fun k hlt hle hk => ?_⟩
  rcases sample_positions k with rfl | rfl | rfl | rfl
  · exact (lt_irrefl _ hlt).elim
  · exact (not_class_mid hk).elim
  · exact ⟨OrderIso.refl _, fun _ => rfl⟩
  · exact ((by decide : ¬ p3 ≤ p2) hle).elim

-- Non-strict witnesses, with the left operand excluded from the witness position.
example :
    (ClassFormula.until (.check 1) (.position (.atom false)) : CF).SatisfiesAt sample p3 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨p3, le_rfl, ⟨1, OrderIso.refl _, fun _ => rfl⟩, false_at_three,
    fun k hlo hhi _ => (not_lt_of_ge hlo hhi).elim⟩

example :
    (ClassFormula.since (.check 1) (.position (.atom true)) : CF).SatisfiesAt sample p2 r := by
  simp only [ClassFormula.SatisfiesAt]
  exact ⟨p2, le_rfl, class_end, true_at_two, fun k hlo hhi _ => (not_lt_of_ge hhi hlo).elim⟩

example :
    ¬ (ClassFormula.since (.check 1) (.position (.atom true)) : CF).SatisfiesAt sample p0 r := by
  simp only [ClassFormula.SatisfiesAt]
  rintro ⟨j, hj, _, htrue, _⟩
  have hle : j.val ≤ 0 := hj
  have he : j = p0 := Subtype.ext (Nat.eq_zero_of_le_zero hle)
  exact not_true_at_zero (he ▸ htrue)

-- Whole-word navigation uses the adjacent index, and its boundaries are also strict.
example : (PositionFormula.prev (.atom true) : PF).SatisfiesAt sample p3 := by
  simp only [PositionFormula.SatisfiesAt]
  exact ⟨p2, rfl, true_at_two⟩

example : ¬ (PositionFormula.prev (.atom false) : PF).SatisfiesAt sample p0 := by
  simp only [PositionFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  have he : j.val + 1 = 0 := hj
  omega

example : ¬ (PositionFormula.next (.not (.atom true)) : PF).SatisfiesAt sample p3 := by
  simp only [PositionFormula.SatisfiesAt]
  rintro ⟨j, hj, _⟩
  have he : j.val = 3 + 1 := hj
  have hb : j.val < 4 := j.property
  omega

example : (PositionFormula.since (.not (.atom true)) (.atom false) : PF).SatisfiesAt sample p1 := by
  simp only [PositionFormula.SatisfiesAt]
  refine ⟨p0, by decide, false_at_zero, fun k h₀ h₁ => ?_⟩
  have hlo : 0 < k.val := h₀
  have hhi : k.val ≤ 1 := h₁
  have he : k = p1 := Subtype.ext (by change k.val = 1; omega)
  subst k
  exact not_true_at_one

example : ¬ (PositionFormula.since (.atom true) (.atom false) : PF).SatisfiesAt sample p2 := by
  simp only [PositionFormula.SatisfiesAt]
  rintro ⟨j, hj, hfalse, hmid⟩
  rcases sample_positions j with rfl | rfl | rfl | rfl
  · exact not_true_at_one (hmid p1 (by decide) (by decide))
  · exact not_false_at_one hfalse
  · exact not_false_at_two hfalse
  · exact (by decide : ¬ p3 ≤ p2) hj

example : (PositionFormula.since (.atom true) (.atom false) : PF).SatisfiesAt sample p0 := by
  simp only [PositionFormula.SatisfiesAt]
  exact ⟨p0, le_rfl, false_at_zero, fun k hlo hhi => (not_lt_of_ge hhi hlo).elim⟩

example : ¬ (PositionFormula.atom true : PF).Models sample := by
  simp only [PositionFormula.Models, PositionFormula.SatisfiesAt]
  exact not_true_at_zero

example : (PositionFormula.atom false : PF).Satisfiable ℕ := by
  refine ⟨sample, ?_⟩
  simp only [PositionFormula.Models, PositionFormula.SatisfiesAt]
  exact false_at_zero

-- Class navigation in the other direction is rejected, even below position binders.
example : ¬ (ClassFormula.next (.check 1) : CF).InFragment .past := by
  simp [ClassFormula.InFragment]

example : ¬ (ClassFormula.until (.check 1) (.check 1) : CF).InFragment .past := by
  simp [ClassFormula.InFragment]

example : ¬ (ClassFormula.since (.check 1) (.check 1) : CF).InFragment .future := by
  simp [ClassFormula.InFragment]

example : (ClassFormula.since (.check 1) (.prev (.check 1)) : CF).InFragment .past := by
  simp [ClassFormula.InFragment]

example : (ClassFormula.until (.check 1) (.next (.check 1)) : CF).InFragment .future := by
  simp [ClassFormula.InFragment]

example :
    ¬ (PositionFormula.bindClass 1 0 (.until (.check 1) (.check 1)) : PF).InFragment .past := by
  simp [PositionFormula.InFragment, ClassFormula.InFragment]

-- A local step, not just an explicit check, may find a tuple at a different root.
example : PositionFormula.SatisfiesAt branches
    (.bindClass .left 0 (.next (.check .right))) branches.first := by
  simp only [PositionFormula.SatisfiesAt]
  let j : branches.Position := ⟨1, by change 1 < 2; decide⟩
  let e := OrderIso.ofUnique (Set.Iic Branch.right) (Set.Iic Branch.left)
  have hc : (branches.datum j .right).Equivalent (branches.datum branches.first .left) := by
    refine ⟨e, fun a => ?_⟩
    have hr : a.val = Branch.right := a.property
    have hl : (e a).val = Branch.left := (e a).property
    change (match a.val with | .left => 9 | .right => 7) =
      (match (e a).val with | .left => 7 | .right => 9)
    rw [hr, hl]
  have hj : branches.IsNextInClass (branches.datum branches.first .left) branches.first j := by
    refine ⟨⟨by decide, .right, Freeze.PartialValuation.equivalence.symm hc⟩, fun k hk => ?_⟩
    have h : 0 < k.val := hk.1
    exact h
  exact ⟨branches.first, rfl, j, hj, hc⟩

end Cslib.LTL.NestedData.Tests
