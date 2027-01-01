/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.StringConstraints.ChainFree

/-! # Tests for polarity, clause formation and cycles of variable occurrences -/

namespace Cslib.AutomatedReasoning.StringConstraints.Splitting

open Automata Logic.PL

private def silent : TapeAutomaton Bool 2 where
  State := Unit
  machine := { start := Set.univ, accept := Set.univ, Tr _ _ _ := True }

private def asynchronous : Proposition (Test Bool ℕ) := .atom (.rel ⟨silent, [], [0]⟩)

-- Length preservation is about transitions, not about a choice of assignment.
example : ¬ Admissible false asynchronous.neg := by
  intro h
  have hp : silent.LengthPreserving := h.1 rfl
  obtain ⟨a, ha⟩ := hp () (fun _ => none) () trivial 0
  cases ha

example : Admissible false asynchronous.neg.neg := by
  simp [Admissible, asynchronous]

private def neXY : Proposition (Test Bool ℕ) := .neg (.atom (.equation [0] [1]))

-- The two strict length cases have no positions; the complement keeps both terms.
example : ((dnf false neXY).map fun c => (relations c).length) = [0, 0, 1] := rfl

-- A single letter is different from the empty word, even though the complement of
-- the diagonal alone cannot read this pair.
example : HoldsDNF (fun i => if i = 0 then [true] else []) (dnf false neXY) := by
  have h : Admissible false neXY := ⟨fun _ => TapeAutomaton.diagonal_lengthPreserving, trivial⟩
  rw [dnf_correct _ _ _ h]
  change ¬ (Test.equation [0] [1]).Holds (fun (i : ℕ) => if i = 0 then [true] else [])
  rw [Test.holds_equation_iff]
  decide

-- A conjunction with two alternatives distributes without dropping any clauses.
example : (dnf false (.and neXY (.or asynchronous asynchronous))).length = 6 := rfl

-- Membership and arithmetic have semantics but do not contribute graph positions.
private def emptyWord : NA.FinAcc Unit Bool where
  start := Set.univ
  accept := Set.univ
  Tr _ _ _ := False

private def sideTests : List (Test Bool ℕ) :=
  [.mem emptyWord [], .ge (.add (.const (-2)) (.len [0, 0])) (.const 0)]

example : relations sideTests = [] := rfl

example : HoldsDNF (fun _ => [true]) [sideTests] := by
  refine ⟨sideTests, by simp, ?_⟩
  simp only [sideTests, List.forall_mem_cons]
  exact ⟨⟨(), trivial, (), trivial, .refl⟩, le_refl (0 : ℤ), by simp⟩

private def xx : RelAtom Bool ℕ := ⟨.diagonal Bool, [0], [0]⟩
private def leftX : Position [xx] := ⟨0, false, (0 : Fin 1)⟩
private def rightX : Position [xx] := ⟨0, true, (0 : Fin 1)⟩

-- The opposing occurrence itself cannot also be the target of the edge it witnesses.
example : ¬ Edge leftX rightX := by
  rintro ⟨⟨i, side, k⟩, ⟨hi, hs⟩, hne, _⟩
  change 0 = i at hi
  subst i
  cases side with
  | false => exact hs rfl
  | true =>
    have hk : k = (0 : Fin 1) := Fin.eq_zero k
    subst k
    exact hne rfl

-- The occurrence on the opposite side witnesses a one-edge chain, which is benign.
private theorem loop : IsChain (↑[leftX] : Cycle (Position [xx])) := by
  refine ⟨by simp, (Cycle.chain_singleton _ _).mpr ?_⟩
  exact ⟨rightX, ⟨rfl, by decide⟩, fun e => Bool.noConfusion (congrArg Position.right e), rfl⟩

example : Benign (↑[leftX] : Cycle (Position [xx])) := by
  refine ⟨loop, false, ?_⟩
  simp only [Cycle.mem_coe_iff, List.mem_singleton, forall_eq]
  exact ⟨rfl, rfl, TapeAutomaton.diagonal_lengthPreserving⟩

example : ¬ ChainFree (α := Bool) (X := ℕ) ⟨.atom (.rel xx), by simp [Admissible]⟩ := by
  intro h
  exact h [.rel xx] (by simp [dnf]) _ loop

-- In x = ε the sole position has no opposing position, hence not even a loop.
private def emptyRight : RelAtom Bool ℕ := ⟨.diagonal Bool, [0], []⟩

example : ChainFree (α := Bool) (X := ℕ) ⟨.atom (.rel emptyRight), by simp [Admissible]⟩ := by
  intro c hc
  obtain rfl : c = [.rel emptyRight] := by simpa [dnf] using hc
  change ∀ z : Cycle (Position [emptyRight]), ¬ IsChain z
  have left (p : Position [emptyRight]) : p.right = false := by
    obtain ⟨i, side, k⟩ := p
    have hi : i = 0 := Fin.eq_zero i
    subst i
    cases side with
    | false => rfl
    | true => exact Fin.elim0 k
  have noEdge (p q : Position [emptyRight]) : ¬ Edge p q := by
    rintro ⟨r, hop, _⟩
    exact hop.2 ((left p).trans (left r).symm)
  intro z
  induction z with
  | nil => exact fun h => h.1 rfl
  | cons p l _ =>
    intro h
    have hc := (Cycle.chain_coe_cons _ _ _).mp h.2
    cases l with
    | nil => exact noEdge p p (List.isChain_pair.mp hc)
    | cons q _ => exact noEdge p q (List.isChain_cons_cons.mp hc).1

-- Repeating x = y produces a mixed-side cycle through two distinct constraint indices.
private def xy : RelAtom Bool ℕ := ⟨.diagonal Bool, [0], [1]⟩
private def firstX : Position [xy, xy] := ⟨0, false, (0 : Fin 1)⟩
private def secondY : Position [xy, xy] := ⟨1, true, (0 : Fin 1)⟩

example : ¬ WeaklyChaining (α := Bool) (X := ℕ)
    ⟨.and (.atom (.rel xy)) (.atom (.rel xy)), by simp [Admissible]⟩ := by
  have e : Edge firstX secondY := by
    refine ⟨⟨0, true, (0 : Fin 1)⟩, ⟨rfl, by decide⟩, fun h => ?_, rfl⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Position.index h)
  have e' : Edge secondY firstX := by
    refine ⟨⟨1, false, (0 : Fin 1)⟩, ⟨rfl, by decide⟩, fun h => ?_, rfl⟩
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Position.index h)
  have hz : IsChain (↑[firstX, secondY] : Cycle (Position [xy, xy])) := by
    exact ⟨by simp, List.isChain_cons_cons.mpr ⟨e, List.isChain_pair.mpr e'⟩⟩
  intro h
  have hb : Benign (↑[firstX, secondY] : Cycle (Position [xy, xy])) :=
    h [.rel xy, .rel xy] (by simp [dnf, distribute]) _ hz
  obtain ⟨_, side, hs⟩ := hb
  have a : false = side := (hs firstX (by simp)).1
  have b : true = side := (hs secondY (by simp)).1
  exact Bool.noConfusion (a.trans b.symm)

end Cslib.AutomatedReasoning.StringConstraints.Splitting
