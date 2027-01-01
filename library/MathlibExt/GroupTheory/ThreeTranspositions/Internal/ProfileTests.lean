/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.MaskBounds

/-!
# Improving a lower bound with negative information

For a third point on a line, we know some labels it must commute with and some
it cannot commute with. Expand the positive part under reflections. A forbidden
trace in a smaller chart forces an extra mark, which we can move by any of the
already marked reflections. The tree terminates either in a contradiction or at
a specified lower bound of the profile search.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Bounds

/- The reflection of a marked label transports incidence in either direction.
The `avoid` condition forbids a short list of traces on every translate of the base. -/
public structure Local (s : Search) (small : List Nat) (P : Nat → Prop) : Prop where
  bounded : ∀ g i, i < s.n → s.a g i < s.n
  back : ∀ g, P g → ∀ i < s.n, P (s.a g i) → P i
  avoid : ∀ w, ∀ m ∈ small, ¬ Exact (P ∘ act s.a w) 36 m

/- A translate realizes at least the given position in the lower-bound search. -/
@[expose] public def Attains (s : Search) (P : Nat → Prop) (k : Nat) :=
  ∃ j, k ≤ j ∧ j < s.count ∧ ∃ w, Knows (P ∘ act s.a w) (basis id (s.row j).generators)

/- An instruction with up to sixteen branches, indexed by labels of a short trace.
The other instructions record a contradiction or a reached lower bound. -/
public inductive Test where
  | conflict (script i : Nat)
  | goal (script k w : Nat)
  | inspect (script w pattern paths targets count : Nat) (child : Nat → Test)

namespace Test

/- Extract the extra mark chosen at a branch. -/
@[expose] public def point (targets c : Nat) : Nat := Book.field targets c 9

/- At a bit not in the displayed pattern, a word in positive labels leads
back either to a known negative label or to an extra mark for a branch. -/
@[expose] public def route (s : Search) (yes no w pattern paths targets count i : Nat) : Bool :=
  let x := act s.a w i
  let r := Book.field paths i 48
  let c := r % 512
  let v := r / 512
  let y := if c < 16 then point targets c else c - 16
  if pattern.testBit i then yes.testBit x else
    (if c < 16 then decide (c < count) else no.testBit y) && y < s.n &&
      sub (basis id v) yes && act s.a v y == x

/- Verify an improvement tree starting from two partial masks. -/
@[expose] public def check (s : Search) (small : List Nat) (k no : Nat) : Test → Nat → Bool
  | .conflict script i, pos => no.testBit i && (grow s.n s.r script pos).testBit i
  | .goal script j w, pos => k ≤ j && j < s.count &&
      sub (basis (act s.a w) (s.row j).generators) (grow s.n s.r script pos)
  | .inspect script w pattern paths targets count child, pos =>
    let yes := grow s.n s.r script pos
    decide (pattern ∈ small) && checkAll 36 6 (route s yes no w pattern paths targets count) &&
      checkAll count 4 (fun c => check s small k no (child c) (yes ||| (1 <<< point targets c)))

variable {s : Search} {small : List Nat} {P : Nat → Prop} {F : (Nat → Prop) → Prop}

private lemma back (a : Local s small P) {w i : Nat} (h : Knows P (basis id w))
    (hi : i < s.n) (p : P (act s.a w i)) : P i := by
  have aux (n u : Nat) (b : Knows P (gather id n u)) :
      word s.a n u i < s.n ∧ (P (word s.a n u i) → P i) := by
    induction n generalizing u with
    | zero => exact ⟨hi, id⟩
    | succ n ih =>
      rw [gather, add] at b
      obtain ⟨l, v⟩ := ih _ b.1
      exact ⟨a.bounded _ _ l, fun q => v (a.back _ b.2 _ l q)⟩
  exact (aux _ _ h).2 p

/- Soundness of a test: a compatible profile admits the certified improvement. -/
public theorem sound (A : Family s.n s.r s.a F) (f : F P) (a : Local s small P)
    {k no pos : Nat} (t : Test) (yes : Knows P pos) (neg : Knows (fun i => ¬ P i) no)
    (ok : check s small k no t pos = true) : Attains s P k := by
  induction t generalizing pos with
  | conflict d i =>
    rw [check, Bool.and_eq_true] at ok
    exact (neg i ok.1 (expanded A f yes d i ok.2)).elim
  | goal d j w =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨j, ok.1.1, ok.1.2, w, pulled (smaller ok.2 (expanded A f yes d))⟩
  | inspect d w pattern paths targets count child ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have m := expanded A f yes d
    by_contra h
    apply a.avoid w _ ok.1.1
    intro i hi
    have l := checkAll_sound ok.1.2 i hi
    simp only [route] at l
    split at l
    · exact ⟨fun _ => ‹_›, fun _ => m _ l⟩
    rename_i np
    refine ⟨fun q => ?_, fun e => (np e).elim⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at l
    let c := Book.field paths i 48 % 512
    let v := Book.field paths i 48 / 512
    let y := if c < 16 then point targets c else c - 16
    have b : P y := by
      apply back a (w := v) (smaller l.1.2 m) l.1.1.2
      rw [l.2]; exact q
    have sel : (if c < 16 then decide (c < count) else no.testBit y) = true := l.1.1.1
    apply False.elim
    by_cases e : c < 16
    · rw [ite_eq_left e, decide_eq_true_eq] at sel
      have r : P (point targets c) := by simpa only [y, ite_eq_left e] using b
      exact h (ih c (add.mpr ⟨m, r⟩) (checkAll_sound ok.2 c sel))
    rw [ite_eq_right e] at sel
    exact neg y sel b

end Test

/- Two comparisons at a lower bound: the original mask against its image by
one reflection, and two other reflected copies against one another. -/
public structure Comparisons where
  axis : Nat
  first : Nat
  second : Nat
  axisMask : Nat
  firstMask : Nat
  secondMask : Nat
  pairTest : Test
  crossTest : Test

/- Clip a mask to the first `n` labels. -/
@[expose] public def clip (n m : Nat) := m &&& ((1 <<< n) - 1)

/- Check the intersection and the symmetric difference conditions on a third point. -/
@[expose] public def compareAt (s : Search) (small : List Nat) (k u v : Nat) (t : Test) :=
  decide (clip s.n (u ^^^ v) ≠ 0 ∧ clip s.n (u &&& v) ≠ 0) &&
    Test.check s small k (clip s.n (u ^^^ v)) t (clip s.n (u &&& v))

/- Check the chosen indices, masks, and both improvement tests. -/
@[expose] public def Comparisons.check (s : Search) (small : List Nat) (k : Nat)
    (b : Comparisons) : Bool :=
  let m := (s.row k).pattern
  sub (basis id (s.row k).generators) (clip s.n m) &&
    decide (b.axis < s.n ∧ b.first < s.n ∧ b.second < s.n ∧ m.testBit b.axis = false ∧
    m.testBit b.first = false ∧ m.testBit b.second = false ∧
    b.secondMask.testBit b.first = false) &&
    checkAll s.n 9 (fun i =>
      b.axisMask.testBit i == m.testBit (s.r b.axis i) &&
      b.firstMask.testBit i == m.testBit (s.r b.first i) &&
      b.secondMask.testBit i == m.testBit (s.r b.second i)) &&
    compareAt s small (k + 1) m b.axisMask b.pairTest &&
    compareAt s small k b.firstMask b.secondMask b.crossTest

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Bounds
