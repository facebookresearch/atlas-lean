/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import Mathlib.Tactic

/-!
# Running many machines at once

A natural number is read as a column of bits, one for each machine of a batch (a *lane*). The
functions below only use conjunction, disjunction and exclusive or of columns, so that one
operation on large numbers advances all lanes. They are written for arbitrary operations;
on `Bool` they describe a single lane.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

variable {α β γ : Type}

/-- Ten columns, one for each pair of a state and a scanned symbol. -/
structure Ten (α : Type) where
  a0 : α
  a1 : α
  b0 : α
  b1 : α
  c0 : α
  c1 : α
  d0 : α
  d1 : α
  e0 : α
  e1 : α

/-- The table columns: written symbol, movement to the right, and the binary digits of the next
state plus one. An undefined instruction has next state code zero. -/
structure Tab (α : Type) where
  w : Ten α
  d : Ten α
  n0 : Ten α
  n1 : Ten α
  n2 : Ten α

/-- The digits of the state code, the scanned symbol and both sides of the tape, nearest cell
first. Cells past the end of a list are blank. -/
structure Cfg (α : Type) where
  s0 : α
  s1 : α
  s2 : α
  c : α
  l : List α
  r : List α

/-- Apply `f` to all entries. -/
def Ten.map (f : α → β) (t : Ten α) : Ten β :=
  ⟨f t.a0, f t.a1, f t.b0, f t.b1, f t.c0, f t.c1, f t.d0, f t.d1, f t.e0, f t.e1⟩

/-- Apply `f` to all entries. -/
def Tab.map (f : α → β) (t : Tab α) : Tab β :=
  ⟨t.w.map f, t.d.map f, t.n0.map f, t.n1.map f, t.n2.map f⟩

/-- Apply `f` to all entries. -/
def Cfg.map (f : α → β) (s : Cfg α) : Cfg β :=
  ⟨f s.s0, f s.s1, f s.s2, f s.c, s.l.map f, s.r.map f⟩

/-- The column of a state and a symbol. -/
def Ten.at (t : Ten α) : Fin 5 → Bool → α
  | 0, false => t.a0
  | 0, true => t.a1
  | 1, false => t.b0
  | 1, true => t.b1
  | 2, false => t.c0
  | 2, true => t.c1
  | 3, false => t.d0
  | 3, true => t.d1
  | 4, false => t.e0
  | 4, true => t.e1

/-- `f` commutes with the operations on columns. -/
structure IsHom (A O X : α → α → α) (Z : α) (A' O' X' : β → β → β) (Z' : β) (f : α → β) :
    Prop where
  a : ∀ x y, f (A x y) = A' (f x) (f y)
  o : ∀ x y, f (O x y) = O' (f x) (f y)
  x : ∀ x y, f (X x y) = X' (f x) (f y)
  z : f Z = Z'

theorem isHom_testBit (i : ℕ) :
    IsHom Nat.land Nat.lor Nat.xor 0 and or xor false fun n => n.testBit i :=
  ⟨fun x y => Nat.testBit_and x y i, fun x y => Nat.testBit_or x y i,
    fun x y => Nat.testBit_xor x y i, Nat.zero_testBit i⟩

section Definitions

variable (A O X : α → α → α) (Z : α)

/-- Select the column marked by one of ten disjoint columns. -/
def dot (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 : α) (t : Ten α) : α :=
  O (O (O (A a0 t.a0) (A a1 t.a1)) (O (A b0 t.b0) (A b1 t.b1)))
    (O (O (A c0 t.c0) (A c1 t.c1)) (O (O (A d0 t.d0) (A d1 t.d1)) (O (A e0 t.e0) (A e1 t.e1))))

/-- The nearest cell of a side. -/
noncomputable def hd (xs : List α) : α :=
  List.rec (motive := fun _ => α) Z (fun x _ _ => x) xs

/-- The loop of `shiftSide`: `e` is the difference of the current cell and the one before. -/
noncomputable def shiftGo (mIn mOut : α) (xs : List α) : α → α → List α :=
  List.rec (motive := fun _ => α → α → List α)
    (fun e x => [X (X x (A mIn e)) (A mOut x), A mIn x])
    (fun y _ ih e x => (fun e' => X (X x (A mIn e)) (A mOut e') :: ih e' y) (X x y)) xs

/-- Lanes in `mIn` push `w`, lanes in `mOut` pop a cell, the other lanes keep their side. -/
noncomputable def shiftSide (mIn mOut w : α) (xs : List α) : List α :=
  List.rec (motive := fun _ => List α) [A mIn w]
    (fun x xs _ => shiftGo A X mIn mOut xs (X w x) x) xs

/-- The last part of a step: `w`, `d` and `n0`, `n1`, `n2` are the selected instruction. -/
noncomputable def finish (s : Cfg α) (k : Cfg α → α → α → α → γ) (w d n0 n1 n2 : α) : γ :=
  let act := O n0 (O n1 n2)
  let mR := A act d
  let mL := X act mR
  k ⟨X s.s0 (A act (X s.s0 n0)), X s.s1 (A act (X s.s1 n1)), X s.s2 (A act (X s.s2 n2)),
      X (X s.c (A mR (X s.c (hd Z s.r)))) (A mL (X s.c (hd Z s.l))),
      shiftSide A X mR mL w s.l, shiftSide A X mL mR w s.r⟩ act mR mL

/-- Select the instruction of every lane: the written symbol, the movement and the digits of the
next state. -/
noncomputable def select (t : Tab α) (s0 s1 s2 c : α) (k : α → α → α → α → α → γ) : γ :=
  let e := A s2 s0
  let c' := A s1 s0
  let d := X s2 e
  let b := X s1 c'
  let a := X (X s0 c') e
  let a1 := A a c
  let b1 := A b c
  let c1 := A c' c
  let d1 := A d c
  let e1 := A e c
  let a0 := X a a1
  let b0 := X b b1
  let c0 := X c' c1
  let d0 := X d d1
  let e0 := X e e1
  k (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t.w) (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t.d)
    (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t.n0) (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t.n1)
    (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t.n2)

/-- One step of every lane whose instruction is defined; the others stay. The continuation gets
the new configurations, the lanes that moved, and those that moved right and left. -/
noncomputable def withStep (t : Tab α) (s : Cfg α) (k : Cfg α → α → α → α → γ) : γ :=
  select A O X t s.s0 s.s1 s.s2 s.c (finish A O X Z s k)

end Definitions

section Naturality

variable {A O X : α → α → α} {Z : α} {A' O' X' : β → β → β} {Z' : β} {f : α → β}

theorem map_dot (h : IsHom A O X Z A' O' X' Z' f) (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 : α)
    (t : Ten α) : f (dot A O a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 t) =
      dot A' O' (f a0) (f a1) (f b0) (f b1) (f c0) (f c1) (f d0) (f d1) (f e0) (f e1)
        (t.map f) := by
  simp only [dot, Ten.map, h.a, h.o]

end Naturality

section SingleLane

/-- The symbol of a bit. -/
def sym (b : Bool) : Fin 2 := bif b then 1 else 0

/-- The movement of a bit. -/
def dir (b : Bool) : Move := bif b then .right else .left

/-- The digits of a state code. -/
def bitsOf : Fin 5 → Bool × Bool × Bool
  | 0 => (true, false, false)
  | 1 => (false, true, false)
  | 2 => (true, true, false)
  | 3 => (false, false, true)
  | 4 => (true, false, true)

/-- The next state code of an instruction. -/
def Tab.code (T : Tab Bool) (q : Fin 5) (a : Bool) : Bool × Bool × Bool :=
  (T.n0.at q a, T.n1.at q a, T.n2.at q a)

/-- The machine follows every defined instruction of the table. -/
def TabFits (T : Tab Bool) (M : Machine 5) : Prop :=
  ∀ q a, T.code q a = (false, false, false) ∨
    ∃ q', T.code q a = bitsOf q' ∧ M q (sym a) = (sym (T.w.at q a), dir (T.d.at q a), some q')

/-- The lane describes a configuration in state `q`. -/
structure CfgFits (s : Cfg Bool) (c : Config 5) (q : Fin 5) : Prop where
  state : c.state = some q
  bits : (s.s0, s.s1, s.s2) = bitsOf q
  scan : c.tape c.head = sym s.c
  left : ∀ n : ℕ, c.tape (c.head - 1 - n) = sym (s.l.getD n false)
  right : ∀ n : ℕ, c.tape (c.head + 1 + n) = sym (s.r.getD n false)

theorem withStep_bool (T : Tab Bool) (s : Cfg Bool) (k : Cfg Bool → Bool → Bool → Bool → γ)
    {q : Fin 5} (hq : (s.s0, s.s1, s.s2) = bitsOf q) :
    withStep and or xor false T s k = finish and or xor false s k (T.w.at q s.c) (T.d.at q s.c)
      (T.n0.at q s.c) (T.n1.at q s.c) (T.n2.at q s.c) := by
  obtain ⟨s0, s1, s2, c, l, r⟩ := s
  fin_cases q <;> simp only [bitsOf, Prod.mk.injEq] at hq <;> obtain ⟨rfl, rfl, rfl⟩ := hq <;>
    cases c <;> simp [withStep, select, dot, Ten.at]

theorem shiftGo_in (p x : Bool) (xs : List Bool) :
    shiftGo and xor true false xs (xor p x) x = p :: x :: xs := by
  induction xs generalizing p x with
  | nil => cases p <;> cases x <;> rfl
  | cons y ys ih =>
    change (xor (xor x (and true (xor p x))) (and false (xor x y))) ::
      shiftGo and xor true false ys (xor x y) y = _
    rw [ih]
    cases p <;> cases x <;> rfl

theorem shiftGo_out (e x : Bool) (xs : List Bool) :
    shiftGo and xor false true xs e x = xs ++ [false, false] := by
  induction xs generalizing e x with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    change (xor (xor x (and false e)) (and true (xor x y))) ::
      shiftGo and xor false true ys (xor x y) y = _
    rw [ih]
    cases x <;> cases y <;> rfl

theorem shiftGo_hold (e x : Bool) (xs : List Bool) :
    shiftGo and xor false false xs e x = x :: xs ++ [false] := by
  induction xs generalizing e x with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    change (xor (xor x (and false e)) (and false (xor x y))) ::
      shiftGo and xor false false ys (xor x y) y = _
    rw [ih]
    cases x <;> rfl

theorem shiftSide_in (w : Bool) (xs : List Bool) :
    shiftSide and xor true false w xs = w :: xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact shiftGo_in w x xs

theorem getD_append_blank (xs : List Bool) (n : ℕ) :
    (xs ++ [false]).getD n false = xs.getD n false := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih n

theorem shiftSide_out (w : Bool) (xs : List Bool) (n : ℕ) :
    (shiftSide and xor false true w xs).getD n false = xs.getD (n + 1) false := by
  cases xs with
  | nil => cases n <;> rfl
  | cons x xs =>
    change (shiftGo and xor false true xs (xor w x) x).getD n false = _
    rw [shiftGo_out, show [false, false] = [false] ++ [false] from rfl, ← List.append_assoc,
      getD_append_blank, getD_append_blank]
    rfl

theorem shiftSide_hold (w : Bool) (xs : List Bool) (n : ℕ) :
    (shiftSide and xor false false w xs).getD n false = xs.getD n false := by
  cases xs with
  | nil => cases n <;> rfl
  | cons x xs =>
    change (shiftGo and xor false false xs (xor w x) x).getD n false = _
    rw [shiftGo_hold, getD_append_blank]

theorem hd_eq_getD (xs : List Bool) : hd false xs = xs.getD 0 false := by cases xs <;> rfl

/-- A lane whose instruction is undefined keeps its configuration. -/
theorem CfgFits.stay {s : Cfg Bool} {c : Config 5} {q : Fin 5} (hs : CfgFits s c q)
    {T : Tab Bool} (hT : T.code q s.c = (false, false, false))
    (k : Cfg Bool → Bool → Bool → Bool → γ) :
    ∃ s', withStep and or xor false T s k = k s' false false false ∧ CfgFits s' c q ∧
      s'.c = s.c := by
  simp only [Tab.code, Prod.mk.injEq] at hT
  obtain ⟨h0, h1, h2⟩ := hT
  rw [withStep_bool T s k hs.bits, h0, h1, h2]
  refine ⟨_, rfl, ⟨hs.state, ?_, ?_, fun n => ?_, fun n => ?_⟩, ?_⟩
  · rw [← hs.bits]
    simp
  · rw [hs.scan]
    simp
  · rw [hs.left]
    exact congrArg sym (shiftSide_hold _ _ n).symm
  · rw [hs.right]
    exact congrArg sym (shiftSide_hold _ _ n).symm
  · simp

/-- A lane whose instruction is defined takes one step. -/
theorem CfgFits.move {s : Cfg Bool} {c : Config 5} {q : Fin 5} (hs : CfgFits s c q)
    {T : Tab Bool} {M : Machine 5} {q' : Fin 5} (hq : T.code q s.c = bitsOf q')
    (hM : M q (sym s.c) = (sym (T.w.at q s.c), dir (T.d.at q s.c), some q'))
    (k : Cfg Bool → Bool → Bool → Bool → γ) :
    ∃ s', withStep and or xor false T s k = k s' true (T.d.at q s.c) (!T.d.at q s.c) ∧
      CfgFits s' (step M c) q' ∧
      (step M c).head = c.head + (dir (T.d.at q s.c)).shift := by
  have hact : or (T.n0.at q s.c) (or (T.n1.at q s.c) (T.n2.at q s.c)) = true := by
    simp only [Tab.code] at hq
    generalize T.n0.at q s.c = x at hq ⊢
    generalize T.n1.at q s.c = y at hq ⊢
    generalize T.n2.at q s.c = z at hq ⊢
    fin_cases q' <;> simp only [bitsOf, Prod.mk.injEq] at hq <;> obtain ⟨rfl, rfl, rfl⟩ := hq <;>
      rfl
  have hstep := step_of_state_some M hs.state
  rw [hs.scan, hM] at hstep
  rw [withStep_bool T s k hs.bits, finish, hact]
  generalize hw : T.w.at q s.c = w at *
  generalize hd' : T.d.at q s.c = d at *
  cases d
  · refine ⟨_, rfl, ⟨by rw [hstep], ?_, ?_, fun n => ?_, fun n => ?_⟩, by rw [hstep]⟩
    · simpa [Tab.code] using hq
    · have := hs.left 0
      simp only [Nat.cast_zero, sub_zero] at this
      rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + -1) = _
      rw [Function.update_of_ne (by omega), ← sub_eq_add_neg, this, ← hd_eq_getD]
      simp
    · rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + -1 - 1 - n) =
        sym ((shiftSide and xor false true w s.l).getD n false)
      rw [Function.update_of_ne (by omega), shiftSide_out, ← hs.left]
      congr 1
      push_cast
      ring
    · rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + -1 + 1 + n) =
        sym ((shiftSide and xor true false w s.r).getD n false)
      rw [shiftSide_in]
      cases n with
      | zero => simp
      | succ n =>
        rw [Function.update_of_ne (by omega), List.getD_cons_succ, ← hs.right]
        congr 1
        push_cast
        ring
  · refine ⟨_, rfl, ⟨by rw [hstep], ?_, ?_, fun n => ?_, fun n => ?_⟩, by rw [hstep]⟩
    · simpa [Tab.code] using hq
    · have := hs.right 0
      simp only [Nat.cast_zero, add_zero] at this
      rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + 1) = _
      rw [Function.update_of_ne (by omega), this, ← hd_eq_getD]
      simp
    · rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + 1 - 1 - n) =
        sym ((shiftSide and xor true false w s.l).getD n false)
      rw [shiftSide_in]
      cases n with
      | zero => simp
      | succ n =>
        rw [Function.update_of_ne (by omega), List.getD_cons_succ, ← hs.left]
        congr 1
        push_cast
        ring
    · rw [hstep]
      change Function.update c.tape c.head (sym w) (c.head + 1 + 1 + n) =
        sym ((shiftSide and xor false true w s.r).getD n false)
      rw [Function.update_of_ne (by omega), shiftSide_out, ← hs.right]
      congr 1
      push_cast
      ring

end SingleLane

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
