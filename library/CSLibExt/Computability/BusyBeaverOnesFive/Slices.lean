/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Automaton
import Mathlib.Tactic

/-!
# Closed regular sets for many machines at once

For a fixed automaton that reads the left part of the tape, the smallest suitable automaton for
the right part is found by saturation. All lanes of a list of tables are treated at once: every
entry of the transition matrices is a column. Only the final check of the closure conditions
matters for correctness.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- Five columns, one for each state of the machine. -/
structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

/-- A row of a transition matrix: the entries for the states given by a state of the first
automaton and a state of the machine, and the entry for the accepting sink. -/
structure Row (α : Type) where
  b : List (Five α)
  h : α

section Functions

variable {α β : Type}

/-- Apply `f` to all entries. -/
def Five.map (f : α → β) (x : Five α) : Five β := ⟨f x.a, f x.b, f x.c, f x.d, f x.e⟩

/-- Apply `f` to all entries. -/
def Row.map (f : α → β) (r : Row α) : Row β := ⟨r.b.map (Five.map f), f r.h⟩

/-- The entry of a state. -/
def Five.at (x : Five α) : Fin 5 → α
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | 4 => x.e

theorem Five.at_map (f : α → β) (x : Five α) (q : Fin 5) : (x.map f).at q = f (x.at q) := by
  fin_cases q <;> rfl

/-- Five equal columns. -/
def Five.all (x : α) : Five α := ⟨x, x, x, x, x⟩

variable (A O X : α → α → α) (Z : α)

/-- `m ∧ x ∨ y` for five columns. -/
def Five.mulAdd (m : α) (x y : Five α) : Five α :=
  ⟨O (A m x.a) y.a, O (A m x.b) y.b, O (A m x.c) y.c, O (A m x.d) y.d, O (A m x.e) y.e⟩

/-- `m ∧ x ∨ y` for lists of columns. -/
noncomputable def blocksMulAdd (m : α) (xs : List (Five α)) : List (Five α) → List (Five α) :=
  List.rec (motive := fun _ => List (Five α) → List (Five α)) (fun ys => ys)
    (fun x _ ih ys => List.rec (motive := fun _ => List (Five α))
      (Five.mulAdd A O m x (.all Z) :: ih []) (fun y ys _ => Five.mulAdd A O m x y :: ih ys) ys) xs

/-- `m ∧ r ∨ s` for rows. -/
noncomputable def Row.mulAdd (m : α) (r s : Row α) : Row α :=
  ⟨blocksMulAdd A O Z m r.b s.b, O (A m r.h) s.h⟩

/-- The rows of `M` that are marked by `xs`, on top of the sink entry `h`. -/
noncomputable def combine (h : α) (xs : List (Five α)) : List (Five (Row α)) → Row α :=
  List.rec (motive := fun _ => List (Five (Row α)) → Row α) (fun _ => ⟨[], h⟩)
    (fun x _ ih M => List.rec (motive := fun _ => Row α) ⟨[], h⟩ (fun m M _ =>
      m.a.mulAdd A O Z x.a (m.b.mulAdd A O Z x.b (m.c.mulAdd A O Z x.c (m.d.mulAdd A O Z x.d
        (m.e.mulAdd A O Z x.e (ih M)))))) M) xs

/-- The lanes where `x` is not contained in `y`. -/
def Five.excess (x y : Five α) : α :=
  O (O (A x.a (X x.a y.a)) (A x.b (X x.b y.b)))
    (O (A x.c (X x.c y.c)) (O (A x.d (X x.d y.d)) (A x.e (X x.e y.e))))

/-- The lanes where a list of columns is not contained in another. -/
noncomputable def blocksExcess (xs : List (Five α)) : List (Five α) → α :=
  List.rec (motive := fun _ => List (Five α) → α) (fun _ => Z)
    (fun x _ ih ys => O (Five.excess A O X x (List.rec (motive := fun _ => Five α) (.all Z)
      (fun y _ _ => y) ys)) (ih ys.tail)) xs

/-- The lanes where a row is not contained in another. -/
noncomputable def Row.excess (r s : Row α) : α :=
  O (A r.h (X r.h s.h)) (blocksExcess A O X Z r.b s.b)

variable {A O X Z} {A' O' X' : β → β → β} {Z' : β} {f : α → β}

theorem Five.map_mulAdd (h : IsHom A O X Z A' O' X' Z' f) (m : α) (x y : Five α) :
    (Five.mulAdd A O m x y).map f = Five.mulAdd A' O' (f m) (x.map f) (y.map f) := by
  simp only [Five.mulAdd, Five.map, h.a, h.o]

theorem map_blocksMulAdd (h : IsHom A O X Z A' O' X' Z' f) (m : α) (xs ys : List (Five α)) :
    (blocksMulAdd A O Z m xs ys).map (Five.map f) =
      blocksMulAdd A' O' Z' (f m) (xs.map (Five.map f)) (ys.map (Five.map f)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      change (Five.mulAdd A O m x (.all Z)).map f :: (blocksMulAdd A O Z m xs []).map (Five.map f) =
        Five.mulAdd A' O' (f m) (x.map f) (.all Z') ::
          blocksMulAdd A' O' Z' (f m) (xs.map (Five.map f)) []
      rw [ih, Five.map_mulAdd h]
      simp only [Five.all, Five.map, h.z, List.map_nil]
    | cons y ys =>
      change (Five.mulAdd A O m x y).map f :: (blocksMulAdd A O Z m xs ys).map (Five.map f) =
        Five.mulAdd A' O' (f m) (x.map f) (y.map f) ::
          blocksMulAdd A' O' Z' (f m) (xs.map (Five.map f)) (ys.map (Five.map f))
      rw [ih, Five.map_mulAdd h]

theorem Row.map_mulAdd (h : IsHom A O X Z A' O' X' Z' f) (m : α) (r s : Row α) :
    (r.mulAdd A O Z m s).map f = (r.map f).mulAdd A' O' Z' (f m) (s.map f) := by
  simp only [Row.mulAdd, Row.map, map_blocksMulAdd h, h.o, h.a]

theorem map_combine (h : IsHom A O X Z A' O' X' Z' f) (y : α) (xs : List (Five α))
    (M : List (Five (Row α))) : (combine A O Z y xs M).map f =
      combine A' O' Z' (f y) (xs.map (Five.map f)) (M.map (Five.map (Row.map f))) := by
  induction xs generalizing M with
  | nil => rfl
  | cons x xs ih =>
    cases M with
    | nil => rfl
    | cons m M =>
      change (m.a.mulAdd A O Z x.a (m.b.mulAdd A O Z x.b (m.c.mulAdd A O Z x.c (m.d.mulAdd A O Z x.d
        (m.e.mulAdd A O Z x.e (combine A O Z y xs M)))))).map f = _
      simp only [Row.map_mulAdd h, ih]
      rfl

theorem map_blocksExcess (h : IsHom A O X Z A' O' X' Z' f) (xs ys : List (Five α)) :
    f (blocksExcess A O X Z xs ys) =
      blocksExcess A' O' X' Z' (xs.map (Five.map f)) (ys.map (Five.map f)) := by
  induction xs generalizing ys with
  | nil => exact h.z
  | cons x xs ih =>
    change f (O (Five.excess A O X x _) (blocksExcess A O X Z xs ys.tail)) =
      O' (Five.excess A' O' X' (x.map f) _) (blocksExcess A' O' X' Z' (xs.map (Five.map f))
        (ys.map (Five.map f)).tail)
    rw [h.o, ih, List.map_tail]
    congr 1
    cases ys <;> simp only [Five.excess, Five.map, Five.all, List.map_nil, List.map_cons, h.a, h.o,
      h.x, h.z]

theorem Row.map_excess (h : IsHom A O X Z A' O' X' Z' f) (r s : Row α) :
    f (r.excess A O X Z s) = (r.map f).excess A' O' X' Z' (s.map f) := by
  simp only [Row.excess, Row.map, map_blocksExcess h, h.a, h.o, h.x]

end Functions

/-! ### One lane -/

/-- The entry of a row. -/
def Row.at (r : Row Bool) : Option (ℕ × Fin 5) → Bool
  | none => r.h
  | some (l, q) => (r.b.getD l (.all false)).at q

theorem Five.at_all {α : Type} (x : α) (q : Fin 5) : (Five.all x).at q = x := by
  fin_cases q <;> rfl

theorem Five.at_mulAdd (m : Bool) (x y : Five Bool) (q : Fin 5) :
    (Five.mulAdd and or m x y).at q = or (and m (x.at q)) (y.at q) := by
  fin_cases q <;> rfl

theorem blocksMulAdd_at (m : Bool) (xs ys : List (Five Bool)) (l : ℕ) (q : Fin 5) :
    ((blocksMulAdd and or false m xs ys).getD l (.all false)).at q =
      or (and m ((xs.getD l (.all false)).at q)) ((ys.getD l (.all false)).at q) := by
  induction xs generalizing ys l with
  | nil => simp [blocksMulAdd, Five.at_all]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change ((Five.mulAdd and or m x (.all false) :: blocksMulAdd and or false m xs []).getD l
        (.all false)).at q = _
      cases l with
      | zero => exact Five.at_mulAdd _ _ _ _
      | succ l => simpa using ih [] l
    | cons y ys =>
      change ((Five.mulAdd and or m x y :: blocksMulAdd and or false m xs ys).getD l
        (.all false)).at q = _
      cases l with
      | zero => exact Five.at_mulAdd _ _ _ _
      | succ l => simpa using ih ys l

theorem Row.at_mulAdd (m : Bool) (r s : Row Bool) (k : Option (ℕ × Fin 5)) :
    (r.mulAdd and or false m s).at k = or (and m (r.at k)) (s.at k) := by
  match k with
  | none => rfl
  | some (l, q) => exact blocksMulAdd_at m r.b s.b l q

theorem combine_none {h : Bool} (hh : h = true) (xs : List (Five Bool))
    (M : List (Five (Row Bool))) : (combine and or false h xs M).at none = true := by
  induction xs generalizing M with
  | nil => exact hh
  | cons x xs ih =>
    cases M with
    | nil => exact hh
    | cons m M =>
      change ((m.a.mulAdd and or false x.a (m.b.mulAdd and or false x.b (m.c.mulAdd and or false x.c
        (m.d.mulAdd and or false x.d (m.e.mulAdd and or false x.e (combine and or false h xs M))))))
          ).at none = true
      simp only [Row.at_mulAdd, ih, Bool.or_true]

/-- The empty row. -/
def Row.zero : Row Bool := ⟨[], false⟩

theorem Row.at_zero (k : Option (ℕ × Fin 5)) : Row.zero.at k = false := by
  match k with
  | none => rfl
  | some (l, q) => exact Five.at_all false q

theorem combine_some {h : Bool} {xs : List (Five Bool)} {M : List (Five (Row Bool))} {l : ℕ}
    {q : Fin 5} {k : Option (ℕ × Fin 5)} (hx : (xs.getD l (.all false)).at q = true)
    (hM : ((M.getD l (.all .zero)).at q).at k = true) :
    (combine and or false h xs M).at k = true := by
  induction xs generalizing M l with
  | nil => simp [Five.at_all] at hx
  | cons x xs ih =>
    cases M with
    | nil => simp [Five.at_all, Row.at_zero] at hM
    | cons m M =>
      change ((m.a.mulAdd and or false x.a (m.b.mulAdd and or false x.b (m.c.mulAdd and or false x.c
        (m.d.mulAdd and or false x.d (m.e.mulAdd and or false x.e (combine and or false h xs M))))))
          ).at k = true
      simp only [Row.at_mulAdd]
      cases l with
      | succ l => simp [ih (M := M) (l := l) hx hM]
      | zero =>
        simp only [List.getD_cons_zero] at hx hM
        fin_cases q <;> simp only [Five.at] at hx hM <;> simp [hx, hM]

theorem Five.excess_eq_false {x y : Five Bool} (h : Five.excess and or xor x y = false) (q : Fin 5)
    (hx : x.at q = true) : y.at q = true := by
  simp only [Five.excess, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  fin_cases q <;> simp only [Five.at] at hx ⊢ <;> simp_all

theorem blocksExcess_eq_false {xs ys : List (Five Bool)}
    (h : blocksExcess and or xor false xs ys = false) (l : ℕ) (q : Fin 5)
    (hx : (xs.getD l (.all false)).at q = true) : (ys.getD l (.all false)).at q = true := by
  induction xs generalizing ys l with
  | nil => simp [Five.at_all] at hx
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp (show or (Five.excess and or xor x _)
      (blocksExcess and or xor false xs ys.tail) = false from h)
    cases l with
    | zero =>
      have := Five.excess_eq_false h1 q hx
      cases ys with
      | nil => exact this
      | cons y ys => exact this
    | succ l =>
      have := ih h2 l hx
      cases ys with
      | nil => exact this
      | cons y ys => exact this

theorem Row.excess_eq_false {r s : Row Bool} (h : r.excess and or xor false s = false)
    (k : Option (ℕ × Fin 5)) (hk : r.at k = true) : s.at k = true := by
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  match k with
  | none =>
    have hk : r.h = true := hk
    rw [hk] at h1
    change s.h = true
    simpa using h1
  | some (l, q) => exact blocksExcess_eq_false h2 l q hk

/-! ### Decoded instructions -/

/-- An instruction in decoded form: the lanes that move left or right after writing a zero or a
one, for each next state, and the lanes where the instruction is undefined. -/
structure Instr (α : Type) where
  l0 : Five α
  l1 : Five α
  r0 : Five α
  r1 : Five α
  u : α

section Checker

variable {α β : Type} (A O X : α → α → α) (Z one : α)

/-- Decode an instruction. -/
def decode (w d n0 n1 n2 : α) : Instr α :=
  (fun v e c => (fun s4 s2 s1 mR => (fun mL R1 L1 => (fun R0 L0 => (fun s : α → Five α =>
      ⟨s L0, s L1, s R0, s R1, X one v⟩) fun m => ⟨A m s1, A m s2, A m c, A m s4, A m e⟩)
      (X mR R1) (X mL L1)) (X v mR) (A mR w) (A (X v mR) w))
    (X n2 e) (X n1 c) (X (X n0 c) e) (A v d)) (O n0 (O n1 n2)) (A n2 n0) (A n1 n0)

/-- Decode the instructions for one symbol. -/
def Tab.decode (t : Tab α) : Bool → Five (Instr α)
  | false => ⟨busyBeaverOnes_five_wanted.decode A O X one t.w.a0 t.d.a0 t.n0.a0 t.n1.a0 t.n2.a0,
      busyBeaverOnes_five_wanted.decode A O X one t.w.b0 t.d.b0 t.n0.b0 t.n1.b0 t.n2.b0,
      busyBeaverOnes_five_wanted.decode A O X one t.w.c0 t.d.c0 t.n0.c0 t.n1.c0 t.n2.c0,
      busyBeaverOnes_five_wanted.decode A O X one t.w.d0 t.d.d0 t.n0.d0 t.n1.d0 t.n2.d0,
      busyBeaverOnes_five_wanted.decode A O X one t.w.e0 t.d.e0 t.n0.e0 t.n1.e0 t.n2.e0⟩
  | true => ⟨busyBeaverOnes_five_wanted.decode A O X one t.w.a1 t.d.a1 t.n0.a1 t.n1.a1 t.n2.a1,
      busyBeaverOnes_five_wanted.decode A O X one t.w.b1 t.d.b1 t.n0.b1 t.n1.b1 t.n2.b1,
      busyBeaverOnes_five_wanted.decode A O X one t.w.c1 t.d.c1 t.n0.c1 t.n1.c1 t.n2.c1,
      busyBeaverOnes_five_wanted.decode A O X one t.w.d1 t.d.d1 t.n0.d1 t.n1.d1 t.n2.d1,
      busyBeaverOnes_five_wanted.decode A O X one t.w.e1 t.d.e1 t.n0.e1 t.n1.e1 t.n2.e1⟩

/-- The entry of a list, or a default value. -/
noncomputable def nth {γ : Type} (z : γ) (xs : List γ) : ℕ → γ :=
  List.rec (motive := fun _ => ℕ → γ) (fun _ => z)
    (fun x _ ih l => Nat.rec (motive := fun _ => γ) x (fun l _ => ih l) l) xs

/-- The blocks of a row for a move to the right: block `d0` for the lanes that write a zero, and
block `d1` for the lanes that write a one. -/
noncomputable def moveBlocks (I : Instr α) (d0 d1 : ℕ) {γ : Type} (ds : List γ) :
    ℕ → List (Five α) :=
  List.rec (motive := fun _ => ℕ → List (Five α)) (fun _ => []) (fun _ _ ih i =>
    Bool.rec (Bool.rec (.all Z) I.r1 (Nat.beq i d1))
      (Bool.rec I.r0 (Five.mulAdd A O one I.r0 I.r1) (Nat.beq i d1)) (Nat.beq i d0) ::
      ih (Nat.succ i)) ds

/-- The row that an instruction needs because of moves to the right and of undefined lanes. -/
noncomputable def moveRow (I : Instr α) (d0 d1 : ℕ) {γ : Type} (ds : List γ) : Row α :=
  ⟨moveBlocks A O Z one I d0 d1 ds 0, I.u⟩

/-- The row that an instruction needs because of moves to the left, on top of `r`. -/
noncomputable def pullRow (I : Instr α) (c0 c1 : Five (Row α)) (r : Row α) : Row α :=
  c0.a.mulAdd A O Z I.l0.a (c0.b.mulAdd A O Z I.l0.b (c0.c.mulAdd A O Z I.l0.c
    (c0.d.mulAdd A O Z I.l0.d (c0.e.mulAdd A O Z I.l0.e (c1.a.mulAdd A O Z I.l1.a
      (c1.b.mulAdd A O Z I.l1.b (c1.c.mulAdd A O Z I.l1.c (c1.d.mulAdd A O Z I.l1.d
        (c1.e.mulAdd A O Z I.l1.e r)))))))))

/-- Combine five pairs. -/
def Five.zip {γ δ ε : Type} (f : γ → δ → ε) (x : Five γ) (y : Five δ) : Five ε :=
  ⟨f x.a y.a, f x.b y.b, f x.c y.c, f x.d y.d, f x.e y.e⟩

/-- The union of five columns. -/
def Five.union (x : Five α) : α := O (O x.a x.b) (O x.c (O x.d x.e))

/-- The two transition matrices, grouped by the state of the first automaton. -/
structure Aut (α : Type) where
  m0 : List (Five (Row α))
  m1 : List (Five (Row α))

/-- The empty row. -/
def Row.none : Row α := ⟨[], Z⟩

/-- The rows reached from five given rows by reading a zero or a one. -/
noncomputable def follow (r : Five (Row α)) (M : List (Five (Row α))) : Five (Row α) :=
  r.map fun r => combine A O Z r.h r.b M

/-- The lanes where the conditions for moves to the left fail: `r` are the rows of the matrix for
the symbol `b` and a state `l`, and `d` is the state of the first automaton after `b` in `l`. -/
noncomputable def pullBad (t : Tab α) (R : Aut α) (r : Five (Row α)) (d : ℕ) : α :=
  (fun c0 c1 => O
    (Five.union O (((t.decode A O X one false).map fun I => pullRow A O Z I c0 c1 (.none Z)).zip
      (Row.excess A O X Z) (nth (.all (.none Z)) R.m0 d)))
    (Five.union O (((t.decode A O X one true).map fun I => pullRow A O Z I c0 c1 (.none Z)).zip
      (Row.excess A O X Z) (nth (.all (.none Z)) R.m1 d))))
    (follow A O Z r R.m0) (follow A O Z r R.m1)

/-- The lanes where the conditions for moves to the right and for undefined instructions fail. -/
noncomputable def moveBad (t : Tab α) (R : Aut α) (ds : List (ℕ × ℕ)) (d : ℕ × ℕ) (l : ℕ) : α :=
  O (Five.union O (((t.decode A O X one false).map fun I => moveRow A O Z one I d.1 d.2 ds).zip
      (Row.excess A O X Z) (nth (.all (.none Z)) R.m0 l)))
    (Five.union O (((t.decode A O X one true).map fun I => moveRow A O Z one I d.1 d.2 ds).zip
      (Row.excess A O X Z) (nth (.all (.none Z)) R.m1 l)))

/-- The union over all numbers below `n`. -/
noncomputable def unionBelow (g : ℕ → α) (n : ℕ) : α :=
  Nat.rec (motive := fun _ => α) Z (fun l ih => O (g l) ih) n

/-- The value of a row at the accepting states. -/
noncomputable def meets (r : Row α) (acc : List (Five α)) : α :=
  O r.h (List.rec (motive := fun _ => List (Five α) → α) (fun _ => Z) (fun x _ ih ys =>
    O ((fun y => Five.union O (x.zip A y)) (nth (.all Z) ys 0)) (ih ys.tail)) r.b acc)

/-- The lanes where some condition fails. -/
noncomputable def autBad (t : Tab α) (R : Aut α) (acc : List (Five α)) (ds : List (ℕ × ℕ)) : α :=
  O (nth (.all Z) acc 0).a (unionBelow O Z (fun l => (fun d => O
    (Five.union O (((nth (.all (.none Z)) R.m0 l).map fun r => meets A O Z r acc).zip
      (fun x y => A x (X x y)) (nth (.all Z) acc l)))
    (O (moveBad A O X Z one t R ds d l)
      (O (pullBad A O X Z one t R (nth (.all (.none Z)) R.m0 l) d.1)
        (pullBad A O X Z one t R (nth (.all (.none Z)) R.m1 l) d.2)))) (nth (0, 0) ds l)) ds.length)

end Checker

/-! ### The check commutes with taking a lane -/

section Naturality

variable {α β : Type} {A O X : α → α → α} {Z : α} {A' O' X' : β → β → β} {Z' : β} {f : α → β}

/-- Apply `f` to all entries. -/
def Instr.map (f : α → β) (I : Instr α) : Instr β :=
  ⟨I.l0.map f, I.l1.map f, I.r0.map f, I.r1.map f, f I.u⟩

/-- Apply `f` to all entries. -/
def Aut.map (f : α → β) (R : Aut α) : Aut β :=
  ⟨R.m0.map (Five.map (Row.map f)), R.m1.map (Five.map (Row.map f))⟩

theorem map_decode (h : IsHom A O X Z A' O' X' Z' f) (one w d n0 n1 n2 : α) :
    (decode A O X one w d n0 n1 n2).map f =
      decode A' O' X' (f one) (f w) (f d) (f n0) (f n1) (f n2) := by
  simp only [decode, Instr.map, Five.map, h.a, h.o, h.x]

theorem Tab.map_decode (h : IsHom A O X Z A' O' X' Z' f) (one : α) (t : Tab α) (x : Bool) :
    (t.decode A O X one x).map (Instr.map f) = (t.map f).decode A' O' X' (f one) x := by
  cases x <;> simp only [Tab.decode, Five.map, busyBeaverOnes_five_wanted.map_decode h] <;> rfl

theorem map_nth {γ δ : Type} (g : γ → δ) (z : γ) (xs : List γ) (l : ℕ) :
    g (nth z xs l) = nth (g z) (xs.map g) l := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases l with
    | zero => rfl
    | succ l => exact ih l

theorem map_moveBlocks (h : IsHom A O X Z A' O' X' Z' f) (one : α) (I : Instr α) (d0 d1 : ℕ)
    {γ : Type} (ds : List γ) (i : ℕ) : (moveBlocks A O Z one I d0 d1 ds i).map (Five.map f) =
      moveBlocks A' O' Z' (f one) (I.map f) d0 d1 ds i := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    have := ih (Nat.succ i)
    change Five.map f _ :: (moveBlocks A O Z one I d0 d1 ds (Nat.succ i)).map (Five.map f) =
      _ :: moveBlocks A' O' Z' (f one) (I.map f) d0 d1 ds (Nat.succ i)
    rw [this]
    congr 1
    cases Nat.beq i d0 <;> cases Nat.beq i d1 <;>
      simp only [Five.all, Five.map, Five.mulAdd, Instr.map, h.z, h.a, h.o]

theorem map_moveRow (h : IsHom A O X Z A' O' X' Z' f) (one : α) (I : Instr α) (d0 d1 : ℕ)
    {γ : Type} (ds : List γ) : (moveRow A O Z one I d0 d1 ds).map f =
      moveRow A' O' Z' (f one) (I.map f) d0 d1 ds := by
  simp only [moveRow, Row.map, map_moveBlocks h]
  rfl

theorem map_none (h : IsHom A O X Z A' O' X' Z' f) : (Row.none Z).map f = Row.none Z' := by
  simp only [Row.none, Row.map, h.z, List.map_nil]

theorem map_pullRow (h : IsHom A O X Z A' O' X' Z' f) (I : Instr α) (c0 c1 : Five (Row α))
    (r : Row α) : (pullRow A O Z I c0 c1 r).map f =
      pullRow A' O' Z' (I.map f) (c0.map (Row.map f)) (c1.map (Row.map f)) (r.map f) := by
  simp only [pullRow, Row.map_mulAdd h]
  rfl

theorem map_follow (h : IsHom A O X Z A' O' X' Z' f) (r : Five (Row α)) (M : List (Five (Row α))) :
    (follow A O Z r M).map (Row.map f) =
      follow A' O' Z' (r.map (Row.map f)) (M.map (Five.map (Row.map f))) := by
  simp only [follow, Five.map, map_combine h]
  rfl

theorem map_union (h : IsHom A O X Z A' O' X' Z' f) (x : Five α) :
    f (x.union O) = (x.map f).union O' := by
  simp only [Five.union, Five.map, h.o]

theorem map_zip_excess (h : IsHom A O X Z A' O' X' Z' f) (x y : Five (Row α)) :
    (x.zip (Row.excess A O X Z) y).map f =
      (x.map (Row.map f)).zip (Row.excess A' O' X' Z') (y.map (Row.map f)) := by
  simp only [Five.zip, Five.map, Row.map_excess h]

theorem Five.map_map {γ δ ε : Type} (g : γ → δ) (k : δ → ε) (x : Five γ) :
    (x.map g).map k = x.map fun y => k (g y) := rfl

theorem map_nthRow (h : IsHom A O X Z A' O' X' Z' f) (M : List (Five (Row α))) (l : ℕ) :
    (nth (.all (.none Z)) M l).map (Row.map f) =
      nth (.all (.none Z')) (M.map (Five.map (Row.map f))) l := by
  rw [map_nth (Five.map (Row.map f))]
  simp only [Five.all, Five.map, map_none h]

theorem map_pullBad (h : IsHom A O X Z A' O' X' Z' f) (one : α) (t : Tab α) (R : Aut α)
    (r : Five (Row α)) (d : ℕ) : f (pullBad A O X Z one t R r d) =
      pullBad A' O' X' Z' (f one) (t.map f) (R.map f) (r.map (Row.map f)) d := by
  simp only [pullBad, h.o, map_union h, map_zip_excess h, Five.map_map, map_pullRow h, map_none h,
    map_nthRow h, map_follow h, ← Tab.map_decode h]
  rfl

theorem map_moveBad (h : IsHom A O X Z A' O' X' Z' f) (one : α) (t : Tab α) (R : Aut α)
    (ds : List (ℕ × ℕ)) (d : ℕ × ℕ) (l : ℕ) : f (moveBad A O X Z one t R ds d l) =
      moveBad A' O' X' Z' (f one) (t.map f) (R.map f) ds d l := by
  simp only [moveBad, h.o, map_union h, map_zip_excess h, Five.map_map, map_moveRow h,
    map_nthRow h, ← Tab.map_decode h]
  rfl

theorem map_unionBelow (h : IsHom A O X Z A' O' X' Z' f) (g : ℕ → α) (n : ℕ) :
    f (unionBelow O Z g n) = unionBelow O' Z' (fun l => f (g l)) n := by
  induction n with
  | zero => exact h.z
  | succ n ih => exact (h.o _ _).trans (congrArg _ ih)

theorem map_nthFive (h : IsHom A O X Z A' O' X' Z' f) (acc : List (Five α)) (l : ℕ) :
    (nth (.all Z) acc l).map f = nth (.all Z') (acc.map (Five.map f)) l := by
  rw [map_nth (Five.map f)]
  simp only [Five.all, Five.map, h.z]

theorem map_meets (h : IsHom A O X Z A' O' X' Z' f) (r : Row α) (acc : List (Five α)) :
    f (meets A O Z r acc) = meets A' O' Z' (r.map f) (acc.map (Five.map f)) := by
  obtain ⟨b, s⟩ := r
  simp only [meets, h.o, Row.map]
  congr 1
  induction b generalizing acc with
  | nil => exact h.z
  | cons x xs ih =>
    refine (h.o _ _).trans ?_
    rw [ih, List.map_tail]
    congr 1
    rw [map_union h, ← map_nthFive h]
    simp only [Five.zip, Five.map, h.a]

theorem map_autBad (h : IsHom A O X Z A' O' X' Z' f) (one : α) (t : Tab α) (R : Aut α)
    (acc : List (Five α)) (ds : List (ℕ × ℕ)) : f (autBad A O X Z one t R acc ds) =
      autBad A' O' X' Z' (f one) (t.map f) (R.map f) (acc.map (Five.map f)) ds := by
  simp only [autBad, h.o, map_unionBelow h, map_union h, map_moveBad h, map_pullBad h,
    map_nthRow h, ← map_nthFive h]
  congr 1
  congr 1
  funext l
  congr 1
  simp only [Five.zip, Five.map, h.a, h.x, map_meets h, Aut.map, ← map_nthRow h]

end Naturality

/-! ### Correctness of the check in one lane -/

theorem nth_eq_getD {γ : Type} (z : γ) (xs : List γ) (l : ℕ) : nth z xs l = xs.getD l z := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases l with
    | zero => rfl
    | succ l => exact ih l

theorem nth_mem {γ : Type} (z : γ) {xs : List γ} {l : ℕ} (hl : l < xs.length) :
    nth z xs l ∈ xs := by
  induction xs generalizing l with
  | nil => exact absurd hl (Nat.not_lt_zero l)
  | cons x xs ih =>
    cases l with
    | zero => exact List.mem_cons_self
    | succ l => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ hl))

theorem unionBelow_eq_false {g : ℕ → Bool} {n : ℕ} (h : unionBelow or false g n = false) {l : ℕ}
    (hl : l < n) : g l = false := by
  induction n with
  | zero => exact absurd hl (Nat.not_lt_zero l)
  | succ n ih =>
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp
      (show or (g n) (unionBelow or false g n) = false from h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact ih h2 hl
    · exact h1

theorem union_eq_false {x : Five Bool} (h : x.union or = false) (q : Fin 5) : x.at q = false := by
  simp only [Five.union, Bool.or_eq_false_iff] at h
  fin_cases q <;> simp only [Five.at] <;> tauto

theorem Five.at_zip {γ δ ε : Type} (f : γ → δ → ε) (x : Five γ) (y : Five δ) (q : Fin 5) :
    (x.zip f y).at q = f (x.at q) (y.at q) := by
  fin_cases q <;> rfl

theorem decode_undef (w d : Bool) : (decode and or xor true w d false false false).u = true := by
  cases w <;> cases d <;> rfl

theorem decode_left (w : Bool) (q : Fin 5) :
    (decode and or xor true w false (bitsOf q).1 (bitsOf q).2.1 (bitsOf q).2.2).l0.at q = !w ∧
    (decode and or xor true w false (bitsOf q).1 (bitsOf q).2.1 (bitsOf q).2.2).l1.at q = w := by
  revert w q
  decide

theorem decode_right (w : Bool) (q : Fin 5) :
    (decode and or xor true w true (bitsOf q).1 (bitsOf q).2.1 (bitsOf q).2.2).r0.at q = !w ∧
    (decode and or xor true w true (bitsOf q).1 (bitsOf q).2.1 (bitsOf q).2.2).r1.at q = w := by
  revert w q
  decide

theorem Tab.decode_at (T : Tab Bool) (q : Fin 5) (x : Bool) :
    (T.decode and or xor true x).at q = busyBeaverOnes_five_wanted.decode and or xor true
      (T.w.at q x) (T.d.at q x) (T.code q x).1 (T.code q x).2.1 (T.code q x).2.2 := by
  fin_cases q <;> cases x <;> rfl

theorem moveBlocks_zero (I : Instr Bool) (d0 d1 : ℕ) {γ : Type} (ds : List γ) (i j : ℕ)
    (hj : j < ds.length) (hd : i + j = d0) (q : Fin 5) (h : I.r0.at q = true) :
    ((moveBlocks and or false true I d0 d1 ds i).getD j (.all false)).at q = true := by
  induction ds generalizing i j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons d ds ih =>
    cases j with
    | zero =>
      have : Nat.beq i d0 = true := by subst hd; exact Nat.beq_refl i
      change (Five.at (Bool.rec (Bool.rec (.all false) I.r1 (Nat.beq i d1))
        (Bool.rec I.r0 (Five.mulAdd and or true I.r0 I.r1) (Nat.beq i d1)) (Nat.beq i d0)) q) = true
      rw [this]
      cases Nat.beq i d1
      · exact h
      · change (Five.mulAdd and or true I.r0 I.r1).at q = true
        rw [Five.at_mulAdd, h]
        rfl
    | succ j => exact ih (Nat.succ i) j (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem moveBlocks_one (I : Instr Bool) (d0 d1 : ℕ) {γ : Type} (ds : List γ) (i j : ℕ)
    (hj : j < ds.length) (hd : i + j = d1) (q : Fin 5) (h : I.r1.at q = true) :
    ((moveBlocks and or false true I d0 d1 ds i).getD j (.all false)).at q = true := by
  induction ds generalizing i j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons d ds ih =>
    cases j with
    | zero =>
      have : Nat.beq i d1 = true := by subst hd; exact Nat.beq_refl i
      change (Five.at (Bool.rec (Bool.rec (.all false) I.r1 (Nat.beq i d1))
        (Bool.rec I.r0 (Five.mulAdd and or true I.r0 I.r1) (Nat.beq i d1)) (Nat.beq i d0)) q) = true
      rw [this]
      cases Nat.beq i d0
      · exact h
      · change (Five.mulAdd and or true I.r0 I.r1).at q = true
        rw [Five.at_mulAdd, h, Bool.or_true]
    | succ j => exact ih (Nat.succ i) j (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem pullRow_zero {I : Instr Bool} {c0 c1 : Five (Row Bool)} {r : Row Bool} {q : Fin 5}
    {k : Option (ℕ × Fin 5)} (h : I.l0.at q = true) (hk : (c0.at q).at k = true) :
    (pullRow and or false I c0 c1 r).at k = true := by
  simp only [pullRow, Row.at_mulAdd]
  fin_cases q <;> simp only [Five.at] at h hk <;> simp [h, hk]

theorem pullRow_one {I : Instr Bool} {c0 c1 : Five (Row Bool)} {r : Row Bool} {q : Fin 5}
    {k : Option (ℕ × Fin 5)} (h : I.l1.at q = true) (hk : (c1.at q).at k = true) :
    (pullRow and or false I c0 c1 r).at k = true := by
  simp only [pullRow, Row.at_mulAdd]
  fin_cases q <;> simp only [Five.at] at h hk <;> simp [h, hk]

theorem meets_some {r : Row Bool} {acc : List (Five Bool)} {l : ℕ} {q : Fin 5}
    (h1 : r.at (some (l, q)) = true) (h2 : (acc.getD l (.all false)).at q = true) :
    meets and or false r acc = true := by
  obtain ⟨b, s⟩ := r
  simp only [meets, Bool.or_eq_true_iff]
  right
  simp only [Row.at] at h1
  induction b generalizing acc l with
  | nil => simp [Five.at_all] at h1
  | cons x xs ih =>
    refine Bool.or_eq_true_iff.mpr ?_
    cases l with
    | zero =>
      left
      by_contra hne
      have := union_eq_false (Bool.eq_false_of_not_eq_true hne) q
      rw [Five.at_zip, nth_eq_getD, h2, Bool.and_true] at this
      rw [List.getD_cons_zero, this] at h1
      exact absurd h1 (by simp)
    | succ l =>
      right
      refine ih (l := l) ?_ (by simpa using h1)
      cases acc with
      | nil => simpa using h2
      | cons y ys => simpa using h2

/-- The states of the first automaton stay below their number, and blanks keep the start state. -/
noncomputable def dfaOK (ds : List (ℕ × ℕ)) : Bool :=
  and (Nat.blt 0 ds.length) (and (Nat.beq (nth (0, 0) ds 0).1 0)
    (ds.all fun d => and (Nat.blt d.1 ds.length) (Nat.blt d.2 ds.length)))

theorem excess_of_union {γ : Type} {F : Five γ} {g : γ → Row Bool} {G : Five (Row Bool)}
    (h : ((F.map g).zip (Row.excess and or xor false) G).union or = false) (q : Fin 5)
    (k : Option (ℕ × Fin 5)) (hk : (g (F.at q)).at k = true) : (G.at q).at k = true := by
  have := union_eq_false h q
  rw [Five.at_zip, Five.at_map] at this
  exact Row.excess_eq_false this k hk

theorem not_halts_of_autBad {T : Tab Bool} {M : Machine 5} (hT : TabFits T M) {R : Aut Bool}
    {acc : List (Five Bool)} {ds : List (ℕ × ℕ)} (hds : dfaOK ds = true)
    (h : autBad and or xor false true T R acc ds = false) : ¬ Halts M := by
  unfold dfaOK at hds
  simp only [Bool.and_eq_true_iff, List.all_eq_true] at hds
  obtain ⟨hpos, hzero, hrange⟩ := hds
  have hpos : 0 < ds.length := by simpa using hpos
  have hrange : ∀ l < ds.length, (nth (0, 0) ds l).1 < ds.length ∧
      (nth (0, 0) ds l).2 < ds.length := by
    intro l hl
    simpa using hrange _ (nth_mem (0, 0) hl)
  obtain ⟨hstart, h⟩ := Bool.or_eq_false_iff.mp h
  have h := fun l hl => unionBelow_eq_false (l := l) h hl
  let S := Fin ds.length
  let δ : S → Bool → S := fun l b => match b with
    | false => ⟨_, (hrange l l.2).1⟩
    | true => ⟨_, (hrange l l.2).2⟩
  let J := Option (S × Fin 5)
  let mat : Bool → List (Five (Row Bool)) := fun x => match x with
    | false => R.m0
    | true => R.m1
  let down : J → Option (ℕ × Fin 5) := Option.map fun p => (p.1.1, p.2)
  let row : Bool → S → Fin 5 → Row Bool := fun x l q => (nth (.all (.none false)) (mat x) l).at q
  let N : Bool → J → J → Prop := fun x j k => match j with
    | none => k = none
    | some (l, q) => (row x l q).at (down k) = true
  let accept : J → Prop := fun j => match j with
    | none => True
    | some (l, q) => (nth (.all false) acc l).at q = true
  have hmove : ∀ (l : S) q x k, (moveRow and or false true ((T.decode and or xor true x).at q)
      (δ l false).1 (δ l true).1 ds).at k = true → (row x l q).at k = true := by
    intro l q x k hk
    obtain ⟨-, h⟩ := Bool.or_eq_false_iff.mp (h l l.2)
    obtain ⟨h, -⟩ := Bool.or_eq_false_iff.mp h
    obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp h
    cases x
    · exact excess_of_union h0 q k hk
    · exact excess_of_union h1 q k hk
  have hpull : ∀ (l : S) b q x k, (pullRow and or false ((T.decode and or xor true x).at q)
      (follow and or false (nth (.all (.none false)) (mat b) l) R.m0)
      (follow and or false (nth (.all (.none false)) (mat b) l) R.m1) (.none false)).at k = true →
      (row x (δ l b) q).at k = true := by
    intro l b q x k hk
    obtain ⟨-, h⟩ := Bool.or_eq_false_iff.mp (h l l.2)
    obtain ⟨-, h⟩ := Bool.or_eq_false_iff.mp h
    obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp h
    cases b
    · obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp h0
      cases x
      · exact excess_of_union h0 q k hk
      · exact excess_of_union h1 q k hk
    · obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp h1
      cases x
      · exact excess_of_union h0 q k hk
      · exact excess_of_union h1 q k hk
  have hcomb : ∀ (l : S) b (q' : Fin 5) w k j, (row b l q').at (down k) = true → N w k j →
      ((follow and or false (nth (.all (.none false)) (mat b) l) (mat w)).at q').at (down j)
        = true := by
    intro l b q' w k j hk hj
    rw [follow, Five.at_map]
    match k with
    | none =>
      have : j = none := hj
      subst this
      exact combine_none hk _ _
    | some (l₁, q₁) =>
      refine combine_some (l := l₁) (q := q₁) hk ?_
      have hj : ((nth (.all (.none false)) (mat w) l₁).at q₁).at (down j) = true := hj
      rwa [nth_eq_getD] at hj
  apply BackwardClosed.not_halts (S := S) (J := J) hT (δ := δ) (s₀ := ⟨0, hpos⟩)
    (st := fun l q => some (l, q)) (N := N) (acc := accept) (sink := none)
  refine ⟨?_, fun j k hj hk => ?_, trivial, fun x => rfl, fun l q x h0 => ?_,
    fun l q x q' hq' hd => ?_, fun l q x q' b hq' hd k j hk hj => ?_, ?_⟩
  · exact Fin.ext (Nat.eq_of_beq_eq_true hzero)
  · match j with
    | none => trivial
    | some (l, q) =>
      obtain ⟨h, -⟩ := Bool.or_eq_false_iff.mp (h l l.2)
      have := union_eq_false h q
      rw [Five.at_zip, Five.at_map] at this
      have hm : meets and or false (row false l q) acc = true := by
        match k with
        | none =>
          have hj : (row false l q).h = true := hj
          rw [meets, hj, Bool.true_or]
        | some (l₁, q₁) =>
          have hk : (nth (.all false) acc l₁).at q₁ = true := hk
          rw [nth_eq_getD] at hk
          exact meets_some (l := l₁) (q := q₁) hj hk
      change (nth (.all false) acc l).at q = true
      change (and (meets and or false (row false l q) acc) (xor (meets and or false (row false l q)
        acc) ((nth (.all false) acc l).at q))) = false at this
      rw [hm] at this
      simpa using this
  · apply hmove l q x none
    change ((T.decode and or xor true x).at q).u = true
    rw [Tab.decode_at, h0]
    exact decode_undef _ _
  · apply hmove l q x (some ((δ l (T.w.at q x)).1, q'))
    have hI := decode_right (T.w.at q x) q'
    rw [← hq'] at hI
    have hdec := Tab.decode_at T q x
    rw [hd] at hdec
    rw [← hdec] at hI
    cases hw : T.w.at q x
    · rw [hw] at hI
      exact moveBlocks_zero _ _ _ ds 0 _ (δ l false).2 (Nat.zero_add _) q' hI.1
    · rw [hw] at hI
      exact moveBlocks_one _ _ _ ds 0 _ (δ l true).2 (Nat.zero_add _) q' hI.2
  · apply hpull l b q x (down j)
    have hI := decode_left (T.w.at q x) q'
    rw [← hq'] at hI
    have hdec := Tab.decode_at T q x
    rw [hd] at hdec
    rw [← hdec] at hI
    have := hcomb l b q' (T.w.at q x) k j hk hj
    cases hw : T.w.at q x
    · rw [hw] at hI this
      exact pullRow_zero hI.1 this
    · rw [hw] at hI this
      exact pullRow_one hI.2 this
  · change ¬ (nth (.all false) acc 0).at 0 = true
    change (nth (.all false) acc 0).a = false at hstart
    simp [Five.at, hstart]

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
