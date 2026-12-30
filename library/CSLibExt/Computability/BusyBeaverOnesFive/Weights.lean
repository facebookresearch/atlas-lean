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
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import Mathlib.Tactic

/-!
# Weighted automata

Two automata read the two sides of the tape, starting far away from the head, and add up weights.
If the difference of the two weights is determined by the states of the automata, the state of
the machine and the scanned symbol, a finite search shows that a machine never reaches an
undefined instruction.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The instruction with number `2 * c + a` of the machine with code `T`, where `c` is the number
of a state, counted from one, and `a` the scanned symbol: five binary digits with the written
symbol, the movement to the right, and the number of the next state. -/
def digits (T c a : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.add (Nat.mul 10 c) (Nat.mul 5 a))) 32

/-- The partial machine with code `T`. -/
def prog (T : ℕ) : Program := fun q a =>
  (fun x => if x / 4 = 0 then none else
    some (decide (x % 2 = 1), decide (x / 2 % 2 = 1), Fin.ofNat 5 (x / 4 - 1)))
    (digits T (q.val + 1) a.toNat)

/-- A row of an automaton: the next states and the weights for both symbols, a lower bound for the
total weight in this state, and a strict upper bound, where zero means that there is none. -/
structure Edge where
  n0 : ℕ
  w0 : ℕ
  n1 : ℕ
  w1 : ℕ
  lo : ℕ
  hi : ℕ

/-- The row of a state; all other states lead to the state `1000`. -/
def rowOf : List Edge → ℕ → Edge
  | [], _ => ⟨1000, 0, 1000, 0, 0, 0⟩
  | ρ :: _, 0 => ρ
  | _ :: A, n + 1 => rowOf A n

/-- The next state for the symbol `b`. -/
def Edge.to (ρ : Edge) (b : Bool) : ℕ := bif b then ρ.n1 else ρ.n0

/-- The weight for the symbol `b`. -/
def Edge.wt (ρ : Edge) (b : Bool) : ℕ := bif b then ρ.w1 else ρ.w0

/-- The state and the total weight after reading one side of the tape, whose first entry is the
cell next to the head. -/
def readSide (A : List Edge) : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | b :: u => ((rowOf A (readSide A u).1).to b, (readSide A u).2 + (rowOf A (readSide A u).1).wt b)

/-- The bounds of a row hold after a transition with weight `w` from a state with bounds `lo` and
`hi`. -/
def boundOK (A : List Edge) (lo hi n w : ℕ) : Bool :=
  (fun ρ : Edge => and (Nat.ble ρ.lo (Nat.add lo w))
    (or (Nat.beq ρ.hi 0) (and (Nat.blt 0 hi) (Nat.ble (Nat.add hi w) ρ.hi)))) (rowOf A n)

/-- All bounds are correct, and the table is small. -/
def boundsOK (A : List Edge) : Bool :=
  and (and (Nat.beq (rowOf A 0).lo 0) (Nat.ble A.length 1000)) (A.all fun ρ =>
    and (and (Nat.ble ρ.w0 32) (Nat.ble ρ.w1 32))
      (and (boundOK A ρ.lo ρ.hi ρ.n0 ρ.w0) (boundOK A ρ.lo ρ.hi ρ.n1 ρ.w1)))

/-- The number that stands for the states `l` and `r` of the automata, the instruction `t` and the
difference `e` of the weights. -/
def entry (l r t e : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul l 1024) r) 16) t) 16384) e

/-- No weights in the two states have the difference `e`. -/
def apart (A B : List Edge) (K l r e : ℕ) : Bool :=
  (fun α β : Edge => or (and (Nat.blt 0 α.hi) (Nat.ble (Nat.add α.hi K) (Nat.add β.lo e)))
    (and (Nat.blt 0 β.hi) (Nat.ble (Nat.add β.hi e) (Nat.add α.lo K)))) (rowOf A l) (rowOf B r)

/-- Add the entry `x` unless `b` holds. -/
def addUnless (b : Bool) (x : ℕ) (xs : List ℕ) : List ℕ := bif b then xs else x :: xs

/-- The entries for all ways to enter the state `x` of an automaton: `f i a w` is the entry for the
state `i`, the symbol `a` and the weight `w`, and `g i a w` tells whether it can be left out. -/
def entering (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → Bool) (x : ℕ) : List Edge → ℕ → List ℕ
  | [], _ => []
  | ρ :: A, i => (fun xs => (fun ys => bif Nat.beq ρ.n0 x then
      addUnless (g i 0 ρ.w0) (f i 0 ρ.w0) ys else ys)
    (bif Nat.beq ρ.n1 x then addUnless (g i 1 ρ.w1) (f i 1 ρ.w1) xs else xs))
    (entering f g x A (Nat.succ i))

/-- The entries after a move to the right into the state with number `n`, for a written symbol `w`,
from the states `l` and `r` with difference `e`. -/
def goRight (A B : List Edge) (K l r e : ℕ) (w : Bool) (n : ℕ) : Option (List ℕ) :=
  (fun l' e' => bif or (Nat.ble A.length l') (Nat.ble 16000 e) then none else
    some ((fun xs => bif Nat.beq r 0 then entry l' 0 (Nat.mul 2 n) e' :: xs else xs)
      (entering (fun i s b => entry l' i (Nat.add (Nat.mul 2 n) s) (Nat.add e' b))
        (fun i _ b => apart A B K l' i (Nat.add e' b)) r B 0)))
    ((rowOf A l).to w) (Nat.add e ((rowOf A l).wt w))

/-- The entries after a move to the left. -/
def goLeft (A B : List Edge) (K l r e : ℕ) (w : Bool) (n : ℕ) : Option (List ℕ) :=
  (fun r' e' => bif or (Nat.ble B.length r') (Nat.blt e 64) then none else
    some ((fun xs => bif Nat.beq l 0 then entry 0 r' (Nat.mul 2 n) e' :: xs else xs)
      (entering (fun i s b => entry i r' (Nat.add (Nat.mul 2 n) s) (Nat.sub e' b))
        (fun i _ b => apart A B K i r' (Nat.sub e' b)) l A 0)))
    ((rowOf B r).to w) (Nat.sub e ((rowOf B r).wt w))

/-- The entries that can follow an entry, unless an instruction or a transition is undefined. -/
def followAt (T : ℕ) (A B : List Edge) (K l r t e : ℕ) : Option (List ℕ) :=
  (fun a => bif or (Nat.beq (Nat.div a 4) 0) (Nat.blt 5 (Nat.div a 4)) then none else
      bif Nat.beq (Nat.mod (Nat.div a 2) 2) 1
      then goRight A B K l r e (Nat.beq (Nat.mod a 2) 1) (Nat.div a 4)
      else goLeft A B K l r e (Nat.beq (Nat.mod a 2) 1) (Nat.div a 4))
    (digits T (Nat.div t 2) (Nat.mod t 2))

/-- The entries that can follow the entry with number `x`. -/
def follow (T : ℕ) (A B : List Edge) (K x : ℕ) : Option (List ℕ) :=
  followAt T A B K (Nat.div x 268435456) (Nat.mod (Nat.div x 262144) 1024)
    (Nat.mod (Nat.div x 16384) 16) (Nat.mod x 16384)

/-- Membership in a list of numbers. -/
def isIn (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => bif Nat.beq x y then true else isIn x ys

/-- Collect all entries that can be reached; `false` if an instruction is undefined or the fuel is
too small. -/
def collect (F : ℕ → Option (List ℕ)) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | n + 1, x :: todo, acc => match F x with
    | none => false
    | some xs => (fun p : List ℕ × List ℕ => collect F n p.1 p.2)
      (xs.foldl (fun p y => bif isIn y p.2 then p else (y :: p.1, y :: p.2)) (todo, acc))

/-- The machine with code `T` never reaches an undefined instruction. -/
def weightsCheck (T : ℕ) (A B : List Edge) (K fuel : ℕ) : Bool :=
  and (and (and (boundsOK A) (boundsOK B))
    (and (and (Nat.blt K 16384) (Nat.blt 0 A.length)) (Nat.blt 0 B.length)))
    (collect (follow T A B K) fuel [entry 0 0 2 K] [entry 0 0 2 K])

/-! ### Correctness -/

theorem ble_eq_false {m n : ℕ} (h : Nat.ble m n = false) : n < m := by
  by_contra hh
  rw [(Nat.ble_eq ..).mpr (Nat.le_of_not_lt hh)] at h
  exact absurd h (by simp)

theorem blt_eq_false {m n : ℕ} (h : Nat.blt m n = false) : n ≤ m :=
  Nat.le_of_lt_succ (ble_eq_false h)

theorem beq_eq_false {m n : ℕ} (h : Nat.beq m n = false) : m ≠ n := fun hh => by
  rw [(Nat.beq_eq ..).mpr hh] at h
  exact absurd h (by simp)

theorem mem_consIf {x y : ℕ} {xs : List ℕ} (h : x ∈ xs) (b : Bool) :
    x ∈ (bif b then y :: xs else xs) := by
  cases b
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem rowOf_of_le {A : List Edge} {n : ℕ} (h : A.length ≤ n) :
    rowOf A n = ⟨1000, 0, 1000, 0, 0, 0⟩ := by
  induction A generalizing n with
  | nil => rfl
  | cons ρ A ih =>
    cases n with
    | zero => exact absurd h (by simp)
    | succ n => exact ih (by simpa using h)

theorem rowOf_mem {A : List Edge} {n : ℕ} (h : n < A.length) : rowOf A n ∈ A := by
  induction A generalizing n with
  | nil => exact absurd h (Nat.not_lt_zero n)
  | cons ρ A ih =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih (by simpa using h))

theorem boundOK_iff {A : List Edge} {lo hi n w : ℕ} (h : boundOK A lo hi n w = true) :
    (rowOf A n).lo ≤ lo + w ∧
      ((rowOf A n).hi = 0 ∨ (0 < hi ∧ hi + w ≤ (rowOf A n).hi)) := by
  simpa [boundOK] using h

theorem boundsOK_row {A : List Edge} (h : boundsOK A = true) {n : ℕ} (hn : n < A.length)
    (b : Bool) : (rowOf A n).wt b ≤ 32 ∧
      boundOK A (rowOf A n).lo (rowOf A n).hi ((rowOf A n).to b) ((rowOf A n).wt b) = true := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  have := List.all_eq_true.mp h _ (rowOf_mem hn)
  simp only [Bool.and_eq_true_iff, Nat.ble_eq] at this
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := this
  cases b
  · exact ⟨h0, h2⟩
  · exact ⟨h1, h3⟩

theorem boundsOK_length {A : List Edge} (h : boundsOK A = true) :
    (rowOf A 0).lo = 0 ∧ A.length ≤ 1000 := by
  obtain ⟨h, _⟩ := Bool.and_eq_true_iff.mp h
  simpa using h

theorem readSide_bounds {A : List Edge} (h : boundsOK A = true)
    (h0 : (rowOf A 0).hi = 0 ∨ 0 < (rowOf A 0).hi) (u : List Bool) :
    (rowOf A (readSide A u).1).lo ≤ (readSide A u).2 ∧
      ((rowOf A (readSide A u).1).hi = 0 ∨
        (readSide A u).2 < (rowOf A (readSide A u).1).hi) := by
  obtain ⟨hlo, hlen⟩ := boundsOK_length h
  induction u with
  | nil => exact ⟨hlo.le, h0⟩
  | cons b u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [readSide]
    generalize (readSide A u).1 = s at *
    generalize (readSide A u).2 = x at *
    by_cases hs : s < A.length
    · obtain ⟨h1, h2⟩ := boundOK_iff (boundsOK_row h hs b).2
      refine ⟨by omega, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact .inl h2
      · exact .inr (by omega)
    · rw [rowOf_of_le (Nat.le_of_not_lt hs)]
      have : (Edge.to ⟨1000, 0, 1000, 0, 0, 0⟩ b) = 1000 := by cases b <;> rfl
      rw [this, rowOf_of_le hlen]
      exact ⟨Nat.zero_le _, .inl rfl⟩

theorem mem_entering {f : ℕ → ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℕ → Bool} {x : ℕ} {A : List Edge} {i : ℕ}
    (hi : i < A.length) {b : Bool} (hx : (rowOf A i).to b = x) (j : ℕ) :
    g (j + i) b.toNat ((rowOf A i).wt b) = true ∨
      f (j + i) b.toNat ((rowOf A i).wt b) ∈ entering f g x A j := by
  have hadd : ∀ (c : Bool) (y : ℕ) (ys : List ℕ), c = true ∨ y ∈ addUnless c y ys := by
    intro c y ys
    cases c
    · exact .inr List.mem_cons_self
    · exact .inl rfl
  have hadd' : ∀ (c : Bool) (y z : ℕ) (ys : List ℕ), y ∈ ys → y ∈ addUnless c z ys := by
    intro c y z ys h
    cases c
    · exact List.mem_cons_of_mem _ h
    · exact h
  induction A generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons ρ A ih =>
    cases i with
    | zero =>
      have hx : ρ.to b = x := hx
      change g j b.toNat (ρ.wt b) = true ∨ f j b.toNat (ρ.wt b) ∈ entering f g x (ρ :: A) j
      cases b
      · have h0 : Nat.beq ρ.n0 x = true := (Nat.beq_eq ..).mpr hx
        simp only [entering, h0, Bool.cond_true]
        exact hadd _ _ _
      · have h1 : Nat.beq ρ.n1 x = true := (Nat.beq_eq ..).mpr hx
        simp only [entering, h1, Bool.cond_true]
        rcases hadd (g j 1 ρ.w1) (f j 1 ρ.w1) (entering f g x A (Nat.succ j)) with h | h
        · exact .inl h
        · right
          cases Nat.beq ρ.n0 x
          · exact h
          · exact hadd' _ _ _ _ h
    | succ i =>
      rcases ih (i := i) (by simpa using hi) hx (j + 1) with h | h
      · left
        rw [← h]
        congr 1
        omega
      · right
        rw [show j + (i + 1) = j + 1 + i by omega]
        change f (j + 1 + i) b.toNat ((rowOf A i).wt b) ∈ entering f g x (ρ :: A) j
        simp only [entering]
        cases Nat.beq ρ.n0 x <;> cases Nat.beq ρ.n1 x <;>
          simp only [Bool.cond_true, Bool.cond_false]
        · exact h
        · exact hadd' _ _ _ _ h
        · exact hadd' _ _ _ _ h
        · exact hadd' _ _ _ _ (hadd' _ _ _ _ h)

theorem isIn_iff (x : ℕ) (xs : List ℕ) : isIn x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [isIn]
  | cons y ys ih =>
    simp only [isIn, List.mem_cons]
    cases h : Nat.beq x y with
    | false =>
      rw [Bool.cond_false, ih]
      have : x ≠ y := fun e => by simp [e] at h
      simp [this]
    | true =>
      have : x = y := by simpa using h
      simp [this]

theorem collect_sound {F : ℕ → Option (List ℕ)} {n : ℕ} {todo acc : List ℕ}
    (h : collect F n todo acc = true)
    (H : ∀ x ∈ acc, x ∈ todo ∨ ∃ xs, F x = some xs ∧ ∀ y ∈ xs, y ∈ acc) :
    ∃ acc' : List ℕ, (∀ x ∈ acc, x ∈ acc') ∧
      ∀ x ∈ acc', ∃ xs, F x = some xs ∧ ∀ y ∈ xs, y ∈ acc' := by
  induction n generalizing todo acc with
  | zero =>
    cases todo with
    | nil => exact ⟨acc, fun _ h => h, fun x hx => (H x hx).resolve_left (by simp)⟩
    | cons x todo => exact absurd h (by simp [collect])
  | succ n ih =>
    cases todo with
    | nil => exact ⟨acc, fun _ h => h, fun x hx => (H x hx).resolve_left (by simp)⟩
    | cons x todo =>
      simp only [collect] at h
      cases hF : F x with
      | none => rw [hF] at h; exact absurd h (by simp)
      | some xs =>
        rw [hF] at h
        have key : ∀ (xs : List ℕ) (p : List ℕ × List ℕ),
            (∀ y ∈ xs, y ∈ (xs.foldl (fun p y => bif isIn y p.2 then p
              else (y :: p.1, y :: p.2)) p).2) ∧
            (∀ y ∈ p.2, y ∈ (xs.foldl (fun p y => bif isIn y p.2 then p
              else (y :: p.1, y :: p.2)) p).2) ∧
            (∀ y ∈ (xs.foldl (fun p y => bif isIn y p.2 then p
              else (y :: p.1, y :: p.2)) p).2, y ∈ p.2 ∨ y ∈ (xs.foldl (fun p y =>
                bif isIn y p.2 then p else (y :: p.1, y :: p.2)) p).1) ∧
            (∀ y ∈ p.1, y ∈ (xs.foldl (fun p y => bif isIn y p.2 then p
              else (y :: p.1, y :: p.2)) p).1) := by
          intro xs
          induction xs with
          | nil => exact fun p => ⟨by simp, fun _ h => h, fun _ h => .inl h, fun _ h => h⟩
          | cons z xs ihx =>
            intro p
            rw [List.foldl_cons]
            obtain ⟨k1, k2, k3, k4⟩ := ihx (bif isIn z p.2 then p else (z :: p.1, z :: p.2))
            generalize hq : (bif isIn z p.2 then p else (z :: p.1, z :: p.2)) = q at *
            generalize xs.foldl (fun p y => bif isIn y p.2 then p else (y :: p.1, y :: p.2)) q =
              r at *
            cases hz : isIn z p.2 with
            | true =>
              rw [hz, Bool.cond_true] at hq
              subst hq
              refine ⟨fun y hy => ?_, k2, k3, k4⟩
              rcases List.mem_cons.mp hy with rfl | hy
              · exact k2 _ ((isIn_iff _ _).mp hz)
              · exact k1 y hy
            | false =>
              rw [hz, Bool.cond_false] at hq
              subst hq
              refine ⟨fun y hy => ?_, fun y hy => k2 y (List.mem_cons_of_mem _ hy), fun y hy => ?_,
                fun y hy => k4 y (List.mem_cons_of_mem _ hy)⟩
              · rcases List.mem_cons.mp hy with rfl | hy
                · exact k2 _ List.mem_cons_self
                · exact k1 y hy
              · rcases k3 y hy with h | h
                · rcases List.mem_cons.mp h with rfl | h
                  · exact .inr (k4 _ List.mem_cons_self)
                  · exact .inl h
                · exact .inr h
        obtain ⟨k1, k2, k3, k4⟩ := key xs (todo, acc)
        obtain ⟨acc', h1, h2⟩ := ih h (by
          intro y hy
          rcases k3 y hy with hy' | hy'
          · rcases H y hy' with ht | ⟨ys, hys, hyy⟩
            · rcases List.mem_cons.mp ht with rfl | ht
              · exact .inr ⟨xs, hF, k1⟩
              · exact .inl (k4 y ht)
            · exact .inr ⟨ys, hys, fun z hz => k2 z (hyy z hz)⟩
          · exact .inl hy')
        exact ⟨acc', fun y hy => h1 y (k2 y hy), h2⟩

theorem entry_parts {l r t e : ℕ} (hr : r < 1024) (ht : t < 16) (he : e < 16384) :
    entry l r t e % 16384 = e ∧ entry l r t e / 16384 % 16 = t ∧
      entry l r t e / 262144 % 1024 = r ∧ entry l r t e / 268435456 = l := by
  unfold entry
  simp only [Nat.add_eq, Nat.mul_eq]
  omega

/-- The entry of a configuration is in the list. -/
def Listed (A B : List Edge) (K : ℕ) (acc : List ℕ) (c : Conf) : Prop :=
  ∃ e, e < 16384 ∧ (readSide A c.l).2 + K = (readSide B c.r.tail).2 + e ∧
    (readSide A c.l).1 < A.length ∧ (readSide B c.r.tail).1 < B.length ∧
    entry (readSide A c.l).1 (readSide B c.r.tail).1
      (2 * (c.q.val + 1) + (c.r.headD false).toNat) e ∈ acc

theorem apart_eq_false {A B : List Edge} {K l r e x y : ℕ} (hxy : x + K = y + e)
    (hx : (rowOf A l).lo ≤ x ∧ ((rowOf A l).hi = 0 ∨ x < (rowOf A l).hi))
    (hy : (rowOf B r).lo ≤ y ∧ ((rowOf B r).hi = 0 ∨ y < (rowOf B r).hi)) :
    apart A B K l r e = false := by
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  simp only [apart, Bool.or_eq_true_iff, Bool.and_eq_true_iff, Nat.blt_eq, Nat.ble_eq,
    Nat.add_eq] at h
  omega

/-- What has to be checked for the cells of one side after the head has moved away from it. -/
theorem side_cases (B : List Edge) (hB : boundsOK B = true) (u : List Bool) :
    (u = [] ∧ (readSide B u) = (0, 0)) ∨ ∃ b v, u = b :: v ∧
      (readSide B u).1 = (rowOf B (readSide B v).1).to b ∧
      (readSide B u).2 = (readSide B v).2 + (rowOf B (readSide B v).1).wt b ∧
      ((readSide B u).1 < B.length → (readSide B v).1 < B.length) := by
  cases u with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons b v =>
    refine .inr ⟨b, v, rfl, rfl, rfl, fun h => ?_⟩
    by_contra hv
    simp only [readSide] at h
    rw [rowOf_of_le (Nat.le_of_not_lt hv)] at h
    have := (boundsOK_length hB).2
    cases b
    · change 1000 < _ at h
      omega
    · change 1000 < _ at h
      omega

theorem goRight_sound {A B : List Edge} {K : ℕ} {acc xs : List ℕ} {cl cr : List Bool} {e n : ℕ}
    {w : Bool} (hA : boundsOK A = true) (hB : boundsOK B = true)
    (hsum : (readSide A cl).2 + K = (readSide B cr).2 + e)
    (hl : (readSide A cl).1 < A.length) (hr : (readSide B cr).1 < B.length) (q' : Fin 5)
    (hn : n = q'.val + 1)
    (hxs : goRight A B K (readSide A cl).1 (readSide B cr).1 e w n = some xs)
    (hin : ∀ y ∈ xs, y ∈ acc) : Listed A B K acc ⟨w :: cl, q', cr⟩ := by
  subst hn
  have hA0 : (rowOf A 0).hi = 0 ∨ 0 < (rowOf A 0).hi := Nat.eq_zero_or_pos _
  have hB0 : (rowOf B 0).hi = 0 ∨ 0 < (rowOf B 0).hi := Nat.eq_zero_or_pos _
  simp only [goRight] at hxs
  have hw := (boundsOK_row hA hl w).1
  cases hc : or (Nat.ble A.length ((rowOf A (readSide A cl).1).to w)) (Nat.ble 16000 e) with
  | true => rw [hc] at hxs; exact absurd hxs (by simp)
  | false =>
  rw [hc, Bool.cond_false, Option.some.injEq] at hxs
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hc
  have h1 := ble_eq_false h1
  have h2 := ble_eq_false h2
  rcases side_cases B hB cr with ⟨rfl, h0⟩ | ⟨b, v, rfl, hs, hx, hlen⟩
  · refine ⟨e + (rowOf A (readSide A cl).1).wt w, by omega, ?_, h1, ?_, hin _ ?_⟩
    · rw [h0] at hsum
      simp only [readSide, List.tail_nil]
      simp only at hsum
      omega
    · rw [h0] at hr
      exact hr
    · rw [← hxs, h0]
      simp only [readSide, Nat.beq_refl, Bool.cond_true, List.tail_nil, List.headD_nil,
        Bool.toNat_false]
      exact List.mem_cons_self
  · have hv := hlen hr
    have hb := (boundsOK_row hB hv b).1
    refine ⟨e + (rowOf A (readSide A cl).1).wt w + (rowOf B (readSide B v).1).wt b, by omega, ?_,
      h1, hv, hin _ ?_⟩
    · simp only [List.tail_cons]
      rw [hx] at hsum
      simp only [readSide]
      omega
    · rw [← hxs]
      have key := mem_entering (f := fun i s b => entry ((rowOf A (readSide A cl).1).to w) i
        (Nat.add (Nat.mul 2 (q'.val + 1)) s)
        (Nat.add (Nat.add e ((rowOf A (readSide A cl).1).wt w)) b))
        (g := fun i _ b => apart A B K ((rowOf A (readSide A cl).1).to w) i
          (Nat.add (Nat.add e ((rowOf A (readSide A cl).1).wt w)) b)) hv hs.symm 0
      simp only [Nat.zero_add] at key
      rcases key with key | key
      · rw [apart_eq_false (x := (readSide A (w :: cl)).2) (y := (readSide B v).2)] at key
        · exact absurd key (by simp)
        · rw [hx] at hsum
          simp only [readSide, Nat.add_eq]
          omega
        · exact readSide_bounds hA hA0 (w :: cl)
        · exact readSide_bounds hB hB0 v
      · have : entry (readSide A (w :: cl)).1 (readSide B (b :: v).tail).1
            (2 * (q'.val + 1) + ((b :: v).headD false).toNat)
            (e + (rowOf A (readSide A cl).1).wt w + (rowOf B (readSide B v).1).wt b) ∈
            entering (fun i s b => entry ((rowOf A (readSide A cl).1).to w) i
              (Nat.add (Nat.mul 2 (q'.val + 1)) s)
              (Nat.add (Nat.add e ((rowOf A (readSide A cl).1).wt w)) b))
              (fun i _ b => apart A B K ((rowOf A (readSide A cl).1).to w) i
              (Nat.add (Nat.add e ((rowOf A (readSide A cl).1).wt w)) b))
              (readSide B (b :: v)).1 B 0 := by
          exact key
        exact mem_consIf this _

theorem goLeft_sound {A B : List Edge} {K : ℕ} {acc xs : List ℕ} {cl cr : List Bool} {e n : ℕ}
    {w : Bool} (hA : boundsOK A = true) (hB : boundsOK B = true) (he : e < 16384)
    (hsum : (readSide A cl).2 + K = (readSide B cr).2 + e)
    (hl : (readSide A cl).1 < A.length) (hr : (readSide B cr).1 < B.length) (q' : Fin 5)
    (hn : n = q'.val + 1)
    (hxs : goLeft A B K (readSide A cl).1 (readSide B cr).1 e w n = some xs)
    (hin : ∀ y ∈ xs, y ∈ acc) : Listed A B K acc ⟨cl.tail, q', cl.headD false :: w :: cr⟩ := by
  subst hn
  have hA0 : (rowOf A 0).hi = 0 ∨ 0 < (rowOf A 0).hi := Nat.eq_zero_or_pos _
  have hB0 : (rowOf B 0).hi = 0 ∨ 0 < (rowOf B 0).hi := Nat.eq_zero_or_pos _
  simp only [goLeft] at hxs
  have hw := (boundsOK_row hB hr w).1
  cases hc : or (Nat.ble B.length ((rowOf B (readSide B cr).1).to w)) (Nat.blt e 64) with
  | true => rw [hc] at hxs; exact absurd hxs (by simp)
  | false =>
  rw [hc, Bool.cond_false, Option.some.injEq] at hxs
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hc
  have h1 := ble_eq_false h1
  have h2 := blt_eq_false h2
  rcases side_cases A hA cl with ⟨rfl, h0⟩ | ⟨b, v, rfl, hs, hx, hlen⟩
  · refine ⟨e - (rowOf B (readSide B cr).1).wt w, by omega, ?_, ?_, h1, hin _ ?_⟩
    · rw [h0] at hsum
      simp only [readSide, List.tail_nil, List.tail_cons]
      simp only at hsum
      omega
    · rw [h0] at hl
      exact hl
    · rw [← hxs, h0]
      simp only [readSide, Nat.beq_refl, Bool.cond_true, List.tail_nil, List.headD_nil,
        List.headD_cons, List.tail_cons, Bool.toNat_false]
      exact List.mem_cons_self
  · have hv := hlen hl
    have hb := (boundsOK_row hA hv b).1
    refine ⟨e - (rowOf B (readSide B cr).1).wt w - (rowOf A (readSide A v).1).wt b, by omega, ?_,
      hv, h1, hin _ ?_⟩
    · simp only [List.tail_cons]
      rw [hx] at hsum
      simp only [readSide]
      omega
    · rw [← hxs]
      have key := mem_entering (f := fun i s b => entry i ((rowOf B (readSide B cr).1).to w)
        (Nat.add (Nat.mul 2 (q'.val + 1)) s)
        (Nat.sub (Nat.sub e ((rowOf B (readSide B cr).1).wt w)) b))
        (g := fun i _ b => apart A B K i ((rowOf B (readSide B cr).1).to w)
          (Nat.sub (Nat.sub e ((rowOf B (readSide B cr).1).wt w)) b)) hv hs.symm 0
      simp only [Nat.zero_add] at key
      rcases key with key | key
      · rw [apart_eq_false (x := (readSide A v).2) (y := (readSide B (w :: cr)).2)] at key
        · exact absurd key (by simp)
        · rw [hx] at hsum
          simp only [readSide, Nat.sub_eq]
          omega
        · exact readSide_bounds hA hA0 v
        · exact readSide_bounds hB hB0 (w :: cr)
      · have : entry (readSide A (b :: v).tail).1 (readSide B (w :: cr)).1
            (2 * (q'.val + 1) + ((b :: v).headD false).toNat)
            (e - (rowOf B (readSide B cr).1).wt w - (rowOf A (readSide A v).1).wt b) ∈
            entering (fun i s b => entry i ((rowOf B (readSide B cr).1).to w)
              (Nat.add (Nat.mul 2 (q'.val + 1)) s)
              (Nat.sub (Nat.sub e ((rowOf B (readSide B cr).1).wt w)) b))
              (fun i _ b => apart A B K i ((rowOf B (readSide B cr).1).to w)
              (Nat.sub (Nat.sub e ((rowOf B (readSide B cr).1).wt w)) b))
              (readSide A (b :: v)).1 A 0 := by
          exact key
        exact mem_consIf this _

theorem Listed.next {T : ℕ} {A B : List Edge} {K : ℕ} {acc : List ℕ} {c : Conf}
    (hA : boundsOK A = true) (hB : boundsOK B = true)
    (hacc : ∀ x ∈ acc, ∃ xs, follow T A B K x = some xs ∧ ∀ y ∈ xs, y ∈ acc)
    (h : Listed A B K acc c) : ∃ c', (prog T).next c = some c' ∧ Listed A B K acc c' := by
  obtain ⟨e, he, hsum, hl, hr, hmem⟩ := h
  have hlA := (boundsOK_length hA).2
  have hlB := (boundsOK_length hB).2
  obtain ⟨xs, hxs, hin⟩ := hacc _ hmem
  obtain ⟨cl, q, cr⟩ := c
  simp only at hsum hl hr hmem hxs
  generalize hs : cr.headD false = s at *
  have hs2 : s.toNat < 2 := by cases s <;> simp
  obtain ⟨p1, p2, p3, p4⟩ := entry_parts (l := (readSide A cl).1) (r := (readSide B cr.tail).1)
    (t := 2 * (q.val + 1) + s.toNat) (e := e) (by omega) (by omega) he
  have hf : follow T A B K (entry (readSide A cl).1 (readSide B cr.tail).1
      (2 * (q.val + 1) + s.toNat) e) = followAt T A B K (readSide A cl).1 (readSide B cr.tail).1
        (2 * (q.val + 1) + s.toNat) e := by
    change followAt T A B K (_ / 268435456) (_ / 262144 % 1024) (_ / 16384 % 16) (_ % 16384) = _
    rw [p1, p2, p3, p4]
  rw [hf] at hxs
  have ht1 : Nat.div (2 * (q.val + 1) + s.toNat) 2 = q.val + 1 := by
    change (2 * (q.val + 1) + s.toNat) / 2 = _
    omega
  have ht2 : Nat.mod (2 * (q.val + 1) + s.toNat) 2 = s.toNat := by
    change (2 * (q.val + 1) + s.toNat) % 2 = _
    omega
  simp only [followAt, ht1, ht2] at hxs
  have hnext : (prog T).next ⟨cl, q, cr⟩ = Program.act cl cr (prog T q s) := by
    rw [← hs]
    rfl
  rw [hnext]
  simp only [prog]
  generalize digits T (q.val + 1) s.toNat = a at *
  cases hc : or (Nat.beq (Nat.div a 4) 0) (Nat.blt 5 (Nat.div a 4)) with
  | true => rw [hc] at hxs; exact absurd hxs (by simp)
  | false =>
  rw [hc, Bool.cond_false] at hxs
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hc
  have h1 : a / 4 ≠ 0 := beq_eq_false h1
  have h2 : a / 4 ≤ 5 := blt_eq_false h2
  have hq : a / 4 = (Fin.ofNat 5 (a / 4 - 1)).val + 1 := by
    change _ = (a / 4 - 1) % 5 + 1
    omega
  have hw : decide (a % 2 = 1) = Nat.beq (Nat.mod a 2) 1 := by
    change _ = Nat.beq (a % 2) 1
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl
  have hd : decide (a / 2 % 2 = 1) = Nat.beq (Nat.mod (Nat.div a 2) 2) 1 := by
    change _ = Nat.beq (a / 2 % 2) 1
    rcases Nat.mod_two_eq_zero_or_one (a / 2) with h | h <;> rw [h] <;> rfl
  rw [ite_eq_right h1, hw, hd]
  cases hdir : Nat.beq (Nat.mod (Nat.div a 2) 2) 1 with
  | true =>
    rw [hdir, Bool.cond_true] at hxs
    exact ⟨_, rfl, goRight_sound hA hB hsum hl hr _ hq hxs hin⟩
  | false =>
    rw [hdir, Bool.cond_false] at hxs
    exact ⟨_, rfl, goLeft_sound hA hB he hsum hl hr _ hq hxs hin⟩

theorem not_halts_of_weightsCheck {T : ℕ} {A B : List Edge} {K fuel : ℕ}
    (h : weightsCheck T A B K fuel = true) {M : Machine 5} (hM : (prog T).Fits M) :
    ¬ Halts M := by
  obtain ⟨h, hcol⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hK⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp h
  simp only [Bool.and_eq_true_iff, Nat.blt_eq] at hK
  obtain ⟨⟨hK, hA1⟩, hB1⟩ := hK
  obtain ⟨acc, hsub, hacc⟩ := collect_sound hcol fun x hx => .inl hx
  refine hM.not_halts (Listed A B K acc) ⟨_, .refl _, K, hK, ?_, hA1, hB1,
    hsub _ List.mem_cons_self⟩ fun c hc => ?_
  · simp [readSide]
  · obtain ⟨c', hc', h'⟩ := hc.next hA hB hacc
    exact ⟨c', .of 0 (by simp only [Program.go, hc', Option.bind_some]), h'⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
