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
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import Mathlib.Tactic

/-!
# Runs from word to word

The cells are grouped into words of a fixed length, and equal neighbouring words are counted. The
way in which the head crosses a word is worked out once for each word and state, because the kernel
keeps the results of its evaluations. The nearest cells behind the head are kept apart from the
words, so that ways back and forth at the border of two words stay inside. When the head leaves a
word on the other side in the state in which it entered, with the same cells behind it, it crosses
all equal words that follow in one step. The number of steps of the machine is counted on the way.

The numbers of words may depend on a number `n`. A run that is valid for all `n` and that ends as it
started, but with `n + 1` in the place of `n`, shows that the machine never halts.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The result of crossing a word and the cells in front of it in `s` steps: the head stops inside,
where there are `n` ones, or it leaves on one side in the state `q`; then `b` are the nearest cells
and `w` is the word behind them, seen from the head. -/
inductive Cross
  | stop (s n : ℕ)
  | right (s : ℕ) (q : St) (b w : ℕ)
  | left (s : ℕ) (q : St) (b w : ℕ)
  | none

/-- One side of the tape, nearest word first: `(w, c, d)` stands for `c * n + d + 1` words `w`. -/
abbrev Words := List (ℕ × ℕ × ℕ)

section Kernel

variable {γ : Type}

/-- Run the machine on the cells `l` and `r`, the head on the first cell of `r`, until it leaves
them or an instruction is undefined. The first argument of `S`, `R` and `L` is the number of steps
that are left out of `n`. -/
noncomputable def inside (t : Ten Ins) (S : ℕ → List Bool → List Bool → γ)
    (R L : ℕ → St → List Bool → γ) (z : γ) (n : ℕ) : St → List Bool → List Bool → γ :=
  Nat.rec (motive := fun _ => St → List Bool → List Bool → γ) (fun _ _ _ => z)
    (fun n ih q l r => List.rec (motive := fun _ => γ) (R (Nat.succ n) q l)
      (fun s r' _ => Ins.rec (motive := fun _ => γ) (S (Nat.succ n) l (s :: r'))
        (fun w d q' => Bool.rec (motive := fun _ => γ)
          (List.rec (motive := fun _ => γ) (L n q' (w :: r'))
            (fun s' l' _ => ih q' l' (s' :: w :: r')) l)
          (ih q' (w :: l) r') d) (look t q s)) r) n

/-- The lowest `B` binary digits. -/
noncomputable def bits (B : ℕ) : ℕ → List Bool :=
  Nat.rec (motive := fun _ => ℕ → List Bool) (fun _ => [])
    (fun _ ih w => Nat.beq (Nat.mod w 2) 1 :: ih (Nat.div w 2)) B

/-- The number with the given binary digits. -/
noncomputable def word (u : List Bool) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun b _ ih =>
    Bool.rec (motive := fun _ => ℕ) (Nat.mul 2 ih) (Nat.succ (Nat.mul 2 ih)) b) u

/-- The number of ones. -/
noncomputable def ones (u : List Bool) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun b _ ih =>
    Bool.rec (motive := fun _ => ℕ) ih (Nat.succ ih) b) u

/-- Divide the cells `u` into the first `K` cells and the others. -/
noncomputable def divide (K : ℕ) : List Bool → (List Bool → List Bool → γ) → γ :=
  Nat.rec (motive := fun _ => List Bool → (List Bool → List Bool → γ) → γ) (fun u k => k [] u)
    (fun _ ih u k => List.rec (motive := fun _ => γ) (k [] [])
      (fun b u' _ => ih u' fun v => k (b :: v)) u) K

/-- Turn the first `K` cells and the others into words. -/
noncomputable def split (K : ℕ) (u : List Bool) (k : ℕ → ℕ → Cross) : Cross :=
  divide K u fun v w => lit (word v) fun b => lit (word w) (k b)

/-- Cross the word `w` of length `B` in at most `f` steps, starting in the state `q` on its first
cell, with the `K` cells `b` behind the head. -/
noncomputable def cross (t : Ten Ins) (B K f : ℕ) (q : St) (b w : ℕ) : Cross :=
  inside t (fun n l r => lit (Nat.sub f n) fun s => lit (Nat.add (ones l) (ones r)) (.stop s))
    (fun n q u => lit (Nat.sub f n) fun s => split K u (.right s q))
    (fun n q u => lit (Nat.sub f n) fun s => split K u (.left s q)) .none f q (bits K b) (bits B w)

/-- Take the first words; past the end of the list there are blank words. -/
noncomputable def popWord (L : Words) (k : ℕ → ℕ → ℕ → Words → γ) : γ :=
  List.rec (motive := fun _ => γ) (k 0 0 0 []) (fun p L' _ => Prod.rec (motive := fun _ => γ)
    (fun w m => Prod.rec (motive := fun _ => γ) (fun c d => k w c d L') m) p) L

/-- Put back `c * n + d` words. -/
noncomputable def putBack (w c d : ℕ) (L : Words) (k : Words → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (pickB (Nat.beq c 0) (k L) false)
    (fun d' _ => k ((w, c, d') :: L)) d

/-- Add `c * n + d + 1` words. -/
noncomputable def pushWords (w c d : ℕ) (L : Words) (k : Words → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k [(w, c, d)]) (fun p L' _ => pickB (Nat.beq p.1 w)
    (lit (Nat.add p.2.1 c) fun c' => lit (Nat.succ (Nat.add p.2.2 d)) fun d' =>
      k ((w, c', d') :: L')) (k ((w, c, d) :: p :: L'))) L

/-- The number of ones in a side, for `n = 0`. -/
noncomputable def onesOf (B : ℕ) (L : Words) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih =>
    Nat.add (Nat.mul (Nat.succ p.2.2) (ones (bits B p.1))) ih) L

/-- The type of a run: the number of steps of the machine before it (for `n = 0`), whether left and
right are exchanged, the table, its mirror image, the state, the cells behind the head and the words
behind them, and the words in front of the head. -/
abbrev Run := ℕ → Bool → Ten Ins → Ten Ins → St → ℕ → Words → Words → Bool

/-- The head has stopped inside a word after `s` more steps: check the number of steps and the
number of ones. -/
noncomputable def endInside (B y z x : ℕ) (L : Words) (w c d : ℕ) (R : Words) (s n : ℕ) : Bool :=
  putBack w c d R fun R' => and (Nat.blt (Nat.add x s) y)
    (Nat.blt (Nat.add n (Nat.add (onesOf B L) (onesOf B R'))) z)

/-- The head has crossed a word `w` in `s` steps and `c * n + d` of them follow. -/
noncomputable def goOn (go : Run) (x : ℕ) (m : Bool) (t t' : Ten Ins) (q : St) (b : ℕ) (L : Words)
    (w c d : ℕ) (R : Words) (s : ℕ) (q' : St) (b' w' : ℕ) : Bool :=
  pickB (and (same q q') (Nat.beq b b'))
    (lit (Nat.add x (Nat.mul (Nat.succ d) s)) fun x' =>
      pushWords w' c d L fun L' => go x' m t t' q' b' L' R)
    (lit (Nat.add x s) fun x' =>
      pushWords w' 0 0 L fun L' => putBack w c d R (go x' m t t' q' b' L'))

/-- Evaluate the negation of `m`. -/
noncomputable def withNot (m : Bool) (k : Bool → γ) : γ := Bool.rec (k true) (k false) m

/-- The head has turned back inside a word after `s` steps. -/
noncomputable def goBack (go : Run) (x : ℕ) (m : Bool) (t t' : Ten Ins) (L : Words) (w c d : ℕ)
    (R : Words) (s : ℕ) (q' : St) (b' w' : ℕ) : Bool :=
  lit (Nat.add x s) fun x' => putBack w c d R fun R' => pushWords w' 0 0 R' fun R₁ =>
    withNot m fun m' => go x' m' t' t q' b' R₁ L

/-- Cross the word `w`, which `c * n + d` of them follow, and go on. -/
noncomputable def blockStep (B K f y z : ℕ) (go : Run) (x : ℕ) (m : Bool) (t t' : Ten Ins) (q : St)
    (b : ℕ) (L : Words) (w c d : ℕ) (R : Words) : Bool :=
  Cross.rec (motive := fun _ => Bool) (endInside B y z x L w c d R)
    (goOn go x m t t' q b L w c d R) (goBack go x m t t' L w c d R) false (cross t B K f q b w)

/-- Run the machine for `k` steps from word to word, each of at most `f` steps of the machine for
one word, and then check `e`. If an instruction is undefined there have to be less than `y` steps
before it and less than `z` ones. -/
noncomputable def blockRun (B K f y z : ℕ) (e : Bool → St → ℕ → Words → Words → Bool) (k : ℕ) :
    Run :=
  Nat.rec (motive := fun _ => Run) (fun _ m _ _ => e m)
    (fun _ ih x m t t' q b L R => popWord R (blockStep B K f y z ih x m t t' q b L)) k

/-- The machine reaches its only undefined instruction within `k` steps from word to word and less
than `y` steps of its own, and there are few ones. -/
noncomputable def blockCheck (T B f y k : ℕ) : Bool :=
  and (Nat.beq (gaps T) 1) (withTable T fun t t' =>
    blockRun (Nat.succ B) 1 f y 4098 (fun _ _ _ _ _ => false) k 0 false t t' .a 0 [] [])

/-- Let the numbers of words depend on `n`. -/
noncomputable def depend (L : Words) : List ℕ → Words :=
  List.rec (motive := fun _ => List ℕ → Words) (fun _ => []) (fun p _ ih cs =>
    List.rec (motive := fun _ => Words) ((p.1, 0, p.2.2) :: ih [])
      (fun c cs' _ => (p.1, c, p.2.2) :: ih cs') cs) L

/-- Put `n + 1` in the place of `n`. -/
def grow (L : Words) : Words := L.map fun p => (p.1, p.2.1, p.2.1 + p.2.2)

/-- After `k₀` steps from word to word, `k + 1` more of them make the numbers of words grow by the
numbers in `cL` and `cR`, also if there are more words. -/
noncomputable def bounceCheck (T B K f k₀ : ℕ) (cL cR : List ℕ) (k : ℕ) : Bool :=
  withTable T fun t t' => blockRun (Nat.succ B) K f 0 0 (fun m q b L R => and (not m)
    ((fun L' R' => blockRun (Nat.succ B) K f 0 0 (fun m' q' b' L'' R'' => and (not m') (and
      (same q q') (and (Nat.beq b b') (decide (L'' = grow L' ∧ R'' = grow R')))))
      (Nat.succ k) 0 false t t' q b L' R') (depend L cL) (depend R cR))) k₀ 0 false t t' .a 0 [] []

end Kernel

/-! ### Soundness -/

theorem withNot_eq {γ : Type} (m : Bool) (k : Bool → γ) : withNot m k = k (!m) := by
  cases m <;> rfl

theorem divide_eq {γ : Type} {K : ℕ} {u : List Bool} (h : K ≤ u.length)
    (k : List Bool → List Bool → γ) : divide K u k = k (u.take K) (u.drop K) := by
  induction K generalizing u k with
  | zero => rfl
  | succ K ih =>
    cases u with
    | nil => exact absurd h (by simp)
    | cons b u => exact ih (Nat.le_of_succ_le_succ h) fun v => k (b :: v)

theorem ones_eq (u : List Bool) : ones u = u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · rw [List.count_cons_of_ne (by simp), ← ih]
      rfl
    · rw [List.count_cons_self, ← ih]
      rfl

theorem bits_word {u : List Bool} {n : ℕ} (h : u.length = n) : bits n (word u) = u := by
  subst h
  induction u with
  | nil => rfl
  | cons b u ih =>
    change Nat.beq (word (b :: u) % 2) 1 :: bits u.length (word (b :: u) / 2) = _
    have h : word (b :: u) = 2 * word u + b.toNat := by cases b <;> rfl
    rw [h, show (2 * word u + b.toNat) / 2 = word u by cases b <;> simp; omega, ih,
      show (2 * word u + b.toNat) % 2 = b.toNat by cases b <;> simp]
    cases b <;> rfl

theorem length_bits (B w : ℕ) : (bits B w).length = B := by
  induction B generalizing w with
  | zero => rfl
  | succ B ih => exact congrArg Nat.succ (ih _)

theorem bits_zero (B : ℕ) : bits B 0 = List.replicate B false := by
  induction B with
  | zero => rfl
  | succ B ih => exact congrArg (false :: ·) ih

/-- How the cells of a word are left if `o` steps have been taken before. -/
inductive Leaves (P : Program) (o B K : ℕ) (q : Fin 5) (l r : List Bool) : Cross → Prop
  | none : Leaves P o B K q l r .none
  | stop (s : ℕ) (l' r' : List Bool) (q' : Fin 5) (a : Bool) (h : P q' a = Option.none)
      (H : ∀ L R, P.After s ⟨l ++ L, q, r ++ R⟩ ⟨l' ++ L, q', a :: r' ++ R⟩) :
      Leaves P o B K q l r (.stop (o + s) (l'.count true + (a :: r').count true))
  | right (s : ℕ) (hs : r ≠ [] → 0 < s) (q' : St) (b w : ℕ)
      (H : ∀ L R, P.After s ⟨l ++ L, q, r ++ R⟩ ⟨bits K b ++ (bits B w ++ L), q'.fin, R⟩) :
      Leaves P o B K q l r (.right (o + s) q' b w)
  | left (s : ℕ) (hs : 0 < s) (q' : St) (b w : ℕ)
      (H : ∀ L R, P.After s ⟨l ++ L, q, r ++ R⟩
        (Program.back L q'.fin (bits K b ++ (bits B w ++ R)))) :
      Leaves P o B K q l r (.left (o + s) q' b w)

theorem Leaves.of_step {P : Program} {o B K : ℕ} {q₁ q₂ : Fin 5} {l₁ r₁ l₂ r₂ : List Bool}
    {c : Cross} (h : ∀ L R, P.After 1 ⟨l₁ ++ L, q₁, r₁ ++ R⟩ ⟨l₂ ++ L, q₂, r₂ ++ R⟩)
    (hc : Leaves P (o + 1) B K q₂ l₂ r₂ c) : Leaves P o B K q₁ l₁ r₁ c := by
  cases hc with
  | none => exact .none
  | stop s l' r' q' a hs H =>
    rw [Nat.add_assoc]
    exact .stop (1 + s) l' r' q' a hs fun L R => (h L R).trans (H L R)
  | right s hs q' b w H =>
    rw [Nat.add_assoc]
    exact .right (1 + s) (fun _ => by omega) q' b w fun L R => (h L R).trans (H L R)
  | left s hs q' b w H =>
    rw [Nat.add_assoc]
    exact .left (1 + s) (by omega) q' b w fun L R => (h L R).trans (H L R)

theorem split_eq {B K : ℕ} {u : List Bool} (h : u.length = K + B) (k : ℕ → ℕ → Cross) :
    ∃ b w, split K u k = k b w ∧ ∀ v, bits K b ++ (bits B w ++ v) = u ++ v := by
  refine ⟨word (u.take K), word (u.drop K), ?_, fun v => ?_⟩
  · rw [split, divide_eq (by omega), lit_eq, lit_eq]
  · rw [bits_word (by rw [List.length_take]; omega), bits_word (by rw [List.length_drop]; omega),
      ← List.append_assoc, List.take_append_drop]

theorem leaves_inside {t : Ten Ins} {B K f : ℕ} (n : ℕ) (hn : n ≤ f) {q : St} {l r : List Bool}
    (hlen : l.length + r.length = K + B) (c : Cross)
    (hc : inside t
      (fun n l r => lit (Nat.sub f n) fun s => lit (Nat.add (ones l) (ones r)) (.stop s))
      (fun n q u => lit (Nat.sub f n) fun s => split K u (.right s q))
      (fun n q u => lit (Nat.sub f n) fun s => split K u (.left s q)) .none n q l r = c) :
    Leaves t.program (f - n) B K q.fin l r c := by
  subst hc
  induction n generalizing q l r with
  | zero => exact .none
  | succ n ih =>
    have ih := @ih (by omega)
    rw [show f - n = f - (n + 1) + 1 by omega] at ih
    cases r with
    | nil =>
      change Leaves _ _ _ _ _ _ _ (lit (f - (n + 1)) fun s => split K l (.right s q))
      obtain ⟨b, w, h, hv⟩ := split_eq hlen (.right (f - (n + 1)) q)
      rw [lit_eq, h]
      exact .right 0 (absurd rfl) q b w fun L R => by rw [hv]; exact .of 0 rfl
    | cons s r =>
      change Leaves _ _ _ _ _ _ _ (Ins.rec (motive := fun _ => Cross) _ _ (look t q s))
      have hl := look_eq t q s
      generalize look t q s = i at hl
      rw [List.length_cons] at hlen
      cases i with
      | stop =>
        change Leaves _ _ _ _ _ _ _
          (lit (f - (n + 1)) fun x => lit (Nat.add (ones l) (ones (s :: r))) (.stop x))
        rw [lit_eq, lit_eq, ones_eq, ones_eq]
        exact .stop 0 l r q.fin s (by rw [Ten.program, ← hl]; rfl) fun L R => .of 0 rfl
      | go w d q' =>
        have hP : t.program q.fin s = some (w, d, q'.fin) := by rw [Ten.program, ← hl]; rfl
        have step : ∀ L R c, Program.act L (s :: R) (some (w, d, q'.fin)) = some c →
            t.program.After 1 ⟨L, q.fin, s :: R⟩ c := fun L R c hc => .of 1 (by
          change (t.program.next ⟨L, q.fin, s :: R⟩).bind _ = _
          rw [Program.next, List.headD_cons, hP, hc]
          rfl)
        cases d with
        | true =>
          exact (ih (q := q') (l := w :: l) (r := r) (by simp; omega)).of_step
            fun L R => step _ _ _ rfl
        | false =>
          cases l with
          | nil =>
            change Leaves _ _ _ _ _ _ _ (lit (f - n) fun x => split K (w :: r) (.left x q'))
            obtain ⟨b, w', h, hv⟩ := split_eq (u := w :: r) (by simpa using hlen) (.left (f - n) q')
            rw [lit_eq, h, show f - n = f - (n + 1) + 1 by omega]
            exact .left 1 one_pos q' b w' fun L R => by rw [hv]; exact step _ _ _ rfl
          | cons s' l =>
            rw [List.length_cons] at hlen
            exact (ih (q := q') (l := l) (r := s' :: w :: r) (by simp; omega)).of_step
              fun L R => step _ _ _ rfl

theorem leaves_cross (t : Ten Ins) (B K f : ℕ) (q : St) (b w : ℕ) :
    Leaves t.program 0 B K q.fin (bits K b) (bits B w) (cross t B K f q b w) := by
  have := leaves_inside (t := t) (f := f) f le_rfl (q := q) (l := bits K b) (r := bits B w)
    (by rw [length_bits, length_bits]) _ rfl
  rwa [Nat.sub_self] at this

/-- The cells of a side. -/
noncomputable def cellsOf (B n : ℕ) : Words → List Bool
  | [] => []
  | (w, c, d) :: L => rep (c * n + d + 1) (bits B w) ++ cellsOf B n L

theorem count_rep (n : ℕ) (u : List Bool) : (rep n u).count true = n * u.count true := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.count_append, ih]; ring

theorem onesOf_eq (B : ℕ) (L : Words) : onesOf B L = (cellsOf B 0 L).count true := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change (p.2.2 + 1) * ones (bits B p.1) + onesOf B L = _
    rw [cellsOf, List.count_append, ih, ones_eq, count_rep, Nat.mul_zero, Nat.zero_add]

theorem putBack_sound {w c d : ℕ} {L : Words} {k : Words → Bool} (h : putBack w c d L k = true)
    (B : ℕ) :
    ∃ L', k L' = true ∧ ∀ n, cellsOf B n L' = rep (c * n + d) (bits B w) ++ cellsOf B n L := by
  cases d with
  | zero =>
    cases hc : Nat.beq c 0 with
    | false =>
      have h : pickB (Nat.beq c 0) (k L) false = true := h
      rw [hc] at h
      exact absurd h (by simp [pickB])
    | true =>
      have h : pickB (Nat.beq c 0) (k L) false = true := h
      rw [hc] at h
      obtain rfl := Nat.eq_of_beq_eq_true hc
      exact ⟨L, h, fun n => by rw [Nat.zero_mul]; rfl⟩
  | succ d => exact ⟨(w, c, d) :: L, h, fun n => rfl⟩

theorem pushWords_sound {w c d : ℕ} {L : Words} {k : Words → Bool}
    (h : pushWords w c d L k = true) (B : ℕ) :
    ∃ L', k L' = true ∧ ∀ n, cellsOf B n L' = rep (c * n + d + 1) (bits B w) ++ cellsOf B n L := by
  cases L with
  | nil => exact ⟨[(w, c, d)], h, fun n => rfl⟩
  | cons p L =>
    have h : pickB (Nat.beq p.1 w) (lit (Nat.add p.2.1 c) fun c' =>
      lit (Nat.succ (Nat.add p.2.2 d)) fun d' => k ((w, c', d') :: L)) (k ((w, c, d) :: p :: L)) =
      true := h
    cases hw : Nat.beq p.1 w with
    | false =>
      rw [hw] at h
      exact ⟨(w, c, d) :: p :: L, h, fun n => rfl⟩
    | true =>
      rw [hw] at h
      have h : (lit (Nat.add p.2.1 c) fun c' => lit (Nat.succ (Nat.add p.2.2 d)) fun d' =>
        k ((w, c', d') :: L)) = true := h
      rw [lit_eq, lit_eq] at h
      refine ⟨_, h, fun n => ?_⟩
      obtain rfl := Nat.eq_of_beq_eq_true hw
      rw [cellsOf, cellsOf, ← rep_add]
      congr 2
      change (p.2.1 + c) * n + (p.2.2 + d + 1) + 1 = _
      ring

/-- An undefined instruction is reached with less than `z` ones. -/
def StopsAt (P : Program) (z : ℕ) (c : Conf) : Prop :=
  P c.q (c.r.headD false) = none ∧ c.l.count true + c.r.count true < z

theorem popWord_eq {γ : Type} (B : ℕ) (R : Words) (k : ℕ → ℕ → ℕ → Words → γ) :
    ∃ w c d R', popWord R k = k w c d R' ∧ ∀ n i, (cellsOf B n R).getD i false =
      (rep (c * n + d + 1) (bits B w) ++ cellsOf B n R').getD i false := by
  cases R with
  | nil =>
    refine ⟨0, 0, 0, [], rfl, fun n i => ?_⟩
    rw [cellsOf, List.append_nil, Nat.zero_mul, rep_succ, rep_zero, List.append_nil, bits_zero]
    by_cases hi : i < B <;> simp [hi]
  | cons p R => exact ⟨p.1, p.2.1, p.2.2, R, rfl, fun n i => rfl⟩

/-- The configuration of a run for the number `n`. -/
noncomputable def confOf (B K n : ℕ) (q : St) (b : ℕ) (L R : Words) : Conf :=
  ⟨bits K b ++ cellsOf B n L, q.fin, cellsOf B n R⟩

/-- Exchange left and right if `m` holds. -/
def turn (m : Bool) (c : Conf) : Conf := bif m then c.flip else c

theorem after_turn_flip (P : Program) (m : Bool) (c : Conf) :
    P.After 0 (turn m c).flip (turn (!m) c) := by
  cases m with
  | false => exact .of 0 rfl
  | true =>
    refine .congr (l := c.l) (l' := c.l) (r := c.r.headD false :: c.r.tail) (r' := c.r) c.q
      (fun _ => rfl) fun n => ?_
    cases n with
    | zero => exact (Program.headD_eq c.r).symm ▸ rfl
    | succ n => exact Program.getD_tail c.r n

theorem blockRun_sound {B K f y z : ℕ} {e : Bool → St → ℕ → Words → Words → Bool} {k x : ℕ}
    {m : Bool} {t t' : Ten Ins} (ht : t' = t.map Ins.flip) (ht' : t = t'.map Ins.flip) {q : St}
    {b : ℕ} {L R : Words} (h : blockRun B K f y z e k x m t t' q b L R = true) (hB : 0 < B) :
    (∃ i c, x + i < y ∧ t.program.After i (confOf B K 0 q b L R) c ∧ StopsAt t.program z c) ∨
    ∃ m' q' b' L' R', e m' q' b' L' R' = true ∧ ∀ n,
      (k = 0 → confOf B K n q b L R = turn (xor m m') (confOf B K n q' b' L' R')) ∧
      (k ≠ 0 → t.program.Reach₁ (confOf B K n q b L R)
        (turn (xor m m') (confOf B K n q' b' L' R'))) := by
  induction k generalizing x m t t' q b L R with
  | zero => exact .inr ⟨m, q, b, L, R, h, fun n => ⟨fun _ => by simp [turn], fun h => absurd rfl h⟩⟩
  | succ k ih =>
    obtain ⟨w, c, d, R', hpop, hcells⟩ :=
      popWord_eq B R (blockStep B K f y z (blockRun B K f y z e k) x m t t' q b L)
    have h := hpop.symm.trans h
    unfold blockStep at h
    have h₀ : ∀ n, t.program.After 0 (confOf B K n q b L R) ⟨bits K b ++ cellsOf B n L, q.fin,
        rep (c * n + d + 1) (bits B w) ++ cellsOf B n R'⟩ := fun n =>
      .congr _ (fun _ => rfl) (hcells n)
    -- one step from word to word, followed by the others
    have next : ∀ {x₁ : ℕ} {q₁ : St} {b₁ : ℕ} {L₁ R₁ : Words},
        blockRun B K f y z e k x₁ m t t' q₁ b₁ L₁ R₁ = true →
        (∀ n, ∃ i > 0, t.program.After i (confOf B K n q b L R) (confOf B K n q₁ b₁ L₁ R₁) ∧
          (n = 0 → x₁ = x + i)) →
        (∃ i c, x + i < y ∧ t.program.After i (confOf B K 0 q b L R) c ∧ StopsAt t.program z c) ∨
        ∃ m' q' b' L' R', e m' q' b' L' R' = true ∧ ∀ n,
          (k + 1 = 0 → confOf B K n q b L R = turn (xor m m') (confOf B K n q' b' L' R')) ∧
          (k + 1 ≠ 0 → t.program.Reach₁ (confOf B K n q b L R)
            (turn (xor m m') (confOf B K n q' b' L' R'))) := by
      intro x₁ q₁ b₁ L₁ R₁ hrun hstep
      rcases ih ht ht' hrun with ⟨i, c, hi, hc, hstop⟩ | ⟨m', q', b', L', R', he, H⟩
      · obtain ⟨j, -, hj, hx⟩ := hstep 0
        exact .inl ⟨j + i, c, by rw [← Nat.add_assoc, ← hx rfl]; exact hi, hj.trans hc, hstop⟩
      · refine .inr ⟨m', q', b', L', R', he, fun n => ⟨fun h => absurd h (by simp), fun _ => ?_⟩⟩
        obtain ⟨j, hj₀, hj, -⟩ := hstep n
        by_cases hk : k = 0
        · exact (H n).1 hk ▸ hj.reach₁ hj₀
        · exact (hj.reach₁ hj₀).trans ((H n).2 hk).reach
    have hne : bits B w ≠ [] := fun h => by
      have := congrArg List.length h
      rw [length_bits] at this
      exact hB.ne' this
    have hc := leaves_cross t B K f q b w
    generalize cross t B K f q b w = a at h hc
    cases hc with
    | none => exact absurd h (by simp)
    | stop s l' r' q₁ a hs H =>
      obtain ⟨R'', h, hR⟩ := putBack_sound (show putBack w c d R' _ = true from h) B
      obtain ⟨hy, hz⟩ := Bool.and_eq_true_iff.mp h
      have hz := (Nat.blt_eq ..).mp hz
      refine .inl ⟨0 + s, ⟨l' ++ cellsOf B 0 L, q₁, a :: r' ++ cellsOf B 0 R''⟩,
        (Nat.blt_eq ..).mp hy, (h₀ 0).trans ?_, hs, ?_⟩
      · rw [rep_succ, List.append_assoc, ← hR]
        exact H _ _
      · change l'.count true + (a :: r').count true + (onesOf B L + onesOf B R'') < z at hz
        rw [onesOf_eq, onesOf_eq] at hz
        change (l' ++ cellsOf B 0 L).count true + (a :: r' ++ cellsOf B 0 R'').count true < z
        rw [List.count_append, List.count_append]
        omega
    | right s hs q' b' w' H =>
      have h : pickB (and (same q q') (Nat.beq b b')) _ _ = true := h
      cases hq : and (same q q') (Nat.beq b b') with
      | true =>
        obtain ⟨hs', hb⟩ := Bool.and_eq_true_iff.mp hq
        obtain rfl := same_eq hs'
        obtain rfl := Nat.eq_of_beq_eq_true hb
        rw [hq] at h
        have h : lit (Nat.add x (Nat.mul (Nat.succ d) (0 + s))) (fun x' => pushWords w' c d L
          fun L' => blockRun B K f y z e k x' m t t' q b L' R') = true := h
        rw [lit_eq] at h
        obtain ⟨L', h, hL⟩ := pushWords_sound h B
        refine next h fun n => ⟨0 + (c * n + d + 1) * s, ?_, (h₀ n).trans ?_, fun hn => ?_⟩
        · have := hs hne
          positivity
        · rw [confOf, hL]
          exact .right (fun l r => H l r) _ _ _
        · rw [hn, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add]
          rfl
      | false =>
        rw [hq] at h
        have h : lit (Nat.add x (0 + s)) (fun x' => pushWords w' 0 0 L (fun L' =>
          putBack w c d R' (blockRun B K f y z e k x' m t t' q' b' L'))) = true := h
        rw [lit_eq] at h
        obtain ⟨L', h, hL⟩ := pushWords_sound h B
        obtain ⟨R'', h, hR⟩ := putBack_sound h B
        refine next h fun n => ⟨0 + s, by have := hs hne; omega, (h₀ n).trans ?_, fun _ => rfl⟩
        rw [confOf, hL, hR, Nat.zero_mul, rep_succ, rep_succ, rep_zero, List.append_assoc,
          List.append_nil]
        exact H _ _
    | left s hs q' b' w' H =>
      have h : lit (Nat.add x (0 + s)) (fun x' => putBack w c d R' fun R' =>
        pushWords w' 0 0 R' fun R₁ => withNot m fun m' =>
          blockRun B K f y z e k x' m' t' t q' b' R₁ L) = true := h
      rw [lit_eq] at h
      obtain ⟨R'', h, hR⟩ := putBack_sound h B
      obtain ⟨R₁, h, hR₁⟩ := pushWords_sound h B
      rw [withNot_eq] at h
      have hstep : ∀ n, t.program.After (0 + s) (confOf B K n q b L R)
          (confOf B K n q' b' R₁ L).flip := fun n => (h₀ n).trans (by
        rw [rep_succ, List.append_assoc, ← hR]
        have := H (cellsOf B n L) (cellsOf B n R'')
        rwa [show bits B w' ++ cellsOf B n R'' = cellsOf B n R₁ by
          rw [hR₁, Nat.zero_mul, rep_succ, rep_zero, List.append_nil]] at this)
      have hP := fun q a w d q' => of_flip_program ht (q := q) (a := a) (w := w) (d := d) (q' := q')
      rcases ih ht' ht h with ⟨i, c, hi, hc, hstop, hfew⟩ | ⟨m', q', b', L', R', he, H⟩
      · refine .inl ⟨0 + s + i, c.flip, by rw [← Nat.add_assoc]; exact hi,
          (hstep 0).trans (hc.flip hP), ?_, ?_⟩
        · rw [flip_program ht, Option.map_eq_none_iff] at hstop
          exact hstop
        · change c.r.tail.count true + (c.r.headD false :: c.l).count true < z
          obtain ⟨l, q, r⟩ := c
          cases r with
          | nil => simpa using hfew
          | cons b r =>
            change r.count true + (b :: l).count true < z
            change l.count true + (b :: r).count true < z at hfew
            rw [List.count_cons] at hfew ⊢
            omega
      · refine .inr ⟨m', q', b', L', R', he, fun n => ⟨fun h => absurd h (by simp), fun _ => ?_⟩⟩
        have hturn := (after_turn_flip t.program (xor (!m) m') (confOf B K n q' b' L' R')).reach
        rw [show (!xor (!m) m') = xor m m' by cases m <;> cases m' <;> rfl] at hturn
        have hstep := (hstep n).reach₁ (by omega)
        by_cases hk : k = 0
        · exact ((H n).1 hk ▸ hstep).trans hturn
        · exact hstep.trans ((((H n).2 hk).flip hP).reach.trans hturn)

theorem describes_initial (B K : ℕ) : Program.Describes (confOf B K 0 .a 0 [] []) (initial 5) := by
  refine ⟨rfl, fun n => ?_, fun _ => by simp [initial_five, sym, confOf, cellsOf]⟩
  rw [confOf, cellsOf, List.append_nil, bits_zero]
  by_cases hn : n < K <;> simp [initial_five, sym, hn]

theorem goodAt_of_blockCheck {T B f y k : ℕ} (h : blockCheck T B f y k = true) {M : Machine 5}
    (hM : TabFits (codeTab T) M) : GoodAt y M (initial 5) := by
  obtain ⟨hT, hrun⟩ := Bool.and_eq_true_iff.mp h
  have hT : gaps T = 1 := (Nat.beq_eq ..).mp hT
  rw [withTable_eq] at hrun
  obtain ⟨m, c, hy, hreach, hstop, hfew⟩ | ⟨_, _, _, _, _, he, _⟩ :=
    blockRun_sound rfl (map_flip_flip _).symm (q := .a) hrun B.succ_pos
  · have hm := hreach M (table_fits hM) (initial 5) (describes_initial _ _)
    have hscan : ((step M)^[m] (initial 5)).tape ((step M)^[m] (initial 5)).head =
        sym (c.r.headD false) := by
      have := hm.right 0
      rwa [Nat.cast_zero, add_zero, ← Program.headD_eq] at this
    refine (goodAt_of_iterate' hm.state
      (goodAt_of_gap hT hM ?_ hm.state hscan (Describes.few hm (Nat.le_of_lt_succ hfew)))).mono
      (by omega)
    rw [Ten.program, table_at] at hstop
    exact (insOf_act_eq_none (Nat.mod_lt _ (by omega))).mp hstop
  · exact absurd he (by simp)

theorem cellsOf_depend (B : ℕ) (L : Words) (cs : List ℕ) :
    cellsOf B 0 (depend L cs) = cellsOf B 0 L := by
  induction L generalizing cs with
  | nil => rfl
  | cons p L ih =>
    cases cs with
    | nil =>
      change cellsOf B 0 ((p.1, 0, p.2.2) :: depend L []) = _
      rw [cellsOf, cellsOf, ih]
      simp
    | cons c cs =>
      change cellsOf B 0 ((p.1, c, p.2.2) :: depend L cs) = _
      rw [cellsOf, cellsOf, ih]
      simp

theorem cellsOf_grow (B n : ℕ) (L : Words) : cellsOf B n (grow L) = cellsOf B (n + 1) L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change cellsOf B n ((p.1, p.2.1, p.2.1 + p.2.2) :: grow L) = _
    rw [cellsOf, cellsOf, ih]
    congr 2
    ring

theorem not_halts_of_bounceCheck {T B K f k₀ k : ℕ} {cL cR : List ℕ}
    (h : bounceCheck T B K f k₀ cL cR k = true) {M : Machine 5} (hM : TabFits (codeTab T) M) :
    ¬ Halts M := by
  rw [bounceCheck, withTable_eq] at h
  obtain ⟨_, _, hc, -⟩ | ⟨m, q, b, L, R, h, H⟩ :=
    blockRun_sound rfl (map_flip_flip _).symm h B.succ_pos
  · exact absurd hc (by simp)
  obtain ⟨hm, h⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl : m = false := by simpa using hm
  have h : blockRun (B + 1) K f 0 0 _ (k + 1) 0 false (table T) ((table T).map Ins.flip) q b
    (depend L cL) (depend R cR) = true := h
  obtain ⟨_, _, hc, -⟩ | ⟨m, q', b', L', R', h, H'⟩ :=
    blockRun_sound rfl (map_flip_flip _).symm h B.succ_pos
  · exact absurd hc (by simp)
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨hm, hq, hb, rfl, rfl⟩ := h
  obtain rfl : m = false := by simpa using hm
  obtain rfl := same_eq hq
  obtain rfl := Nat.eq_of_beq_eq_true hb
  refine (table_fits hM).not_halts_of_chain (q₀ := 0)
    (fun n => confOf (B + 1) K n q b (depend L cL) (depend R cR)) ?_ fun n => ?_
  · have h₁ : (table T).program.Reach ⟨[], 0, []⟩ (confOf (B + 1) K 0 .a 0 [] []) :=
      .congr 0 (fun n => by
        rw [cellsOf, List.append_nil, bits_zero]
        by_cases hn : n < K <;> simp [hn]) fun n => rfl
    have h₂ : (table T).program.Reach (confOf (B + 1) K 0 .a 0 [] [])
        (confOf (B + 1) K 0 q b L R) := by
      by_cases hk : k₀ = 0
      · exact (H 0).1 hk ▸ .refl _
      · exact ((H 0).2 hk).reach
    have := h₁.trans h₂
    rwa [confOf, ← cellsOf_depend _ L cL, ← cellsOf_depend _ R cR] at this
  · have := (H' n).2 (Nat.succ_ne_zero k)
    rw [show xor false false = false from rfl, turn, Bool.cond_false, confOf, confOf, cellsOf_grow,
      cellsOf_grow] at this
    exact this

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
