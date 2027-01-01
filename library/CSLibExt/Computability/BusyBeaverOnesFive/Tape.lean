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
import Mathlib.Tactic

/-!
# Single machines on a tape of two lists

A configuration of one machine is written as two lists of cells, nearest to the head first; cells
past the end of a list are blank. The head scans the first cell of the right list.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The instructions of a partial machine: the symbol that is written, whether the head moves to
the right, and the next state. -/
abbrev Program := Fin 5 → Bool → Option (Bool × Bool × Fin 5)

/-- A configuration. -/
structure Conf where
  l : List Bool
  q : Fin 5
  r : List Bool
  deriving DecidableEq

namespace Program

variable (P : Program)

/-- The effect of an instruction. -/
def act (l r : List Bool) : Option (Bool × Bool × Fin 5) → Option Conf
  | none => none
  | some (w, true, q) => some ⟨w :: l, q, r.tail⟩
  | some (w, false, q) => some ⟨l.tail, q, l.headD false :: w :: r.tail⟩

/-- One step; there is none for an undefined instruction. -/
def next (c : Conf) : Option Conf := act c.l c.r (P c.q (c.r.headD false))

/-- The configuration after `n` steps. -/
def go : ℕ → Conf → Option Conf
  | 0, c => some c
  | n + 1, c => (P.next c).bind (go n)

/-- The machine follows every defined instruction. -/
def Fits (M : Machine 5) : Prop :=
  ∀ q a w d q', P q a = some (w, d, q') → M q (sym a) = (sym w, dir d, some q')

variable {P}

/-- The configuration of the machine `M` that is described by `c`. -/
structure Describes (c : Conf) (C : Config 5) : Prop where
  state : C.state = some c.q
  left : ∀ n : ℕ, C.tape (C.head - 1 - n) = sym (c.l.getD n false)
  right : ∀ n : ℕ, C.tape (C.head + n) = sym (c.r.getD n false)

theorem getD_tail (r : List Bool) (n : ℕ) : r.tail.getD n false = r.getD (n + 1) false := by
  cases r <;> simp

theorem headD_eq (r : List Bool) : r.headD false = r.getD 0 false := by cases r <;> rfl

theorem Describes.next {c c' : Conf} {C : Config 5} {M : Machine 5} (h : Describes c C)
    (hM : P.Fits M) (hc : P.next c = some c') : Describes c' (step M C) := by
  have hscan : C.tape C.head = sym (c.r.headD false) := by
    have := h.right 0
    rwa [Nat.cast_zero, add_zero, ← headD_eq] at this
  unfold Program.next at hc
  rcases hP : P c.q (c.r.headD false) with _ | ⟨w, d, q'⟩
  · rw [hP] at hc
    exact absurd hc (by simp [act])
  have hstep := step_of_state_some M h.state
  rw [hscan, hM _ _ _ _ _ hP] at hstep
  rw [hP] at hc
  cases d with
  | false =>
    obtain rfl := Option.some.inj hc
    refine ⟨by rw [hstep], fun n => ?_, fun n => ?_⟩ <;> rw [hstep]
    · change Function.update C.tape C.head (sym w) (C.head + -1 - 1 - n) = _
      rw [Function.update_of_ne (by omega), getD_tail, ← h.left]
      congr 1
      push_cast
      ring
    · change Function.update C.tape C.head (sym w) (C.head + -1 + n) = _
      match n with
      | 0 =>
        have := h.left 0
        simp only [Nat.cast_zero, sub_zero] at this
        rw [Function.update_of_ne (by omega), Nat.cast_zero, add_zero, ← sub_eq_add_neg, this,
          List.getD_cons_zero, headD_eq]
      | 1 => simp
      | n + 2 =>
        rw [Function.update_of_ne (by push_cast; omega), List.getD_cons_succ, List.getD_cons_succ,
          getD_tail, ← h.right]
        congr 1
        push_cast
        ring
  | true =>
    obtain rfl := Option.some.inj hc
    refine ⟨by rw [hstep], fun n => ?_, fun n => ?_⟩ <;> rw [hstep]
    · change Function.update C.tape C.head (sym w) (C.head + 1 - 1 - n) = _
      cases n with
      | zero => simp
      | succ n =>
        rw [Function.update_of_ne (by push_cast; omega), List.getD_cons_succ, ← h.left]
        congr 1
        push_cast
        ring
    · change Function.update C.tape C.head (sym w) (C.head + 1 + n) = _
      rw [Function.update_of_ne (by omega), getD_tail, ← h.right]
      congr 1
      push_cast
      ring

theorem Describes.go {M : Machine 5} (hM : P.Fits M) {n : ℕ} {c c' : Conf} {C : Config 5}
    (h : Describes c C) (hc : P.go n c = some c') : Describes c' ((step M)^[n] C) := by
  induction n generalizing C c with
  | zero =>
    obtain rfl := Option.some.inj hc
    exact h
  | succ n ih =>
    change (P.next c).bind _ = _ at hc
    rcases hd : P.next c with _ | d
    · rw [hd] at hc
      exact absurd hc (by simp)
    · rw [hd] at hc
      exact ih (h.next hM hd) hc

/-- The blank tape in state `q`. -/
def blankIn (q : Fin 5) : Config 5 := ⟨some q, 0, fun _ => 0⟩

/-- The machine halts when it is started on the blank tape in state `q`. -/
def HaltsIn (M : Machine 5) (q : Fin 5) : Prop := ∃ t, ((step M)^[t] (blankIn q)).state = none

theorem describes_blankIn (q : Fin 5) : Describes ⟨[], q, []⟩ (blankIn q) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

variable (P)

/-- From the configuration `c` the machine reaches `d`. -/
def Reach (c d : Conf) : Prop :=
  ∀ M : Machine 5, P.Fits M → ∀ C, Describes c C → ∃ n, Describes d ((step M)^[n] C)

/-- From the configuration `c` the machine reaches `d` after at least one step. -/
def Reach₁ (c d : Conf) : Prop :=
  ∀ M : Machine 5, P.Fits M → ∀ C, Describes c C → ∃ n, Describes d ((step M)^[n + 1] C)

/-- From the configuration `c` the machine reaches `d` after `n` steps. -/
def After (n : ℕ) (c d : Conf) : Prop :=
  ∀ M : Machine 5, P.Fits M → ∀ C, Describes c C → Describes d ((step M)^[n] C)

variable {P}

theorem After.of {c d : Conf} (n : ℕ) (h : P.go n c = some d) : P.After n c d :=
  fun _ hM _ hC => hC.go hM h

theorem After.trans {m n : ℕ} {a b c : Conf} (h₁ : P.After m a b) (h₂ : P.After n b c) :
    P.After (m + n) a c := by
  intro M hM C hC
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact h₂ M hM _ (h₁ M hM C hC)

theorem After.cast {m n : ℕ} {a b : Conf} (h : P.After m a b) (hmn : m = n) : P.After n a b :=
  hmn ▸ h

theorem After.reach {n : ℕ} {a b : Conf} (h : P.After n a b) : P.Reach a b :=
  fun M hM C hC => ⟨n, h M hM C hC⟩

theorem After.reach₁ {n : ℕ} {a b : Conf} (h : P.After n a b) (hn : 0 < n) : P.Reach₁ a b :=
  fun M hM C hC => ⟨n - 1, by rw [Nat.sub_add_cancel hn]; exact h M hM C hC⟩

theorem Reach.of {c d : Conf} (n : ℕ) (h : P.go n c = some d) : P.Reach c d :=
  fun _ hM _ hC => ⟨n, hC.go hM h⟩

theorem Reach₁.of {c d : Conf} (n : ℕ) (h : P.go (n + 1) c = some d) : P.Reach₁ c d :=
  fun _ hM _ hC => ⟨n, hC.go hM h⟩

theorem Reach.refl (c : Conf) : P.Reach c c := .of 0 rfl

theorem Reach.trans {a b c : Conf} (h₁ : P.Reach a b) (h₂ : P.Reach b c) : P.Reach a c := by
  intro M hM C hC
  obtain ⟨m, hm⟩ := h₁ M hM C hC
  obtain ⟨n, hn⟩ := h₂ M hM _ hm
  exact ⟨n + m, by rwa [Function.iterate_add_apply]⟩

theorem Reach₁.reach {a b : Conf} (h : P.Reach₁ a b) : P.Reach a b := fun M hM C hC =>
  (h M hM C hC).imp' _ fun _ h => h

theorem Reach₁.trans {a b c : Conf} (h₁ : P.Reach₁ a b) (h₂ : P.Reach b c) : P.Reach₁ a c := by
  intro M hM C hC
  obtain ⟨m, hm⟩ := h₁ M hM C hC
  obtain ⟨n, hn⟩ := h₂ M hM _ hm
  exact ⟨n + m, by rwa [Nat.add_assoc, Function.iterate_add_apply]⟩

theorem Reach.trans₁ {a b c : Conf} (h₁ : P.Reach a b) (h₂ : P.Reach₁ b c) : P.Reach₁ a c := by
  intro M hM C hC
  obtain ⟨m, hm⟩ := h₁ M hM C hC
  obtain ⟨n, hn⟩ := h₂ M hM _ hm
  exact ⟨n + m, by rwa [Nat.add_right_comm, Function.iterate_add_apply]⟩

/-- A blank cell at the far end of the right side can be left out. -/
theorem Reach.blank (l r : List Bool) (q : Fin 5) : P.Reach ⟨l, q, r ++ [false]⟩ ⟨l, q, r⟩ :=
  fun _ _ _ hC => ⟨0, hC.state, hC.left, fun n => (hC.right n).trans
    (congrArg sym (getD_append_blank r n))⟩

theorem Reach.unblank (l r : List Bool) (q : Fin 5) : P.Reach ⟨l, q, r⟩ ⟨l, q, r ++ [false]⟩ :=
  fun _ _ _ hC => ⟨0, hC.state, hC.left, fun n => (hC.right n).trans
    (congrArg sym (getD_append_blank r n).symm)⟩

/-- A blank cell at the far end of the left side can be left out. -/
theorem Reach.blank' (l r : List Bool) (q : Fin 5) : P.Reach ⟨l ++ [false], q, r⟩ ⟨l, q, r⟩ :=
  fun _ _ _ hC => ⟨0, hC.state, fun n => (hC.left n).trans
    (congrArg sym (getD_append_blank l n)), hC.right⟩

/-- A machine that always reaches another good configuration never halts. -/
theorem Fits.not_halts {M : Machine 5} (hM : P.Fits M) {q₀ : Fin 5} (I : Conf → Prop)
    (start : ∃ c, P.Reach ⟨[], q₀, []⟩ c ∧ I c) (h : ∀ c, I c → ∃ c', P.Reach₁ c c' ∧ I c') :
    ¬ HaltsIn M q₀ := by
  have key : ∀ k, ∃ t c, k ≤ t ∧ Describes c ((step M)^[t] (blankIn q₀)) ∧ I c := by
    intro k
    induction k with
    | zero =>
      obtain ⟨c, hr, hc⟩ := start
      obtain ⟨n, hn⟩ := hr M hM _ (describes_blankIn q₀)
      exact ⟨n, c, Nat.zero_le _, hn, hc⟩
    | succ k ih =>
      obtain ⟨t, c, ht, hd, hc⟩ := ih
      obtain ⟨c', hr, hc'⟩ := h c hc
      obtain ⟨n, hn⟩ := hr M hM _ hd
      refine ⟨n + 1 + t, c', by omega, ?_, hc'⟩
      rw [Function.iterate_add_apply]
      exact hn
  rintro ⟨t, ht⟩
  obtain ⟨t', c, htt, hd, _⟩ := key t
  have := hd.state
  rw [show t' = t' - t + t by omega, Function.iterate_add_apply, iterate_of_state_none ht,
    ht] at this
  exact Option.some_ne_none _ this.symm

/-- Indexed version: the configurations `f n` are reached one after the other. -/
theorem Fits.not_halts_of_chain {M : Machine 5} (hM : P.Fits M) {q₀ : Fin 5} (f : ℕ → Conf)
    (start : P.Reach ⟨[], q₀, []⟩ (f 0)) (h : ∀ n, P.Reach₁ (f n) (f (n + 1))) :
    ¬ HaltsIn M q₀ :=
  hM.not_halts (fun c => ∃ n, c = f n) ⟨_, start, 0, rfl⟩
    fun _ ⟨n, hn⟩ => ⟨f (n + 1), hn ▸ h n, n + 1, rfl⟩

/-- Rename the states by `e` and, if `m` holds, exchange left and right. -/
def change (P : Program) (e : Equiv.Perm (Fin 5)) (m : Bool) : Program := fun q a =>
  (P (e.symm q) a).map fun i => (i.1, xor m i.2.1, e i.2.2)

theorem not_halts_of_change {M : Machine 5} (e : Equiv.Perm (Fin 5)) (m : Bool) {q₀ : Fin 5}
    (hM : (P.change e m).Fits M) (he : e q₀ = 0) (H : ∀ N, P.Fits N → ¬ HaltsIn N q₀) :
    ¬ Halts M := by
  have plain : ∀ M, (P.change e false).Fits M → ¬ Halts M := by
    intro M hM
    have hN : P.Fits (rename e.symm M) := by
      intro q a w d q' h
      have := hM (e q) a w d (e q') (by simp [change, h])
      simp [rename, this]
    have hiter : ∀ t, renameConfig e.symm ((step M)^[t] (initial 5)) =
        (step (rename e.symm M))^[t] (blankIn q₀) := by
      intro t
      induction t with
      | zero => simp [initial_five, renameConfig, blankIn, ← he]
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', renameConfig_step, ih]
    rintro ⟨t, ht⟩
    refine H _ hN ⟨t, ?_⟩
    rw [← hiter]
    change ((step M)^[t] (initial 5)).state = none at ht
    simp [renameConfig, ht]
  cases m with
  | false => exact plain M hM
  | true =>
    rw [← halts_mirror]
    refine plain _ fun q a w d q' h => ?_
    have h' : (P.change e true) q a = some (w, !d, q') := by
      simp only [change, Option.map_eq_some_iff] at h ⊢
      obtain ⟨i, hi, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨i, hi, by simp⟩
    have := hM q a w (!d) q' h'
    simp only [mirror, this]
    cases d <;> rfl

end Program

/-- The word `u` repeated `n` times. -/
def rep (n : ℕ) (u : List Bool) : List Bool := (List.replicate n u).flatten

theorem rep_zero (u : List Bool) : rep 0 u = [] := rfl

theorem rep_succ (n : ℕ) (u : List Bool) : rep (n + 1) u = u ++ rep n u := rfl

theorem rep_append (n : ℕ) (u r : List Bool) : rep n u ++ (u ++ r) = u ++ (rep n u ++ r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, List.append_assoc, ih, List.append_assoc]

/-- One cell at the end of a block of equal cells can be moved to the front. -/
theorem rep_cons (n : ℕ) (a : Bool) (r : List Bool) :
    rep n [a] ++ a :: r = a :: (rep n [a] ++ r) := rep_append n [a] r

theorem rep_add (m n : ℕ) (u r : List Bool) : rep (m + n) u ++ r = rep m u ++ (rep n u ++ r) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, rep_succ, List.append_assoc, ih, rep_succ, List.append_assoc]

theorem rep_cons₂ (n : ℕ) (a b : Bool) (r : List Bool) :
    rep n [a, b] ++ a :: b :: r = a :: b :: (rep n [a, b] ++ r) := rep_append n [a, b] r

/-- Rotate the word of a block. -/
theorem rep_rotate (n : ℕ) (u v r : List Bool) :
    u ++ (rep n (v ++ u) ++ r) = rep n (u ++ v) ++ (u ++ r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, rep_succ]
    simp only [List.append_assoc] at ih ⊢
    rw [ih]

/-- Shift a block of pairs by one cell. -/
theorem rep_shift (n : ℕ) (a b : Bool) (r : List Bool) :
    a :: (rep n [b, a] ++ r) = rep n [a, b] ++ a :: r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [rep_succ, rep_succ]; exact congrArg (a :: b :: ·) (ih r)

theorem rep_pair (n : ℕ) (a : Bool) : rep n [a, a] = rep (2 * n) [a] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

namespace Program

variable {P : Program}

/-- The head moves over a block to the right. -/
theorem Reach.right {q : Fin 5} {u v : List Bool}
    (h : ∀ l r, P.Reach ⟨l, q, u ++ r⟩ ⟨v ++ l, q, r⟩) (n : ℕ) (l r : List Bool) :
    P.Reach ⟨l, q, rep n u ++ r⟩ ⟨rep n v ++ l, q, r⟩ := by
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih =>
    rw [rep_succ, rep_succ, List.append_assoc, List.append_assoc]
    refine (h l _).trans ?_
    rw [← rep_append]
    exact ih _

/-- The head moves over a block to the left; `s` are the cells under and behind the head that are
carried along. -/
theorem Reach.left {q : Fin 5} {s u v : List Bool}
    (h : ∀ l r, P.Reach ⟨u ++ l, q, s ++ r⟩ ⟨l, q, s ++ (v ++ r)⟩) (n : ℕ) (l r : List Bool) :
    P.Reach ⟨rep n u ++ l, q, s ++ r⟩ ⟨l, q, s ++ (rep n v ++ r)⟩ := by
  induction n generalizing r with
  | zero => exact .refl _
  | succ n ih =>
    rw [rep_succ, rep_succ, List.append_assoc, List.append_assoc]
    refine (h _ r).trans ?_
    rw [← rep_append]
    exact ih _

/-- The head moves over a block to the right; the cells `b` behind it are carried along. -/
theorem After.right {s : ℕ} {q : Fin 5} {b u v : List Bool}
    (h : ∀ l r, P.After s ⟨b ++ l, q, u ++ r⟩ ⟨b ++ (v ++ l), q, r⟩) (n : ℕ) (l r : List Bool) :
    P.After (n * s) ⟨b ++ l, q, rep n u ++ r⟩ ⟨b ++ (rep n v ++ l), q, r⟩ := by
  induction n generalizing l with
  | zero => exact (After.of 0 rfl).cast (Nat.zero_mul s).symm
  | succ n ih =>
    rw [rep_succ, rep_succ, List.append_assoc, List.append_assoc, Nat.succ_mul, Nat.add_comm]
    refine (h l _).trans ?_
    rw [← rep_append]
    exact ih _

/-- The head moves over a block to the left; the cells `b` under and behind it are carried along. -/
theorem After.left {s : ℕ} {q : Fin 5} {b u v : List Bool}
    (h : ∀ l r, P.After s ⟨u ++ l, q, b ++ r⟩ ⟨l, q, b ++ (v ++ r)⟩) (n : ℕ) (l r : List Bool) :
    P.After (n * s) ⟨rep n u ++ l, q, b ++ r⟩ ⟨l, q, b ++ (rep n v ++ r)⟩ := by
  induction n generalizing r with
  | zero => exact (After.of 0 rfl).cast (Nat.zero_mul s).symm
  | succ n ih =>
    rw [rep_succ, rep_succ, List.append_assoc, List.append_assoc, Nat.succ_mul, Nat.add_comm]
    refine (h _ r).trans ?_
    rw [← rep_append]
    exact ih _

/-- Blank cells at the far end of the right side can be left out. -/
theorem Reach.blanks (n : ℕ) (l r : List Bool) (q : Fin 5) :
    P.Reach ⟨l, q, r ++ rep n [false]⟩ ⟨l, q, r⟩ := by
  induction n with
  | zero => rw [rep_zero, List.append_nil]; exact .refl _
  | succ n ih =>
    have := Reach.blank (P := P) l (r ++ rep n [false]) q
    rw [rep_succ, ← List.append_nil (rep n _), ← rep_append, List.append_nil, ← List.append_assoc]
    exact this.trans ih

/-- The configuration in which the head is on the first cell of the left list. -/
def back (l : List Bool) (q : Fin 5) (r : List Bool) : Conf := ⟨l.tail, q, l.headD false :: r⟩

theorem Reach.back {q : Fin 5} {u v : List Bool}
    (h : ∀ l r, P.Reach (back (u ++ l) q r) (back l q (v ++ r))) (n : ℕ) (l r : List Bool) :
    P.Reach (Program.back (rep n u ++ l) q r) (Program.back l q (rep n v ++ r)) := by
  induction n generalizing r with
  | zero => exact .refl _
  | succ n ih =>
    rw [rep_succ, rep_succ, List.append_assoc, List.append_assoc]
    refine (h _ r).trans ?_
    rw [← rep_append]
    exact ih _

end Program

/-! ### Counting the ones -/

/-- The cells with a one among the cells `r` from position `h` on. -/
def onesFrom : List Bool → ℤ → Finset ℤ
  | [], _ => ∅
  | b :: r, h => (if b then {h} else ∅) ∪ onesFrom r (h + 1)

theorem mem_onesFrom (r : List Bool) (h i : ℤ) :
    i ∈ onesFrom r h ↔ h ≤ i ∧ r.getD (i - h).toNat false = true := by
  induction r generalizing h with
  | nil => simp [onesFrom]
  | cons b r ih =>
    simp only [onesFrom, Finset.mem_union, ih]
    by_cases hi : i = h
    · subst hi
      cases b <;> simp
    · have h₁ : (i - h).toNat = (i - (h + 1)).toNat + 1 ∨ i < h := by omega
      cases b <;> rcases h₁ with h₁ | h₁ <;> simp [hi, h₁] <;> omega

theorem card_onesFrom (r : List Bool) (h : ℤ) : (onesFrom r h).card = r.count true := by
  induction r generalizing h with
  | nil => rfl
  | cons b r ih =>
    simp only [onesFrom]
    rw [Finset.card_union_of_disjoint]
    · rw [ih]
      cases b
      · simp
      · simp only [ite_true, Finset.card_singleton, List.count_cons_self]
        omega
    · rw [Finset.disjoint_left]
      intro i hi hi'
      cases b
      · simp at hi
      · simp only [ite_true, Finset.mem_singleton] at hi
        rw [hi, mem_onesFrom] at hi'
        omega

/-- Bring a configuration into normal form. -/
macro "tape" : tactic => `(tactic| simp only [rep_zero, rep_succ, rep_cons, List.cons_append,
  List.nil_append, List.append_nil, List.append_assoc, List.tail_cons, List.headD_cons,
  List.tail_nil, List.headD_nil, Program.back] at *)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
