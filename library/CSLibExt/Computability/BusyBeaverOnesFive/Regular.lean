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
import all CSLibExt.Computability.BusyBeaverOnesFive.Automaton
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import Mathlib.Tactic

/-!
# Regular sets for one machine

An automaton reads one side of the tape. The states for the other side are pairs of a state of the
automaton and a state of the machine, and one more state for the pairs from which the machine
halts. The transitions between them are stored as the rows of two square matrices of binary
digits, one matrix for each symbol, and each matrix is one number.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The table of the machine with code `T`. -/
def codeTab (T : ℕ) : Tab Bool :=
  (fun f : ℕ → Ten Bool => ⟨f 0, f 1, f 2, f 3, f 4⟩) fun i =>
    ⟨T.testBit (10 + i), T.testBit (15 + i), T.testBit (20 + i), T.testBit (25 + i),
      T.testBit (30 + i), T.testBit (35 + i), T.testBit (40 + i), T.testBit (45 + i),
      T.testBit (50 + i), T.testBit (55 + i)⟩

section Kernel

variable {γ : Type}

/-- Choose by a truth value: `e` for `false` and `t` for `true`. -/
noncomputable def pickB (b : Bool) (t e : γ) : γ := Bool.rec (motive := fun _ => γ) e t b

/-- The rows of the matrix `R` with `w` columns that are marked in `s` are united. -/
noncomputable def unite (w : ℕ) (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ ih s R =>
    pickB (Nat.beq s 0) 0 ((fun u => pickB (Nat.beq (Nat.mod s 2) 1)
      (Nat.lor (Nat.mod R (Nat.pow 2 w)) u) u) (ih (Nat.div s 2) (Nat.shiftRight R w)))) n

/-- The row with number `i` of a matrix with `w` columns. -/
def rowAt (w R i : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul i w)) (Nat.pow 2 w)

/-- All marks of `s` are marks of `t`. -/
def within (s t : ℕ) : Bool := Nat.beq (Nat.land s t) s

/-- A condition holds for all numbers below `n`. -/
noncomputable def allBelow (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => pickB (p i) ih false) n

/-- The mark with number `i`. -/
def mark (s i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight s i) 2) 1

/-- The conditions for the transitions from the state `l` of the automaton, with next states `x`
and `y`, for the instruction `I` of the state `c` and the symbol whose matrix is `M`. The matrices
for the symbols `0` and `1` are `R` and `S`; they have `w` columns. -/
noncomputable def ruleOK (w R S l x y c I M : ℕ) : Bool :=
  (fun n => pickB (Nat.beq n 0) (mark (rowAt w M (Nat.add (Nat.mul 5 l) c)) (Nat.pred w))
    (pickB (Nat.beq (Nat.mod (Nat.div I 2) 2) 1)
      (mark (rowAt w M (Nat.add (Nat.mul 5 l) c))
        (Nat.add (Nat.mul 5 (pickB (Nat.beq (Nat.mod I 2) 1) y x)) (Nat.pred n)))
      ((fun W => and
          (within (unite w w (rowAt w R (Nat.add (Nat.mul 5 l) (Nat.pred n))) W)
            (rowAt w M (Nat.add (Nat.mul 5 x) c)))
          (within (unite w w (rowAt w S (Nat.add (Nat.mul 5 l) (Nat.pred n))) W)
            (rowAt w M (Nat.add (Nat.mul 5 y) c))))
        (pickB (Nat.beq (Nat.mod I 2) 1) S R)))) (Nat.div I 4)

/-- The entry with number `l` of a list. -/
noncomputable def pairAt (ds : List (ℕ × ℕ)) : ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
    (fun x _ ih l => Nat.rec (motive := fun _ => ℕ × ℕ) x (fun l _ => ih l) l) ds

/-- All conditions for a closed regular set: `ds` is the automaton with `n` states, `R` and `S`
are the matrices, and `acc` marks the states from which the machine may halt. -/
noncomputable def regularOK (T n : ℕ) (ds : List (ℕ × ℕ)) (R S acc : ℕ) : Bool :=
  (fun w => and (and (and (Nat.blt 0 n) (Nat.beq (pairAt ds 0).1 0))
      (and (and (mark acc (Nat.mul 5 n)) (Nat.beq (Nat.mod acc 2) 0))
        (and (mark (rowAt w R (Nat.mul 5 n)) (Nat.mul 5 n))
          (mark (rowAt w S (Nat.mul 5 n)) (Nat.mul 5 n)))))
    (and (allBelow (fun j => pickB (Nat.beq (Nat.land (rowAt w R j) acc) 0) true (mark acc j)) w)
      (allBelow (fun l => and (and (Nat.blt (pairAt ds l).1 n) (Nat.blt (pairAt ds l).2 n))
        (allBelow (fun c => and
          (ruleOK w R S l (pairAt ds l).1 (pairAt ds l).2 c (digits T (Nat.succ c) 0) R)
          (ruleOK w R S l (pairAt ds l).1 (pairAt ds l).2 c (digits T (Nat.succ c) 1) S)) 5)) n)))
    (Nat.succ (Nat.mul 5 n))

end Kernel

/-! ### Correctness -/

theorem testBit_rowAt (w R i j : ℕ) (hj : j < w) :
    (rowAt w R i).testBit j = R.testBit (i * w + j) := by
  change ((R >>> (i * w)) % 2 ^ w).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]

theorem mark_eq (s i : ℕ) : mark s i = s.testBit i := by
  change Nat.beq ((s >>> i) % 2) 1 = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ i) with h | h <;> rw [h] <;> rfl

theorem testBit_unite (w n s R j : ℕ) (hj : j < w) : (unite w n s R).testBit j = true ↔
    ∃ i < n, s.testBit i = true ∧ (rowAt w R i).testBit j = true := by
  induction n generalizing s R with
  | zero => simp [unite]
  | succ n ih =>
    have h : unite w (n + 1) s R = pickB (Nat.beq s 0) 0 (pickB (Nat.beq (Nat.mod s 2) 1)
        (Nat.lor (Nat.mod R (Nat.pow 2 w)) (unite w n (Nat.div s 2) (Nat.shiftRight R w)))
        (unite w n (Nat.div s 2) (Nat.shiftRight R w))) := rfl
    have hrow : ∀ i, (rowAt w (R >>> w) i).testBit j = (rowAt w R (i + 1)).testBit j := by
      intro i
      rw [testBit_rowAt _ _ _ _ hj, testBit_rowAt _ _ _ _ hj, Nat.testBit_shiftRight]
      congr 1
      ring
    have hzero : (R % 2 ^ w).testBit j = (rowAt w R 0).testBit j := by
      rw [testBit_rowAt _ _ _ _ hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
        Nat.zero_mul, Nat.zero_add]
    have hdiv : ∀ i, (s / 2).testBit i = s.testBit (i + 1) := fun i => (Nat.testBit_succ s i).symm
    have ih' := ih (s / 2) (R >>> w)
    rw [h]
    cases hs : Nat.beq s 0 with
    | true =>
      have : s = 0 := by simpa using hs
      subst this
      simp [pickB]
    | false =>
      have hsplit : (∃ i < n + 1, s.testBit i = true ∧ (rowAt w R i).testBit j = true) ↔
          (s % 2 = 1 ∧ (rowAt w R 0).testBit j = true) ∨
            ∃ i < n, s.testBit (i + 1) = true ∧ (rowAt w R (i + 1)).testBit j = true := by
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          cases i with
          | zero => exact .inl ⟨by simpa [Nat.testBit_zero] using h1, h2⟩
          | succ i => exact .inr ⟨i, by omega, h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
          · exact ⟨0, by omega, by simpa [Nat.testBit_zero] using h1, h2⟩
          · exact ⟨i + 1, by omega, h1, h2⟩
      rw [hsplit]
      simp only [hdiv, hrow] at ih'
      change (pickB (Nat.beq (s % 2) 1) ((R % 2 ^ w) ||| unite w n (s / 2) (R >>> w))
        (unite w n (s / 2) (R >>> w))).testBit j = true ↔ _
      rcases Nat.mod_two_eq_zero_or_one s with h2 | h2
      · rw [h2]
        change (unite w n (s / 2) (R >>> w)).testBit j = true ↔ _
        rw [ih']
        simp
      · rw [h2]
        change ((R % 2 ^ w) ||| unite w n (s / 2) (R >>> w)).testBit j = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true_iff, ih', hzero]
        simp

theorem within_testBit {s t : ℕ} (h : within s t = true) {j : ℕ} (hj : s.testBit j = true) :
    t.testBit j = true := by
  have h : s &&& t = s := by simpa [within] using h
  rw [← h, Nat.testBit_and, Bool.and_eq_true_iff] at hj
  exact hj.2

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change pickB (p n) (allBelow p n) false = true ↔ _
    cases h : p n with
    | false =>
      refine ⟨fun hh => absurd hh (by simp [pickB]), fun hh => ?_⟩
      rw [hh n (by omega)] at h
      exact absurd h (by simp)
    | true =>
      change allBelow p n = true ↔ _
      rw [ih]
      refine ⟨fun hh i hi => ?_, fun hh i hi => hh i (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hh i hi
      · exact h

theorem digits_testBit (T : ℕ) (q : Fin 5) (a : Bool) {i : ℕ} (hi : i < 5) :
    T.testBit (10 * (q.val + 1) + 5 * a.toNat + i) =
      (digits T (q.val + 1) a.toNat).testBit i := by
  change _ = ((T >>> (10 * (q.val + 1) + 5 * a.toNat)) % 2 ^ 5).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and]

theorem codeTab_at (T : ℕ) (q : Fin 5) (a : Bool) :
    (codeTab T).w.at q a = (digits T (q.val + 1) a.toNat).testBit 0 ∧
    (codeTab T).d.at q a = (digits T (q.val + 1) a.toNat).testBit 1 ∧
    (codeTab T).code q a = ((digits T (q.val + 1) a.toNat).testBit 2,
      (digits T (q.val + 1) a.toNat).testBit 3, (digits T (q.val + 1) a.toNat).testBit 4) := by
  rw [← digits_testBit T q a (by omega), ← digits_testBit T q a (by omega),
    ← digits_testBit T q a (by omega), ← digits_testBit T q a (by omega),
    ← digits_testBit T q a (by omega)]
  fin_cases q <;> cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem bitsOf_eq {x : ℕ} (hx : x < 32) {q : Fin 5}
    (h : (x.testBit 2, x.testBit 3, x.testBit 4) = bitsOf q) : x / 4 = q.val + 1 := by
  revert h
  interval_cases x <;> fin_cases q <;> decide

theorem not_halts_of_regularOK {T n : ℕ} {ds : List (ℕ × ℕ)} {R S acc : ℕ}
    (h : regularOK T n ds R S acc = true) {M : Machine 5} (hM : TabFits (codeTab T) M) :
    ¬ Halts M := by
  simp only [regularOK, Bool.and_eq_true_iff, allBelow_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨hn, h0⟩, ⟨hsink, hstart⟩, hR, hS⟩, hacc, hrules⟩ := h
  have h0 : (pairAt ds 0).1 = 0 := by simpa using h0
  set w := Nat.succ (Nat.mul 5 n) with hw
  have hw' : w = 5 * n + 1 := rfl
  let N : Bool → ℕ → ℕ → Prop := fun x j k =>
    j < w ∧ k < w ∧ (rowAt w (bif x then S else R) j).testBit k = true
  let next : Fin n → Bool → ℕ := fun l b => bif b then (pairAt ds l).2 else (pairAt ds l).1
  have hnext : ∀ l b, next l b < n := by
    intro l b
    obtain ⟨⟨h1, h2⟩, _⟩ := hrules l l.isLt
    cases b
    · exact h1
    · exact h2
  let δ : Fin n → Bool → Fin n := fun l b => ⟨next l b, hnext l b⟩
  let st : Fin n → Fin 5 → ℕ := fun l q => 5 * l.val + q.val
  have hst : ∀ l q, st l q < w := by
    intro l q
    have := l.isLt
    have := q.isLt
    simp only [st, hw']
    omega
  have rule : ∀ (l : Fin n) (q : Fin 5) (a : Bool), ruleOK w R S l (pairAt ds l).1 (pairAt ds l).2
      q.val (digits T (q.val + 1) a.toNat) (bif a then S else R) = true := by
    intro l q a
    obtain ⟨_, h3⟩ := hrules l l.isLt
    obtain ⟨h4, h5⟩ := h3 q.val q.isLt
    cases a
    · exact h4
    · exact h5
  refine BackwardClosed.not_halts hM (δ := δ) (s₀ := ⟨0, hn⟩) (st := st) (N := N)
    (acc := fun j => j < w ∧ acc.testBit j = true) (sink := 5 * n) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.ext h0
  · rintro j k ⟨hj, hk, hjk⟩ ⟨_, hkacc⟩
    refine ⟨hj, ?_⟩
    have := hacc j hj
    cases hz : Nat.beq (Nat.land (rowAt w R j) acc) 0 with
    | true =>
      have hz : rowAt w R j &&& acc = 0 := by simpa using hz
      have hb : (rowAt w R j &&& acc).testBit k = true := by
        rw [Nat.testBit_and, Bool.and_eq_true_iff]
        exact ⟨hjk, hkacc⟩
      rw [hz] at hb
      simp at hb
    | false =>
      rw [hz] at this
      rw [← mark_eq]
      exact this
  · refine ⟨by omega, ?_⟩
    rw [← mark_eq]
    exact hsink
  · intro x
    refine ⟨by omega, by omega, ?_⟩
    rw [← mark_eq]
    cases x
    · exact hR
    · exact hS
  · intro l q x hcode
    have hr := rule l q x
    obtain ⟨_, _, h3⟩ := codeTab_at T q x
    rw [h3] at hcode
    have hI : digits T (q.val + 1) x.toNat < 32 := Nat.mod_lt _ (by omega)
    generalize digits T (q.val + 1) x.toNat = I at *
    have h4 : I / 4 = 0 := by
      revert hcode
      interval_cases I <;> decide
    refine ⟨hst l q, by omega, ?_⟩
    rw [← mark_eq]
    simp only [ruleOK] at hr
    change pickB (Nat.beq (I / 4) 0) _ _ = true at hr
    rw [h4] at hr
    exact hr
  · intro l q x q' hcode hdir
    have hr := rule l q x
    obtain ⟨h1, h2, h3⟩ := codeTab_at T q x
    rw [h3] at hcode
    rw [h2] at hdir
    rw [h1]
    have hI : digits T (q.val + 1) x.toNat < 32 := Nat.mod_lt _ (by omega)
    generalize digits T (q.val + 1) x.toNat = I at *
    have h4 := bitsOf_eq hI hcode
    refine ⟨hst l q, hst _ q', ?_⟩
    rw [← mark_eq]
    simp only [ruleOK] at hr
    have h4 : Nat.div I 4 = q'.val + 1 := h4
    have h5 : Nat.mod (Nat.div I 2) 2 = 1 := by
      revert hdir
      interval_cases I <;> decide
    rw [h4, h5] at hr
    have h6 : pickB (Nat.beq (Nat.mod I 2) 1) (pairAt ds l).2 (pairAt ds l).1 =
        next l (I.testBit 0) := by
      change pickB (Nat.beq (I % 2) 1) _ _ = _
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one I with h | h <;> rw [h] <;> rfl
    change mark _ (5 * pickB (Nat.beq (Nat.mod I 2) 1) (pairAt ds l).2 (pairAt ds l).1 +
      (q'.val + 1 - 1)) = true at hr
    rw [h6] at hr
    exact hr
  · intro l q x q' b hcode hdir k j hbk hkj
    have hr := rule l q x
    obtain ⟨h1, h2, h3⟩ := codeTab_at T q x
    rw [h3] at hcode
    rw [h2] at hdir
    rw [h1] at hkj
    have hI : digits T (q.val + 1) x.toNat < 32 := Nat.mod_lt _ (by omega)
    generalize digits T (q.val + 1) x.toNat = I at *
    have h4 := bitsOf_eq hI hcode
    simp only [ruleOK] at hr
    have h4 : Nat.div I 4 = q'.val + 1 := h4
    have h5 : Nat.mod (Nat.div I 2) 2 = 0 := by
      revert hdir
      interval_cases I <;> decide
    rw [h4, h5] at hr
    have h6 : pickB (Nat.beq (Nat.mod I 2) 1) S R = bif I.testBit 0 then S else R := by
      change pickB (Nat.beq (I % 2) 1) _ _ = _
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one I with h | h <;> rw [h] <;> rfl
    rw [h6] at hr
    obtain ⟨hk, _, hbk⟩ := hbk
    obtain ⟨hk', hj, hkj⟩ := hkj
    refine ⟨hst _ q, hj, ?_⟩
    obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp hr
    cases b
    · exact within_testBit hr1 ((testBit_unite w w _ _ j hj).mpr ⟨k, hk', hbk, hkj⟩)
    · exact within_testBit hr2 ((testBit_unite w w _ _ j hj).mpr ⟨k, hk', hbk, hkj⟩)
  · rintro ⟨_, hh⟩
    have hstart : acc % 2 = 0 := (Nat.beq_eq ..).mp hstart
    simp [st, Nat.testBit_zero, hstart] at hh

/-! ### Finding the matrices -/

section Kernel

variable {γ : Type}

/-- Evaluate a number before going on. -/
noncomputable def first (x : ℕ) (k : ℕ → γ) : γ :=
  Bool.rec (motive := fun _ => γ) (k x) (k x) (Nat.beq x 0)

/-- The digits that the transitions of one instruction put into its matrix at the start. -/
noncomputable def seed (w l x y c I : ℕ) : ℕ :=
  (fun n i => Nat.shiftLeft 1 (Nat.add (Nat.mul i w)
    (pickB (Nat.beq n 0) (Nat.pred w)
      (Nat.add (Nat.mul 5 (pickB (Nat.beq (Nat.mod I 2) 1) y x)) (Nat.pred n)))))
    (Nat.div I 4) (Nat.add (Nat.mul 5 l) c)

/-- Whether an instruction is defined and moves to the left. -/
def toLeft (I : ℕ) : Bool := and (Nat.blt 3 I) (Nat.beq (Nat.mod (Nat.div I 2) 2) 0)

/-- The matrix for the symbol `a` at the start. -/
noncomputable def seeds (T w a : ℕ) (ds : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ)
    (fun l => Nat.shiftLeft 1 (Nat.add (Nat.mul (Nat.mul 5 l) w) (Nat.mul 5 l)))
    (fun x _ ih l => Nat.rec (motive := fun _ => ℕ) (ih (Nat.succ l)) (fun c u =>
      (fun I => pickB (toLeft I) u (Nat.lor u (seed w l x.1 x.2 c I))) (digits T (Nat.succ c) a)) 5)
    ds 0

/-- Add the transitions that one instruction needs for the state `l` of the automaton. -/
noncomputable def relax (w l x y c I a R S : ℕ) (k : ℕ → ℕ → γ) : γ :=
  pickB (toLeft I)
    ((fun W n => (fun U => pickB (Nat.beq a 1) (first (Nat.lor S U) (k R))
        (first (Nat.lor R U) fun R => k R S))
      (Nat.lor
        (Nat.shiftLeft (unite w w (rowAt w R (Nat.add (Nat.mul 5 l) n)) W)
          (Nat.mul (Nat.add (Nat.mul 5 x) c) w))
        (Nat.shiftLeft (unite w w (rowAt w S (Nat.add (Nat.mul 5 l) n)) W)
          (Nat.mul (Nat.add (Nat.mul 5 y) c) w))))
      (pickB (Nat.beq (Nat.mod I 2) 1) S R) (Nat.pred (Nat.div I 4)))
    (k R S)

/-- One round for all states of the automaton. -/
noncomputable def sweep (T w : ℕ) (ds : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → (ℕ → ℕ → γ) → γ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → γ) → γ) (fun _ R S k => k R S)
    (fun x _ ih l R S k => Nat.rec (motive := fun _ => ℕ → ℕ → γ)
      (fun R S => ih (Nat.succ l) R S k)
      (fun c next R S => relax w l x.1 x.2 c (digits T (Nat.succ c) 0) 0 R S fun R S =>
        relax w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R S next) 5 R S) ds

/-- The states from which `acc` is reached with the symbol whose matrix is `R`. -/
noncomputable def before (w acc n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih R =>
    (fun u => pickB (Nat.beq (Nat.land (Nat.mod R (Nat.pow 2 w)) acc) 0) u (Nat.succ u))
      (Nat.mul 2 (ih (Nat.shiftRight R w)))) n

/-- Repeat `before`. -/
noncomputable def befores (w R : ℕ) (k : ℕ → γ) (r : ℕ) : ℕ → γ :=
  Nat.rec (motive := fun _ => ℕ → γ) k
    (fun _ ih acc => first (Nat.lor acc (before w acc w R)) ih) r

/-- Repeat `sweep`. -/
noncomputable def sweeps (T w : ℕ) (ds : List (ℕ × ℕ)) (k : ℕ → ℕ → γ) (r : ℕ) : ℕ → ℕ → γ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → γ) k (fun _ ih R S => sweep T w ds 0 R S ih) r

/-- Find the matrices in `r` rounds and check all conditions. -/
noncomputable def regularCheck (T : ℕ) (ds : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  (fun n => (fun w => sweeps T w ds (fun R S => befores w R (regularOK T n ds R S) r
      (Nat.shiftLeft 1 (Nat.mul 5 n))) r (seeds T w 0 ds) (seeds T w 1 ds))
    (Nat.succ (Nat.mul 5 n))) ds.length

theorem first_eq (x : ℕ) (k : ℕ → γ) : first x k = k x := by
  unfold first
  cases Nat.beq x 0 <;> rfl

theorem befores_eq (w R : ℕ) (k : ℕ → γ) (r acc : ℕ) : ∃ acc', befores w R k r acc = k acc' := by
  induction r generalizing acc with
  | zero => exact ⟨acc, rfl⟩
  | succ r ih =>
    obtain ⟨acc', h⟩ := ih (Nat.lor acc (before w acc w R))
    exact ⟨acc', (first_eq _ _).trans h⟩

theorem relax_eq (w l x y c I a R S : ℕ) (k : ℕ → ℕ → γ) :
    ∃ R' S', relax w l x y c I a R S k = k R' S' := by
  unfold relax
  cases toLeft I
  · exact ⟨R, S, rfl⟩
  · simp only [first_eq]
    cases Nat.beq a 1
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem sweep_eq (T w : ℕ) (ds : List (ℕ × ℕ)) (l R S : ℕ) (k : ℕ → ℕ → γ) :
    ∃ R' S', sweep T w ds l R S k = k R' S' := by
  induction ds generalizing l R S with
  | nil => exact ⟨R, S, rfl⟩
  | cons x ds ih =>
    have key : ∀ (j R S : ℕ), ∃ R' S', Nat.rec (motive := fun _ => ℕ → ℕ → γ)
        (fun R S => sweep T w ds (Nat.succ l) R S k)
        (fun c next R S => relax w l x.1 x.2 c (digits T (Nat.succ c) 0) 0 R S fun R S =>
          relax w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R S next) j R S = k R' S' := by
      intro j
      induction j with
      | zero => exact fun R S => ih _ R S
      | succ c ihc =>
        intro R S
        obtain ⟨R₁, S₁, h₁⟩ := relax_eq w l x.1 x.2 c (digits T (Nat.succ c) 0) 0 R S fun R S =>
          relax w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R S
            (Nat.rec (motive := fun _ => ℕ → ℕ → γ) (fun R S => sweep T w ds (Nat.succ l) R S k)
            (fun c next R S => relax w l x.1 x.2 c (digits T (Nat.succ c) 0) 0 R S fun R S =>
              relax w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R S next) c)
        obtain ⟨R₂, S₂, h₂⟩ := relax_eq w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R₁ S₁
          (Nat.rec (motive := fun _ => ℕ → ℕ → γ)
            (fun R S => sweep T w ds (Nat.succ l) R S k)
            (fun c next R S => relax w l x.1 x.2 c (digits T (Nat.succ c) 0) 0 R S fun R S =>
              relax w l x.1 x.2 c (digits T (Nat.succ c) 1) 1 R S next) c)
        obtain ⟨R₃, S₃, h₃⟩ := ihc R₂ S₂
        exact ⟨R₃, S₃, h₁.trans (h₂.trans h₃)⟩
    exact key 5 R S

theorem sweeps_eq (T w : ℕ) (ds : List (ℕ × ℕ)) (k : ℕ → ℕ → γ) (r R S : ℕ) :
    ∃ R' S', sweeps T w ds k r R S = k R' S' := by
  induction r generalizing R S with
  | zero => exact ⟨R, S, rfl⟩
  | succ r ih =>
    obtain ⟨R₁, S₁, h₁⟩ := sweep_eq T w ds 0 R S (sweeps T w ds k r)
    obtain ⟨R₂, S₂, h₂⟩ := ih R₁ S₁
    exact ⟨R₂, S₂, h₁.trans h₂⟩

end Kernel

/-- The machine with code `T` never halts, by the automaton `ds` for the left side. -/
theorem not_halts_of_regularCheck {T : ℕ} {ds : List (ℕ × ℕ)} {r : ℕ}
    (h : regularCheck T ds r = true) {M : Machine 5} (hM : TabFits (codeTab T) M) :
    ¬ Halts M := by
  simp only [regularCheck] at h
  obtain ⟨R, S, h₁⟩ := sweeps_eq T (Nat.succ (Nat.mul 5 ds.length)) ds (fun R S =>
    befores (Nat.succ (Nat.mul 5 ds.length)) R (regularOK T ds.length ds R S) r
      (Nat.shiftLeft 1 (Nat.mul 5 ds.length))) r (seeds T (Nat.succ (Nat.mul 5 ds.length)) 0 ds)
    (seeds T (Nat.succ (Nat.mul 5 ds.length)) 1 ds)
  rw [h₁] at h
  obtain ⟨acc, h₂⟩ := befores_eq (Nat.succ (Nat.mul 5 ds.length)) R (regularOK T ds.length ds R S)
    r (Nat.shiftLeft 1 (Nat.mul 5 ds.length))
  exact not_halts_of_regularOK (h₂.symm.trans h) hM

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
