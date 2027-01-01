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
# Finding cycles in many runs at once

A phase of the search runs all lanes of a batch for a fixed number of steps and compares each
configuration with the one at the start of the phase. A second tape marks the cell where the head
was at that time, which gives the displacement and the part of the tape that was visited.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

variable {γ : Type}

/-! ### Evaluation control -/

/-- Evaluate a column before going on. -/
noncomputable def force (x : ℕ) (k : γ) : γ :=
  Bool.rec (motive := fun _ => γ) k k (Nat.beq x 0)

@[simp]
theorem force_eq (x : ℕ) (k : γ) : force x k = k := by
  unfold force
  cases Nat.beq x 0 <;> rfl

/-- Drop the blank end of a side. -/
noncomputable def trim (xs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => force x
    (List.rec (motive := fun _ => List ℕ)
      (Bool.rec (motive := fun _ => List ℕ) [x] [] (Nat.beq x 0)) (fun y ys _ => x :: y :: ys) ih))
    xs

theorem trim_cons (x : ℕ) (xs : List ℕ) :
    trim (x :: xs) = [] ∧ x = 0 ∧ trim xs = [] ∨ trim (x :: xs) = x :: trim xs := by
  have h : trim (x :: xs) = List.rec (motive := fun _ => List ℕ)
      (Bool.rec (motive := fun _ => List ℕ) [x] [] (Nat.beq x 0)) (fun y ys _ => x :: y :: ys)
      (trim xs) := force_eq _ _
  rw [h]
  cases trim xs with
  | cons y ys => exact .inr rfl
  | nil =>
    cases hx : Nat.beq x 0 with
    | false => exact .inr rfl
    | true => exact .inl ⟨rfl, Nat.eq_of_beq_eq_true hx, rfl⟩

theorem getD_map_trim {f : ℕ → Bool} (hf : f 0 = false) (xs : List ℕ) (n : ℕ) :
    ((trim xs).map f).getD n false = (xs.map f).getD n false := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rcases trim_cons x xs with ⟨h, rfl, h'⟩ | h
    · rw [h]
      cases n with
      | zero => exact hf.symm
      | succ n =>
        have := ih n
        rw [h'] at this
        exact this
    · rw [h]
      cases n with
      | zero => rfl
      | succ n => exact ih n

theorem getD_trim (i : ℕ) (xs : List ℕ) (n : ℕ) :
    ((trim xs).map fun n => n.testBit i).getD n false =
      (xs.map fun n => n.testBit i).getD n false :=
  getD_map_trim (f := fun n => n.testBit i) (Nat.zero_testBit i) xs n

/-- Evaluate a configuration and drop the blank ends of the tapes. -/
noncomputable def Cfg.tidy (s : Cfg ℕ) (k : Cfg ℕ → γ) : γ :=
  force s.s0 (force s.s1 (force s.s2 (force s.c (k ⟨s.s0, s.s1, s.s2, s.c, trim s.l, trim s.r⟩))))

/-- One lane of a batch of tables. -/
def Tab.lane (t : Tab ℕ) (i : ℕ) : Tab Bool := t.map fun n => n.testBit i

/-- One lane of a batch of configurations. -/
def Cfg.lane (s : Cfg ℕ) (i : ℕ) : Cfg Bool := s.map fun n => n.testBit i

theorem CfgFits.congr {s s' : Cfg Bool} {c : Config 5} {q : Fin 5} (h : CfgFits s c q)
    (hb : (s'.s0, s'.s1, s'.s2, s'.c) = (s.s0, s.s1, s.s2, s.c))
    (hl : ∀ n, s'.l.getD n false = s.l.getD n false)
    (hr : ∀ n, s'.r.getD n false = s.r.getD n false) : CfgFits s' c q := by
  simp only [Prod.mk.injEq] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  exact ⟨h.state, by rw [h0, h1, h2]; exact h.bits, by rw [h3]; exact h.scan,
    fun n => by rw [hl]; exact h.left n, fun n => by rw [hr]; exact h.right n⟩

theorem CfgFits.tidy {s : Cfg ℕ} {i : ℕ} {c : Config 5} {q : Fin 5} (h : CfgFits (s.lane i) c q) :
    CfgFits (Cfg.lane ⟨s.s0, s.s1, s.s2, s.c, trim s.l, trim s.r⟩ i) c q :=
  h.congr rfl (getD_trim i s.l) (getD_trim i s.r)

/-! ### One lane after some steps -/

/-- The states in `P` contain all states that instructions of `T` enter. -/
def Closed (T : Tab Bool) (P : Fin 5 → Prop) : Prop := ∀ q a q', T.code q a = bitsOf q' → P q'

/-- A lane after at most `n` further steps, in a state of `P`; if it took fewer steps, its
instruction is undefined. -/
def Reaches (M : Machine 5) (T : Tab Bool) (P : Fin 5 → Prop) (t n : ℕ) (s : Cfg Bool) : Prop :=
  ∃ j ≤ n, ∃ q, P q ∧ CfgFits s (run M (t + j)) q ∧
    (j = n ∨ T.code q s.c = (false, false, false))

theorem Reaches.zero {M : Machine 5} {T : Tab Bool} {P : Fin 5 → Prop} {t : ℕ} {s : Cfg Bool}
    {q : Fin 5} (hq : P q) (h : CfgFits s (run M t) q) : Reaches M T P t 0 s :=
  ⟨0, le_rfl, q, hq, h, .inl rfl⟩

theorem Reaches.succ {M : Machine 5} {T : Tab Bool} {P : Fin 5 → Prop} (hT : TabFits T M)
    (hP : Closed T P) {t n : ℕ} {s : Cfg Bool} (h : Reaches M T P t n s) :
    ∃ s' act mR mL,
      withStep and or xor false T s (fun s a b c => (s, a, b, c)) = (s', act, mR, mL) ∧
      Reaches M T P t (n + 1) s' ∧
      (act = false → mR = false ∧ mL = false ∧ ∃ j ≤ n, ∃ q, CfgFits s' (run M (t + j)) q ∧
        T.code q s'.c = (false, false, false)) ∧
      (act = true → ∃ q q', CfgFits s (run M (t + n)) q ∧ CfgFits s' (run M (t + n + 1)) q' ∧
        mL = !mR ∧ (run M (t + n + 1)).head = (run M (t + n)).head + (dir mR).shift) := by
  obtain ⟨j, hj, q, hPq, hs, hjn⟩ := h
  rcases hT q s.c with h0 | ⟨q', hq', hM⟩
  · obtain ⟨s', hs', hfit, hc⟩ := hs.stay h0 fun s a b c => (s, a, b, c)
    refine ⟨s', false, false, false, hs', ⟨j, by omega, q, hPq, hfit, .inr (hc ▸ h0)⟩,
      fun _ => ⟨rfl, rfl, j, hj, q, hfit, hc ▸ h0⟩, fun h => absurd h (by simp)⟩
  · have hjn' : j = n := by
      rcases hjn with h | h
      · exact h
      · rw [h] at hq'
        exfalso
        revert hq'
        fin_cases q' <;> simp [bitsOf]
    subst hjn'
    obtain ⟨s', hs', hfit, hhead⟩ := hs.move hq' hM fun s a b c => (s, a, b, c)
    rw [← run_succ] at hfit hhead
    exact ⟨s', true, _, _, hs', ⟨j + 1, le_rfl, q', hP _ _ _ hq', hfit, .inl rfl⟩,
      fun h => absurd h (by simp), fun _ => ⟨q, q', hs, hfit, rfl, hhead⟩⟩

/-! ### Runs with a marker -/

/-- The marker tape and the sets of cells visited to the left and to the right of the marker. -/
structure Mark (α : Type) where
  c : α
  l : List α
  r : List α
  el : List α
  er : List α

/-- The marker of a lane is correct after `j` steps from time `τ`. -/
structure MarkFits (M : Machine 5) (τ j : ℕ) (m : Mark Bool) : Prop where
  c : m.c = decide ((run M τ).head = (run M (τ + j)).head)
  l : ∀ n : ℕ, m.l.getD n false = decide ((run M τ).head = (run M (τ + j)).head - 1 - n)
  r : ∀ n : ℕ, m.r.getD n false = decide ((run M τ).head = (run M (τ + j)).head + 1 + n)
  el : ∀ n : ℕ, (∃ i ≤ j, (run M (τ + i)).head ≤ (run M τ).head - 1 - n) → m.el.getD n false = true
  er : ∀ n : ℕ, (∃ i ≤ j, (run M τ).head + 1 + n ≤ (run M (τ + i)).head) → m.er.getD n false = true

theorem bitsOf_injective : Function.Injective bitsOf := by decide

/-- A machine never halts if after `j` steps the state, the scanned cell, all cells on one side and
the cells on the other side that were visited since are the same. -/
theorem not_halts_of_repeat {M : Machine 5} {τ j : ℕ} {s₀ s : Cfg Bool} {m : Mark Bool}
    {q₀ q : Fin 5} (h₀ : CfgFits s₀ (run M τ) q₀) (h : CfgFits s (run M (τ + j)) q)
    (hm : MarkFits M τ j m) (hj : 0 < j)
    (hb : (s.s0, s.s1, s.s2, s.c) = (s₀.s0, s₀.s1, s₀.s2, s₀.c))
    (hd : (∀ k, m.r.getD k false = false ∧ s.r.getD k false = s₀.r.getD k false ∧
        (m.el.getD k false = true → s.l.getD k false = s₀.l.getD k false)) ∨
      ∀ k, m.l.getD k false = false ∧ s.l.getD k false = s₀.l.getD k false ∧
        (m.er.getD k false = true → s.r.getD k false = s₀.r.getD k false)) : ¬ Halts M := by
  simp only [Prod.mk.injEq] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hq : q = q₀ := bitsOf_injective (by rw [← h.bits, ← h₀.bits, h1, h2, h3])
  subst hq
  have hlive : (run M (τ + j)).state ≠ none := by
    rw [h.state]
    exact Option.some_ne_none _
  have hscan : (run M (τ + j)).tape (run M (τ + j)).head = (run M τ).tape (run M τ).head := by
    rw [h.scan, h₀.scan, h4]
  rcases hd with hd | hd
  · have hx : (run M τ).head ≤ (run M (τ + j)).head := by
      by_contra! hlt
      have := hm.r ((run M τ).head - (run M (τ + j)).head - 1).toNat
      rw [(hd _).1] at this
      have := of_decide_eq_false this.symm
      omega
    apply not_halts_of_cycle hj hlive (h.state.trans h₀.state.symm) hx
    rintro y ⟨i, hi, hy⟩
    rcases lt_trichotomy y (run M τ).head with hlt | rfl | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (run M τ).head - 1 - n :=
        ⟨((run M τ).head - 1 - y).toNat, by omega⟩
      have := (hd n).2.2 (hm.el n ⟨i, hi, by omega⟩)
      rw [hn, h₀.left, ← this, ← h.left]
      congr 1
      ring
    · rw [← hscan]
      congr 1
      ring
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (run M τ).head + 1 + n :=
        ⟨(y - (run M τ).head - 1).toNat, by omega⟩
      have := (hd n).2.1
      rw [hn, h₀.right, ← this, ← h.right]
      congr 1
      ring
  · have hx : (run M (τ + j)).head ≤ (run M τ).head := by
      by_contra! hlt
      have := hm.l ((run M (τ + j)).head - (run M τ).head - 1).toNat
      rw [(hd _).1] at this
      have := of_decide_eq_false this.symm
      omega
    apply not_halts_of_cycle_left hj hlive (h.state.trans h₀.state.symm) hx
    rintro y ⟨i, hi, hy⟩
    rcases lt_trichotomy y (run M τ).head with hlt | rfl | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (run M τ).head - 1 - n :=
        ⟨((run M τ).head - 1 - y).toNat, by omega⟩
      have := (hd n).2.1
      rw [hn, h₀.left, ← this, ← h.left]
      congr 1
      ring
    · rw [← hscan]
      congr 1
      ring
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (run M τ).head + 1 + n :=
        ⟨(y - (run M τ).head - 1).toNat, by omega⟩
      have := (hd n).2.2 (hm.er n ⟨i, hi, by omega⟩)
      rw [hn, h₀.right, ← this, ← h.right]
      congr 1
      ring

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
