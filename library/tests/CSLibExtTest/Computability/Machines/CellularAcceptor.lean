/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.CellularAcceptor
import Mathlib.Analysis.Asymptotics.Basic

/-! # Tests for cellular automata with communication functions -/

namespace Cslib.Computability.CellularAcceptorTest

open Cslib.Computability CellularAcceptor Asymptotics

/-- Cell states of the test automata: two input letters, and the marks of a cell that has just
received the boundary symbol from the left (`L`), from the right (`R`) or from both sides
(`LR`). -/
private inductive St
  | a | b | L | R | LR
  deriving DecidableEq

open St

private instance : Fintype St where
  elems := {a, b, L, R, LR}
  complete x := by cases x <;> simp

/-- A silent automaton whose cells record from which sides they receive the boundary symbol at
the current step, and otherwise return to `a`. It accepts when the leftmost cell gets `#` from
both sides. -/
private def recorder : CellularAcceptor St Unit where
  accept := {LR}
  input := {a, b}
  input_nonempty := ⟨a, by simp⟩
  bl _ := ⊥
  br _ := ⊥
  δ x _ y := match x, y with
    | .boundary, .boundary => LR
    | .boundary, .msg _ => L
    | .msg _, .boundary => R
    | .msg _, .msg _ => a

-- At the first step of a two-way automaton the leftmost cell receives `#` from the left and the
-- rightmost cell from the right.
example : (List.range' 1 3).map (recorder.state false [a, a, a] 1) = [L, a, R] := by decide

-- Run as a one-way automaton, the leftmost cell receives no boundary symbol.
example : (List.range' 1 3).map (recorder.state true [a, a, a] 1) = [a, a, R] := by decide

-- The boundary symbols come only once: at the second step no cell receives one.
example : (List.range' 1 3).map (recorder.state false [a, a, a] 2) = [a, a, a] := by decide

-- A single cell is both outer cells: it receives `#` from both sides, or only from the right.
example : recorder.state false [a] 1 1 = LR := by decide

example : recorder.state true [a] 1 1 = R := by decide

-- So the one-letter input is accepted, at time `1`, by the two-way automaton ...
example : [a] ∈ recorder.language false :=
  ⟨by simp, by simp [recorder], 1, show recorder.state false [a] 1 1 = LR by decide⟩

-- ... but not by the one-way one, whose single cell never gets `#` from the left.
example : [a] ∉ recorder.language true := by
  rintro ⟨-, -, t, ht⟩
  rcases t with _ | _ | t <;> simp [state, recorder] at ht

-- Acceptance needs a nonempty input over the input symbols.
example : [] ∉ recorder.language false := fun h => h.1 rfl

example : [L] ∉ recorder.language false := fun h => by
  simpa [recorder] using h.2.1 L (by simp)

-- A time complexity `t` has `t(n) ≥ n`, so the zero function is none.
example : ¬ recorder.HasTimeComplexity false (fun _ => 0) := fun h => by
  simpa using h.1 1

/-- A silent automaton whose cells ignore what they receive and step from `a` to `L`, then to
`LR`, where they stay. It accepts at `LR`, so at time `2`. -/
private def clock : CellularAcceptor St Unit where
  accept := {LR}
  input := {a}
  input_nonempty := ⟨a, rfl⟩
  bl _ := ⊥
  br _ := ⊥
  δ _ s _ := match s with
    | .a => L
    | _ => LR

private theorem clock_accepts : [a] ∈ clock.language false :=
  ⟨by simp, by simp [clock], 2, show clock.state false [a] 2 1 = LR by decide⟩

-- `clock` accepts `a` only at time `2`, after `|a| = 1` steps, so it does not work in real time ...
example : ¬ clock.IsRealTime false := by
  rintro ⟨-, h⟩
  obtain ⟨j, hj, hacc⟩ := h [a] clock_accepts
  simp only [id, List.length_cons, List.length_nil] at hj
  rcases j with _ | _ | j
  · simp [state, clock] at hacc
  · simp [state, clock] at hacc
  · omega

-- ... but it accepts every accepted word within `|w| + 1` steps.
example : clock.HasTimeComplexity false (fun n => n + 1) := by
  refine ⟨fun n => Nat.le_succ n, fun w hw => ?_⟩
  obtain ⟨hne, hin, -⟩ := hw
  obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x = a := by simpa [clock] using hin x (by simp)
  subst hx
  exact ⟨2, by simp only [List.length_cons]; omega, by simp [state, clock]⟩

/-- Each cell sends its state to its left neighbor and takes the state it receives from the
right, if any: the word moves one cell to the left at each step. -/
private def leftShift : CellularAcceptor St St where
  accept := {b}
  input := {a, b}
  input_nonempty := ⟨a, by simp⟩
  bl s := s
  br _ := ⊥
  δ _ s y := match y with
    | .msg (s' : St) => s'
    | _ => s

-- Cell `i` reads `b_l` of cell `i + 1`: the `b` of cell 3 reaches cell 1 at time 2, so the
-- input `a a b` is accepted in real time.
example : (List.range' 1 3).map (leftShift.state true [a, a, b] 1) = [a, b, b] := by decide

example : (List.range' 1 3).map (leftShift.state true [a, a, b] 2) = [b, b, b] := by decide

example : [a, a, b] ∈ leftShift.language true :=
  ⟨by simp, by simp [leftShift], 2, show leftShift.state true [a, a, b] 2 1 = b by decide⟩

/-- Each cell sends its state to its right neighbor and takes the state it receives from the
left, if any: the word moves one cell to the right at each step. -/
private def rightShift : CellularAcceptor St St where
  accept := {b}
  input := {a, b}
  input_nonempty := ⟨a, by simp⟩
  bl _ := ⊥
  br s := s
  δ x s _ := match x with
    | .msg (s' : St) => s'
    | _ => s

-- Cell `i` reads `b_r` of cell `i - 1`.
example : (List.range' 1 3).map (rightShift.state false [b, a, a] 1) = [b, b, a] := by decide

-- Every cell sends to the right at every step, so each link communicates at each step: the
-- `b_r` half of a communication counts as well.
example : rightShift.com false [b, a, a] 1 3 = 3 := by
  have hset : {j : ℕ | j < 3 ∧ (rightShift.br (rightShift.state false [b, a, a] j 1) ≠ ⊥ ∨
      rightShift.bl (rightShift.state false [b, a, a] j (1 + 1)) ≠ ⊥)} = ↑(Finset.range 3) := by
    ext j
    simp [rightShift]
  rw [com, hset, Set.ncard_coe_finset, Finset.card_range]

/-- Every cell keeps its state; a cell in state `b` sends a symbol to the left at every step,
and no cell sends anything to the right. It accepts when the leftmost cell is in state `b`. -/
private def beeper : CellularAcceptor St Unit where
  accept := {b}
  input := {a, b}
  input_nonempty := ⟨a, by simp⟩
  bl s := if s = b then ((() : Unit) : WithBot Unit) else ⊥
  br _ := ⊥
  δ _ s _ := s

private theorem beeper_state (oneWay : Bool) (w : List St) (t i : ℕ) :
    beeper.state oneWay w t i = beeper.state oneWay w 0 i := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem beeper_bl (s : St) :
    beeper.bl s = if s = b then ((() : Unit) : WithBot Unit) else ⊥ :=
  rfl

private theorem beeper_br (s : St) : beeper.br s = ⊥ :=
  rfl

/-- On `beeper`, a link carries a communication at every step if its right cell is `b`, and at
no step otherwise. -/
private theorem beeper_com (oneWay : Bool) (w : List St) (i t : ℕ) :
    beeper.com oneWay w i t = if beeper.state oneWay w 0 (i + 1) = b then t else 0 := by
  unfold com
  split_ifs with h
  · have hset : {j : ℕ | j < t ∧ (beeper.br (beeper.state oneWay w j i) ≠ ⊥ ∨
        beeper.bl (beeper.state oneWay w j (i + 1)) ≠ ⊥)} = ↑(Finset.range t) := by
      ext j
      simp [beeper_state oneWay w j (i + 1), h, beeper_bl, beeper_br]
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  · have hset : {j : ℕ | j < t ∧ (beeper.br (beeper.state oneWay w j i) ≠ ⊥ ∨
        beeper.bl (beeper.state oneWay w j (i + 1)) ≠ ⊥)} = ∅ := by
      ext j
      simp [beeper_state oneWay w j (i + 1), h, beeper_bl, beeper_br]
    rw [hset, Set.ncard_empty]

-- On `a b a b`, links 1 and 3 have a `b` on their right and communicate at each of the 4 steps
-- of the real-time window; link 2 never communicates.
example : beeper.com false [a, b, a, b] 1 4 = 4 := by
  rw [beeper_com]; decide

example : beeper.com false [a, b, a, b] 2 4 = 0 := by
  rw [beeper_com]; decide

-- Only the steps before the time bound count.
example : beeper.com false [a, b, a, b] 1 2 = 2 := by
  rw [beeper_com]; decide

example : beeper.mcomm false id [a, b, a, b] = 4 := by
  simp only [mcomm, beeper_com, id, List.length_cons, List.length_nil]
  decide

example : beeper.scomm false id [a, b, a, b] = 8 := by
  simp only [scomm, beeper_com, id, List.length_cons, List.length_nil]
  decide

-- A one-letter input has no link, so the maximum and the sum are both `0`.
example : beeper.mcomm true id [b] = 0 := by
  simp [mcomm]

example : beeper.scomm true id [b] = 0 := by
  simp [scomm]

private theorem beeper_com_le (oneWay : Bool) (w : List St) (i t : ℕ) :
    beeper.com oneWay w i t ≤ t := by
  rw [beeper_com]
  split_ifs <;> omega

-- `beeper` sends nothing to the right.
example : beeper.IsOneWay := fun _ => rfl

/-- `beeper` accepts at time `0` or never, so it works in real time. -/
private theorem beeper_isRealTime : beeper.IsRealTime true := by
  refine ⟨fun n => le_rfl, fun w hw => ?_⟩
  obtain ⟨-, -, t, ht⟩ := hw
  exact ⟨0, Nat.zero_le _, by rwa [beeper_state] at ht⟩

-- Each link communicates at most once a step, so `beeper` is an `MC(n)`-OCA in real time ...
example : beeper.IsMCOCA id id := by
  refine ⟨fun _ => rfl, id, isBigO_refl _ _, beeper_isRealTime, fun w _ => ?_⟩
  exact Finset.sup_le fun i _ => beeper_com_le true w i _

-- On `bⁿ`, link 1 has a `b` on its right and communicates at each of the `n` real-time steps, so
-- no constant bounds `mcomm`: `beeper` is not an `MC(1)`-OCA in real time.
example : ¬ beeper.IsMCOCA id (fun _ => 1) := by
  rintro ⟨-, g, hg, -, hbound⟩
  obtain ⟨C, hC⟩ := hg.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  set n := max N (⌈C⌉₊ + 2) with hn
  have hn2 : 2 ≤ n := le_trans (by omega) (le_max_right _ _)
  have hget (k : ℕ) (hk : k < n) : (List.replicate n b).getD k beeper.input_nonempty.some = b := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hw : List.replicate n b ∈ beeper.language true := by
    refine ⟨?_, fun x hx => ?_, 0, ?_⟩
    · simpa [List.replicate_eq_nil_iff] using (by omega : n ≠ 0)
    · rw [List.eq_of_mem_replicate hx]
      simp [beeper]
    · show beeper.state true (List.replicate n b) 0 1 ∈ ({b} : Set St)
      simp only [state, Nat.sub_self]
      rw [hget 0 (by omega)]
      rfl
  have hcom : beeper.com true (List.replicate n b) 1 n = n := by
    have h2 : beeper.state true (List.replicate n b) 0 (1 + 1) = b := by
      simp only [state, Nat.add_sub_cancel]
      exact hget 1 (by omega)
    simp [beeper_com, h2]
  have hm : n ≤ beeper.mcomm true id (List.replicate n b) := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 ((List.replicate n b).length - 1) := by
      simp only [List.length_replicate, Finset.mem_Icc]
      omega
    calc n = beeper.com true (List.replicate n b) 1 (id (List.replicate n b).length) := by
          simp [hcom]
      _ ≤ beeper.mcomm true id (List.replicate n b) :=
          Finset.le_sup (f := fun i => beeper.com true (List.replicate n b) i
            (id (List.replicate n b).length)) h1
  have hgn : n ≤ g n := by
    simpa using hm.trans (hbound _ hw)
  have hCn := hN n (le_max_left _ _)
  simp only [Real.norm_eq_abs, Nat.abs_cast, Nat.cast_one, abs_one, mul_one] at hCn
  have hlt : C < n := by
    have : (⌈C⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast le_max_right N (⌈C⌉₊ + 2)
    linarith [Nat.le_ceil C]
  have : (n : ℝ) ≤ g n := by exact_mod_cast hgn
  linarith

-- ... and, summing over the `n - 1` links, an `SC(n²)`-OCA in real time.
example : beeper.IsSCOCA id (fun n => n * n) := by
  refine ⟨fun _ => rfl, fun n => n * n, isBigO_refl _ _, beeper_isRealTime, fun w _ => ?_⟩
  calc beeper.scomm true id w ≤ ∑ _i ∈ Finset.Icc 1 (w.length - 1), w.length :=
        Finset.sum_le_sum fun i _ => beeper_com_le true w i _
    _ = (w.length - 1) * w.length := by simp
    _ ≤ w.length * w.length := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end Cslib.Computability.CellularAcceptorTest
