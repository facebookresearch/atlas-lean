/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.PartrecCode

/-!
# Monotone machines

The work state is a natural number. A total computable command on this state requests
an input bit, emits a letter, or takes a silent step. A read can observe only the next
unread bit. The command cannot inspect the accumulated output.

A finite or infinite output is specified by all its finite prefixes. For example, a silent
loop after printing a word still produces that word. On infinite inputs the prefix event is
the union over finite input witnesses.
-/

@[expose] public section

namespace Cslib.Solomonoff

open Function

/-- A monotone machine with a numbered output alphabet. A command on the work state returns
`(read, letter, low, high)`. A read consumes one bit and branches to `low` or `high`.
Otherwise the machine emits `letter` if present and moves to `low`. -/
structure Machine (X : Type) [Primcodable X] where
  /-- Initial work state. -/
  initial : ℕ
  /-- Instruction computed without inspecting either external tape. -/
  cmd : ℕ → Bool × Option X × ℕ × ℕ
  /-- Total computability of the instruction. -/
  effective : Computable cmd

variable {X : Type} [Primcodable X] (U : Machine X)

/-- One step on the work state, unread finite input and accumulated output. A read with
no available bit blocks. Other commands can still run after the last bit has been read. -/
def tick (s : ℕ × List Bool × List X) : ℕ × List Bool × List X :=
  let (r, o, l, h) := U.cmd s.1
  if r then
    match s.2.1 with
    | [] => s
    | b :: bs => (if b then h else l, bs, s.2.2)
  else (l, s.2.1, s.2.2 ++ o.toList)

/-- The word written in the first `k` steps on the finite input `p`. -/
def out (p : List Bool) (k : ℕ) : List X :=
  ((tick U)^[k] (U.initial, p, [])).2.2

/-- The output on `p` begins with `x` if some finite run has already written this prefix. -/
def writes (p : List Bool) (x : List X) : Prop :=
  ∃ k, x <+: out U p k

/-- Every monotone machine over the same alphabet can be simulated by prepending a fixed
binary word. Equality of outputs means agreement on all finite prefixes. -/
def Universal : Prop :=
  ∀ T : Machine X, ∃ q : List Bool, ∀ p x, writes U (q ++ p) x ↔ writes T p x

private theorem tick_prefix (s : ℕ × List Bool × List X) : s.2.2 <+: (tick U s).2.2 := by
  unfold tick
  dsimp only
  split
  · split <;> simp
  · exact List.prefix_append _ _

private theorem run_prefix (s : ℕ × List Bool × List X) {j k : ℕ} (h : j ≤ k) :
    ((tick U)^[j] s).2.2 <+: ((tick U)^[k] s).2.2 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [iterate_succ_apply']
    exact ih.trans (tick_prefix U _)

/-- Output can only grow as the machine takes more steps. -/
theorem out_prefix_time (p : List Bool) {j k : ℕ} (h : j ≤ k) : out U p j <+: out U p k :=
  run_prefix U _ h

private theorem append_run (w : ℕ) (p q : List Bool) (x : List X) (k : ℕ) :
    ((tick U)^[k] (w, p, x)).2.2 <+: ((tick U)^[k] (w, p ++ q, x)).2.2 := by
  induction k generalizing w p x with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    cases h : U.cmd w with
    | mk r cmd =>
      cases r
      · simpa [tick, h] using ih cmd.2.1 p (x ++ cmd.1.toList)
      cases p with
      | cons b p => simpa [tick, h] using ih (if b then cmd.2.2 else cmd.2.1) p x
      | nil =>
        have hb : tick U (w, [], x) = (w, [], x) := by simp [tick, h]
        rw [hb, iterate_fixed hb, ← iterate_succ_apply]
        exact run_prefix U (w, [] ++ q, x) (Nat.zero_le _)

/-- Extending the input preserves each prefix already written by a given time. -/
theorem out_prefix_input {p q : List Bool} (h : p <+: q) (k : ℕ) :
    out U p k <+: out U q k := by
  obtain ⟨r, rfl⟩ := h
  exact append_run U _ _ r _ k

/-- By `out_prefix_input`, any extension of a finite program writes all its output prefixes. -/
theorem writes_mono {p q : List Bool} {x : List X} (hp : p <+: q) (h : writes U p x) :
    writes U q x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans (out_prefix_input U hp k)⟩

/-- Any two finite prefixes of the output for one finite input are comparable by
`List.prefix_or_prefix_of_prefix` at the later of their witnessing times. -/
theorem writes_comparable {p : List Bool} {x y : List X} (hx : writes U p x)
    (hy : writes U p y) : x <+: y ∨ y <+: x := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact List.prefix_or_prefix_of_prefix (hj.trans (out_prefix_time U p (le_max_left j k)))
    (hk.trans (out_prefix_time U p (le_max_right j k)))

private theorem computable_tick : Computable (tick U) := by
  have cmd := U.effective.comp (Computable.fst (β := List Bool × List X))
  have input := Computable.fst.comp
    (Computable.snd (α := ℕ) (β := List Bool × List X))
  have output := Computable.snd.comp
    (Computable.snd (α := ℕ) (β := List Bool × List X))
  have arg := Computable.snd.comp cmd
  have low := Computable.fst.comp (Computable.snd.comp arg)
  have high := Computable.snd.comp (Computable.snd.comp arg)
  have read := (Primrec.list_head?.to_comp.comp input).option_casesOn Computable.id
    (Computable.to₂ ((Computable.snd.cond (high.comp .fst) (low.comp .fst)).pair
      (((Primrec.list_tail.to_comp.comp input).comp .fst).pair (output.comp .fst))))
  have emit := (Computable.fst.comp arg).option_casesOn output
    (Computable.to₂ (Primrec.list_concat.to_comp.comp (output.comp .fst) .snd))
  refine ((Computable.fst.comp cmd).cond read (low.pair (input.pair emit))).of_eq ?_
  rintro ⟨w, p, x⟩
  obtain ⟨init, c, hc⟩ := U
  unfold tick
  simp only [id_eq]
  obtain ⟨r, o, l, h⟩ := c w
  cases r
  · cases o <;> simp
  · cases p with
    | nil => rfl
    | cons b p => cases b <;> rfl

/-- For a fixed machine the output is computable uniformly in a finite input and step bound. -/
theorem computable_out : Computable₂ (out U) := by
  have run := Computable.snd.nat_rec
    ((Computable.const U.initial).pair
      (Computable.fst.pair (Computable.const ([] : List X))))
    (Computable.to₂ ((computable_tick U).comp (Computable.snd.comp .snd)))
  refine (Computable.snd.comp (Computable.snd.comp run)).of_eq ?_
  rintro ⟨p, k⟩
  unfold out
  congr 2
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact congrArg (tick U) ih

end Cslib.Solomonoff
