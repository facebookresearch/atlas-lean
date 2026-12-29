/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.TimeVerification.Problems
import Mathlib.Data.Finset.Lattice.Fold

/-! # A sub-threshold clock forces constant time -/

public section

open _root_.Turing
open scoped NNReal

namespace Cslib.Turing.TimeVerification

private def AgreeBelow {Γ : Type} (x y : BiTape Γ) (cutoff : ℤ) : Prop :=
  ∀ i < cutoff, x.toTape.nth i = y.toTape.nth i

private theorem agree_init {Γ : Type} (u v : List Γ) :
    AgreeBelow (BiTape.mk₁ (u ++ v)) (BiTape.mk₁ u) u.length := by
  intro i hi
  rw [BiTape.nth_toTape_mk₁, BiTape.nth_toTape_mk₁]
  by_cases h : 0 ≤ i
  · simp only [h, ite_true]
    exact List.getElem?_append_left (by omega)
  · simp [h]

private theorem AgreeBelow.head {Γ : Type} {x y : BiTape Γ} {cutoff : ℤ}
    (h : AgreeBelow x y cutoff) (hc : 0 < cutoff) : x.head = y.head := by
  simpa only [Tape.nth_zero, BiTape.head_toTape] using h 0 hc

private theorem AgreeBelow.move {Γ : Type} {x y : BiTape Γ} {cutoff : ℤ}
    (h : AgreeBelow x y cutoff) (d : Option Dir) :
    AgreeBelow (x.optionMove d) (y.optionMove d) (cutoff - BiTape.optionMoveOffset d) := by
  intro i hi
  rw [BiTape.nth_toTape_optionMove, BiTape.nth_toTape_optionMove]
  exact h _ (by omega)

private theorem AgreeBelow.writeMove {Γ : Type} {x y : BiTape Γ} {cutoff : ℤ}
    (h : AgreeBelow x y cutoff) (a : Option Γ) (d : Option Dir) :
    AgreeBelow ((x.write a).optionMove d) ((y.write a).optionMove d)
      (cutoff - BiTape.optionMoveOffset d) := by
  intro i hi
  rw [BiTape.nth_toTape_write_optionMove, BiTape.nth_toTape_write_optionMove]
  rw [h _ (by omega)]

private theorem one_pos_le (M : OneTape) (w : List M.signature.Input) (n : ℕ) :
    (M.run w n).2 ≤ (n : ℤ) := by
  induction n with
  | zero => simp [OneTape.run, OneTape.init]
  | succ n ih =>
    let x := M.run w n
    change x.2 ≤ (n : ℤ) at ih
    simp only [OneTape.run, Function.iterate_succ_apply']
    change (M.step x).2 ≤ ((n + 1 : ℕ) : ℤ)
    cases hx : x.1.state with
    | inr b => simp only [OneTape.step, hx]; omega
    | inl q =>
      simp only [OneTape.step, hx]
      have h := (BiTape.optionMoveOffset_bound (some (M.transition q x.1.tape.head).2.1)).2
      omega

private theorem multi_pos_le (M : MultiTape) (w : List M.signature.Input) (n : ℕ) :
    (M.run w n).inputPos ≤ (n : ℤ) := by
  induction n with
  | zero => simp [MultiTape.run, MultiTape.init]
  | succ n ih =>
    let x := M.run w n
    change x.inputPos ≤ (n : ℤ) at ih
    simp only [MultiTape.run, Function.iterate_succ_apply']
    change (M.step x).inputPos ≤ ((n + 1 : ℕ) : ℤ)
    cases hx : x.state with
    | inr b => simp only [MultiTape.step, hx]; omega
    | inl q =>
      simp only [MultiTape.step, hx]
      have h := (BiTape.optionMoveOffset_bound
        (M.transition q x.input.head (fun i => (x.work i).head)).1).2
      omega

private theorem one_prefix (M : OneTape) (u v : List M.signature.Input) (n : ℕ)
    (hn : n ≤ u.length) :
    let x := M.run (u ++ v) n
    let y := M.run u n
    x.1.state = y.1.state ∧ x.2 = y.2 ∧
      AgreeBelow x.1.tape y.1.tape ((u.length : ℤ) - x.2) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    simpa [OneTape.run, OneTape.init, List.map_append,
      Cslib.Computability.Turing.SingleTape.Cfg.mk₁] using
      agree_init (u.map M.signature.letter) (v.map M.signature.letter)
  | succ n ih =>
    let x := M.run (u ++ v) n
    let y := M.run u n
    obtain ⟨hs, hp, ha⟩ := ih (by omega)
    change x.1.state = y.1.state at hs
    change x.2 = y.2 at hp
    change AgreeBelow x.1.tape y.1.tape ((u.length : ℤ) - x.2) at ha
    simp only [OneTape.run, Function.iterate_succ_apply']
    change (M.step x).1.state = (M.step y).1.state ∧ (M.step x).2 = (M.step y).2 ∧
      AgreeBelow (M.step x).1.tape (M.step y).1.tape ((u.length : ℤ) - (M.step x).2)
    have hpos : x.2 ≤ (n : ℤ) := one_pos_le M _ n
    have hhead := ha.head (by omega)
    cases hx : x.1.state with
    | inr b =>
      have hy := hs.symm.trans hx
      simpa only [OneTape.step, hx, hy, true_and] using And.intro hp ha
    | inl q =>
      have hy := hs.symm.trans hx
      let a := M.transition q y.1.tape.head
      simp only [OneTape.step, hx, hy, hhead, true_and]
      change x.2 + BiTape.optionMoveOffset (some a.2.1) =
        y.2 + BiTape.optionMoveOffset (some a.2.1) ∧ _
      refine ⟨congrArg (· + BiTape.optionMoveOffset (some a.2.1)) hp, ?_⟩
      simpa only [sub_add_eq_sub_sub] using ha.writeMove a.1 (some a.2.1)

private theorem multi_prefix (M : MultiTape) (u v : List M.signature.Input) (n : ℕ)
    (hn : n ≤ u.length) :
    let x := M.run (u ++ v) n
    let y := M.run u n
    x.state = y.state ∧ x.inputPos = y.inputPos ∧ x.work = y.work ∧
      AgreeBelow x.input y.input ((u.length : ℤ) - x.inputPos) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    simpa [MultiTape.run, MultiTape.init, List.map_append] using
      agree_init (u.map M.signature.letter) (v.map M.signature.letter)
  | succ n ih =>
    let x := M.run (u ++ v) n
    let y := M.run u n
    obtain ⟨hs, hp, hw, ha⟩ := ih (by omega)
    change x.state = y.state at hs
    change x.inputPos = y.inputPos at hp
    change x.work = y.work at hw
    change AgreeBelow x.input y.input ((u.length : ℤ) - x.inputPos) at ha
    simp only [MultiTape.run, Function.iterate_succ_apply']
    change (M.step x).state = (M.step y).state ∧ (M.step x).inputPos = (M.step y).inputPos ∧
      (M.step x).work = (M.step y).work ∧
      AgreeBelow (M.step x).input (M.step y).input ((u.length : ℤ) - (M.step x).inputPos)
    have hpos : x.inputPos ≤ (n : ℤ) := multi_pos_le M _ n
    have hhead := ha.head (by omega)
    cases hx : x.state with
    | inr b =>
      have hy := hs.symm.trans hx
      simpa only [MultiTape.step, hx, hy, true_and] using And.intro hp (And.intro hw ha)
    | inl q =>
      have hy := hs.symm.trans hx
      let a := M.transition q y.input.head (fun i => (y.work i).head)
      simp only [MultiTape.step, hx, hy, hhead, hw, true_and]
      change x.inputPos + BiTape.optionMoveOffset a.1 =
        y.inputPos + BiTape.optionMoveOffset a.1 ∧ _
      refine ⟨congrArg (· + BiTape.optionMoveOffset a.1) hp, ?_⟩
      simpa only [sub_add_eq_sub_sub] using ha.move a.1

private theorem persists {C : Type} (step : C → C) (result : C → Option Bool)
    (fixed : ∀ c b, result c = some b → step c = c) (c : C) {s n : ℕ} {b : Bool}
    (hle : s ≤ n) (h : result ((step^[s]) c) = some b) :
    result ((step^[n]) c) = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', fixed _ _ ih]
    exact ih

private theorem one_persists (M : OneTape) (w : List M.signature.Input) {s n : ℕ} {b : Bool}
    (hle : s ≤ n) (h : M.evalSteps w s = some b) : M.evalSteps w n = some b := by
  exact persists M.step (fun c => verdict c.1.state) (fun c b h => by
    cases hs : c.1.state <;> simp_all [OneTape.step, verdict]) (M.init w) hle h

private theorem multi_persists (M : MultiTape) (w : List M.signature.Input) {s n : ℕ} {b : Bool}
    (hle : s ≤ n) (h : M.evalSteps w s = some b) : M.evalSteps w n = some b := by
  exact persists M.step (fun c => verdict c.state) (fun c b h => by
    cases hs : c.state <;> simp_all [MultiTape.step, verdict]) (M.init w) hle h

private theorem below_threshold {I : Type} (eval : List I → ℕ → Option Bool)
    (pos : List I → ℕ → ℤ) (pos_le : ∀ w n, pos w n ≤ (n : ℤ))
    (stable : ∀ w {s n b}, s ≤ n → eval w s = some b → eval w n = some b)
    (samePrefix : ∀ u v n, n ≤ u.length → eval (u ++ v) n = eval u n)
    {T : ℕ → ℝ≥0} {n₀ : ℕ} (hT : (T n₀ : ℝ) < (n₀ : ℝ) + 1)
    (h : ∀ w, ∃ (s : ℕ) (b : Bool), (s : ℝ) ≤ T w.length ∧ eval w s = some b) :
    (∀ w n, eval w n = none → pos w n < n₀ ∨ (w.length : ℤ) ≤ pos w n) ∧
      ∃ C : ℕ, ∀ w, ∃ (s : ℕ) (b : Bool), s ≤ C ∧ eval w s = some b := by
  have hlong (w : List I) (hw : n₀ ≤ w.length) : ∃ b, eval w n₀ = some b := by
    let u := w.take n₀
    let v := w.drop n₀
    have hu : u.length = n₀ := by simp [u, Nat.min_eq_left hw]
    obtain ⟨s, b, hs, he⟩ := h u
    rw [hu] at hs
    have hn : s ≤ n₀ := by
      have hlt : (s : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by simpa using hs.trans_lt hT
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    have hv : u ++ v = w := List.take_append_drop n₀ w
    exact ⟨b, (hv ▸ samePrefix u v n₀ hu.ge).trans (stable u hn he)⟩
  refine ⟨?_, ?_⟩
  · intro w n he
    by_cases hw : n₀ ≤ w.length
    · obtain ⟨b, hb⟩ := hlong w hw
      have hn : n < n₀ := by
        by_contra hn
        exact (by simp : (none : Option Bool) ≠ some b)
          (he.symm.trans (stable w (by omega) hb))
      exact .inl (lt_of_le_of_lt (pos_le w n) (by exact_mod_cast hn))
    · omega
  · let C := max n₀ ((Finset.range (n₀ + 1)).sup fun k => ⌊(T k : ℝ)⌋₊)
    refine ⟨C, fun w => ?_⟩
    by_cases hw : n₀ ≤ w.length
    · obtain ⟨b, hb⟩ := hlong w hw
      exact ⟨n₀, b, le_max_left _ _, hb⟩
    · obtain ⟨s, b, hs, he⟩ := h w
      have hfloor := (Nat.le_floor_iff (NNReal.coe_nonneg _)).2 hs
      have hm : w.length ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup (f := fun k => ⌊(T k : ℝ)⌋₊) hm
      exact ⟨s, b, hfloor.trans (hle.trans (le_max_right _ _)), he⟩

/-- If a one-tape machine runs within `T` and `T(n₀) < n₀ + 1`, it never reads an
original input position at index `n₀` or greater, and has a single natural constant
bound on its halting time for all input words. Indexing starts at zero, and only
reads before reaching a terminal state count.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), proof of Lemma 3.1 and Proposition 4.6.

Derived here by comparing the two-way tapes on a common prefix. -/
theorem OneTape.constant_of_below_threshold (M : OneTape) {T : ℕ → ℝ≥0} {n₀ : ℕ}
    (h : M.RunsInTime T) (hT : (T n₀ : ℝ) < (n₀ : ℝ) + 1) :
    (∀ w n, M.evalSteps w n = none →
      (M.run w n).2 < n₀ ∨ (w.length : ℤ) ≤ (M.run w n).2) ∧
      ∃ C : ℕ, M.RunsInTime (fun _ => C) := by
  have hh := below_threshold M.evalSteps (fun w n => (M.run w n).2) (one_pos_le M)
    (one_persists M) (fun u v n hn => congrArg verdict (one_prefix M u v n hn).1) hT h
  refine ⟨hh.1, ?_⟩
  obtain ⟨C, hC⟩ := hh.2
  refine ⟨C, fun w => ?_⟩
  obtain ⟨s, b, hs, hb⟩ := hC w
  refine ⟨s, b, ?_, hb⟩
  change (s : ℝ) ≤ ((C : ℝ≥0) : ℝ)
  exact_mod_cast hs

/-- If a multi-tape machine runs within `T` and `T(n₀) < n₀ + 1`, it never reads an
original input position at index `n₀` or greater, and has a single natural constant
bound on its halting time for all input words. Indexing starts at zero, and only
reads before reaching a terminal state count.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), proof of Lemma 3.1.

Derived here by comparing the two-way read-only inputs on a common prefix. -/
theorem MultiTape.constant_of_below_threshold (M : MultiTape) {T : ℕ → ℝ≥0} {n₀ : ℕ}
    (h : M.RunsInTime T) (hT : (T n₀ : ℝ) < (n₀ : ℝ) + 1) :
    (∀ w n, M.evalSteps w n = none →
      (M.run w n).inputPos < n₀ ∨ (w.length : ℤ) ≤ (M.run w n).inputPos) ∧
      ∃ C : ℕ, M.RunsInTime (fun _ => C) := by
  have hh := below_threshold M.evalSteps (fun w n => (M.run w n).inputPos) (multi_pos_le M)
    (multi_persists M) (fun u v n hn => congrArg verdict (multi_prefix M u v n hn).1) hT h
  refine ⟨hh.1, ?_⟩
  obtain ⟨C, hC⟩ := hh.2
  refine ⟨C, fun w => ?_⟩
  obtain ⟨s, b, hs, hb⟩ := hC w
  refine ⟨s, b, ?_, hb⟩
  change (s : ℝ) ≤ ((C : ℝ≥0) : ℝ)
  exact_mod_cast hs

end Cslib.Turing.TimeVerification
