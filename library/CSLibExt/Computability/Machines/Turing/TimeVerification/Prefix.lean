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

/-- One application of `step` depends only on the control data `key` and on the symbol under the
input head. Any two configurations sharing both step to configurations with equal control data,
and there is one input-head move `d` (left, right or stay) such that the position of the first
changes by the offset of `d`, and input tapes that agree strictly left of a cutoff counted from
their heads agree, after the step, strictly left of that cutoff minus the offset of `d`. -/
private def LocalStep {C K Γ : Type} (step : C → C) (key : C → K) (pos : C → ℤ)
    (tape : C → BiTape Γ) : Prop :=
  ∀ x y, key x = key y → (tape x).head = (tape y).head →
    key (step x) = key (step y) ∧ ∃ d, pos (step x) = pos x + BiTape.optionMoveOffset d ∧
      ∀ cutoff, AgreeBelow (tape x) (tape y) cutoff →
        AgreeBelow (tape (step x)) (tape (step y)) (cutoff - BiTape.optionMoveOffset d)

private theorem LocalStep.pos_le {C K Γ : Type} {step : C → C} {key : C → K} {pos : C → ℤ}
    {tape : C → BiTape Γ} (h : LocalStep step key pos tape) {c : C} (hc : pos c = 0) (n : ℕ) :
    pos ((step^[n]) c) ≤ (n : ℤ) := by
  induction n with
  | zero => exact hc.le
  | succ n ih =>
    obtain ⟨-, d, hd, -⟩ := h ((step^[n]) c) _ rfl rfl
    have hb := (BiTape.optionMoveOffset_bound d).2
    rw [Function.iterate_succ_apply', hd]
    omega

/-- Let `step` be local, let `x` and `y` have equal control data, let the input head of `x` be at
position zero, and let the input tapes of `x` and `y` agree strictly left of a natural number `L`.
After `n ≤ L` steps from each, the control data are equal, and the input tapes agree strictly left
of the cutoff `L - p` counted from their heads, where `p` is the position then reached from `x`. -/
private theorem LocalStep.iterate {C K Γ : Type} {step : C → C} {key : C → K} {pos : C → ℤ}
    {tape : C → BiTape Γ} (h : LocalStep step key pos tape) {x y : C} {L : ℕ}
    (hk : key x = key y) (hx : pos x = 0) (ha : AgreeBelow (tape x) (tape y) L) {n : ℕ}
    (hn : n ≤ L) :
    key ((step^[n]) x) = key ((step^[n]) y) ∧
      AgreeBelow (tape ((step^[n]) x)) (tape ((step^[n]) y)) (L - pos ((step^[n]) x)) := by
  induction n with
  | zero => exact ⟨hk, by simpa [hx] using ha⟩
  | succ n ih =>
    obtain ⟨hk, ha⟩ := ih (by omega)
    have hpos := h.pos_le hx n
    obtain ⟨hk', d, hd, hm⟩ := h _ _ hk (ha.head (by omega))
    simp only [Function.iterate_succ_apply', hd, sub_add_eq_sub_sub]
    exact ⟨hk', hm _ ha⟩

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

/-- Let `step` be local, and let `init w` be a start configuration for each word `w`, with the
input head at position zero. Suppose that `init (u ++ v)` and `init u` always have equal control
data and input tapes agreeing strictly left of `|u|`, that `result` reads an outcome (if any) from
the control data, and that `step` fixes every configuration with an outcome. If `T` takes
nonnegative real values, every word `w` reaches an outcome after some number of steps at most
`T |w|`, and `T n₀ < n₀ + 1`, then at every time without an outcome the input head on `w` is at a
position less than `n₀` or at least `|w|`, and one natural number bounds, for every word, some
number of steps reaching an outcome. -/
private theorem below_threshold {I C K Γ : Type} {init : List I → C} {step : C → C}
    {key : C → K} {pos : C → ℤ} {tape : C → BiTape Γ} (result : K → Option Bool)
    (hlocal : LocalStep step key pos tape) (hpos : ∀ w, pos (init w) = 0)
    (hkey : ∀ u v, key (init (u ++ v)) = key (init u))
    (htape : ∀ u v, AgreeBelow (tape (init (u ++ v))) (tape (init u)) u.length)
    (fixed : ∀ c b, result (key c) = some b → step c = c)
    {T : ℕ → ℝ≥0} {n₀ : ℕ} (hT : (T n₀ : ℝ) < (n₀ : ℝ) + 1)
    (h : ∀ w, ∃ (s : ℕ) (b : Bool),
      (s : ℝ) ≤ T w.length ∧ result (key ((step^[s]) (init w))) = some b) :
    (∀ w n, result (key ((step^[n]) (init w))) = none →
      pos ((step^[n]) (init w)) < n₀ ∨ (w.length : ℤ) ≤ pos ((step^[n]) (init w))) ∧
      ∃ C : ℕ, ∀ w, ∃ (s : ℕ) (b : Bool),
        (s : ℝ) ≤ ((C : ℝ≥0) : ℝ) ∧ result (key ((step^[s]) (init w))) = some b := by
  have stable (w : List I) {s n : ℕ} {b : Bool} (hle : s ≤ n) :=
    persists step (result ∘ key) fixed (init w) (b := b) hle
  have hlong (w : List I) (hw : n₀ ≤ w.length) :
      ∃ b, result (key ((step^[n₀]) (init w))) = some b := by
    let u := w.take n₀
    let v := w.drop n₀
    have hu : u.length = n₀ := by simp [u, Nat.min_eq_left hw]
    obtain ⟨s, b, hs, he⟩ := h u
    rw [hu] at hs
    have hn : s ≤ n₀ := by
      have hlt : (s : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by simpa using hs.trans_lt hT
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    have hv : u ++ v = w := List.take_append_drop n₀ w
    have hk := (hlocal.iterate (hkey u v) (hpos _) (htape u v) hu.ge).1
    exact ⟨b, (congrArg result (hv ▸ hk)).trans (stable u hn he)⟩
  refine ⟨?_, ?_⟩
  · intro w n he
    by_cases hw : n₀ ≤ w.length
    · obtain ⟨b, hb⟩ := hlong w hw
      have hn : n < n₀ := by
        by_contra hn
        exact (by simp : (none : Option Bool) ≠ some b)
          (he.symm.trans (stable w (by omega) hb))
      exact .inl (lt_of_le_of_lt (hlocal.pos_le (hpos w) n) (by exact_mod_cast hn))
    · omega
  · let C := max n₀ ((Finset.range (n₀ + 1)).sup fun k => ⌊(T k : ℝ)⌋₊)
    refine ⟨C, fun w => ?_⟩
    by_cases hw : n₀ ≤ w.length
    · obtain ⟨b, hb⟩ := hlong w hw
      exact ⟨n₀, b, by exact_mod_cast le_max_left _ _, hb⟩
    · obtain ⟨s, b, hs, he⟩ := h w
      have hfloor := (Nat.le_floor_iff (NNReal.coe_nonneg _)).2 hs
      have hm : w.length ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup (f := fun k => ⌊(T k : ℝ)⌋₊) hm
      exact ⟨s, b, by exact_mod_cast hfloor.trans (hle.trans (le_max_right _ _)), he⟩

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
  refine below_threshold (init := M.init) (step := M.step) (key := fun c => c.1.state)
    (pos := fun c => c.2) (tape := fun c => c.1.tape) verdict (fun x y hs hh => ?_)
    (fun _ => rfl) (fun _ _ => rfl) (fun u v => ?_) (fun c b hb => ?_) hT h
  · dsimp only at hs hh
    cases hx : x.1.state with
    | inr b =>
      simp only [OneTape.step, hx, hs.symm.trans hx]
      exact ⟨trivial, none, (add_zero _).symm, fun _ ha => by
        simpa [BiTape.optionMoveOffset] using ha⟩
    | inl q =>
      simp only [OneTape.step, hx, hs.symm.trans hx, hh]
      exact ⟨trivial, _, rfl, fun _ ha => ha.writeMove _ _⟩
  · simpa [OneTape.init, Cslib.Computability.Turing.SingleTape.Cfg.mk₁] using
      agree_init (u.map M.signature.letter) (v.map M.signature.letter)
  · cases hs : c.1.state <;> simp_all [OneTape.step, verdict]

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
  refine below_threshold (init := M.init) (step := M.step) (key := fun c => (c.state, c.work))
    (pos := fun c => c.inputPos) (tape := fun c => c.input) (verdict ·.1) (fun x y hk hh => ?_)
    (fun _ => rfl) (fun _ _ => rfl) (fun u v => ?_) (fun c b hb => ?_) hT h
  · obtain ⟨hs, hw⟩ := Prod.mk.inj hk
    dsimp only at hh
    cases hx : x.state with
    | inr b =>
      simp only [MultiTape.step, hx, hs.symm.trans hx, hw]
      exact ⟨trivial, none, (add_zero _).symm, fun _ ha => by
        simpa [BiTape.optionMoveOffset] using ha⟩
    | inl q =>
      simp only [MultiTape.step, hx, hs.symm.trans hx, hh, hw]
      exact ⟨trivial, _, rfl, fun _ ha => ha.move _⟩
  · simpa [MultiTape.init] using
      agree_init (u.map M.signature.letter) (v.map M.signature.letter)
  · cases hs : c.state <;> simp_all [MultiTape.step, verdict]

end Cslib.Turing.TimeVerification
