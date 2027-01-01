/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.InfinitaryRationalTm2DecidableFunctional

/-! # Tests for the Büchi transducer functionality decider -/

namespace Cslib.Automata.BuchiTransducer

open ωSequence Filter Encodable Computability Turing

private abbrev Edge := ℕ × (List ℕ × List ℕ) × ℕ

private def loops (es : List Edge) : BuchiTransducer ℕ ℕ := ⟨0, [0], es⟩

private def single : BuchiTransducer ℕ ℕ := loops [(0, ([0], [7]), 0)]

private def double : BuchiTransducer ℕ ℕ :=
  loops [(0, ([0], [7]), 0), (0, ([0, 0], [8]), 0)]

private theorem constant_spelling (a k : ℕ) (hk : 0 < k) :
    (const (List.replicate k a)).Spells (const a) := by
  have htake (n : ℕ) : (const a).take n = List.replicate n a := by
    induction n with
    | zero => rfl
    | succ n ih => simp [take_succ', ih, List.replicate_add]
  have hflat (n : ℕ) : ((const (List.replicate k a)).take n).flatten =
      List.replicate (n * k) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [take_succ', List.flatten_append, ih, Nat.succ_mul, List.replicate_add]
      simp
  refine ⟨fun n => by simp [hflat, htake], fun n => ⟨n, ?_⟩⟩
  simpa [hflat] using Nat.mul_le_mul_left n hk

private theorem realizes_loop {es : List Edge} {k l a b : ℕ}
    (h : (0, (List.replicate k a, List.replicate l b), 0) ∈ es)
    (hk : 0 < k) (hl : 0 < l) : (loops es).Realizes (const a) (const b) := by
  let q : ↥(loops es).states := ⟨0, by simp [BuchiTable.states, loops]⟩
  exact ⟨const (List.replicate k a, List.replicate l b),
    ⟨const q, ⟨rfl, fun _ => h⟩, Frequently.of_forall fun _ => by
      show 0 ∈ (loops es).finalStates
      simp [loops]⟩,
    constant_spelling a k hk, constant_spelling b l hl⟩

example : single.Realizes (const 0) (const 7) :=
  realizes_loop (k := 1) (l := 1) (by decide) (by decide) (by decide)

private theorem single_functional : single.Functional := by
  have fixed {x y : ωSequence ℕ} (h : single.Realizes x y) : y = const 7 := by
    obtain ⟨ls, ⟨qs, hr, _⟩, _, hy⟩ := h
    have hlabel : ls = const ([0], [7]) := by
      apply ωSequence.ext
      intro n
      have he : ((qs n).val, ls n, (qs (n + 1)).val) ∈ single.edges := hr.trans n
      have he' := List.mem_singleton.mp he
      exact congrArg (fun e : Edge => e.2.1) he'
    subst ls
    exact hy.eq_of_spells (constant_spelling 7 1 (by decide))
  intro x y z h₁ h₂
  exact (fixed h₁).trans (fixed h₂).symm

private theorem double_not_functional : ¬ double.Functional := by
  intro h
  have h₁ : double.Realizes (const 0) (const 7) :=
    realizes_loop (k := 1) (l := 1) (by decide) (by decide) (by decide)
  have h₂ : double.Realizes (const 0) (const 8) :=
    realizes_loop (k := 2) (l := 1) (by decide) (by decide) (by decide)
  have he : (7 : ℕ) = 8 := congrArg (fun w : ωSequence ℕ => w 0) (h h₁ h₂)
  omega

example : ∃ f : ℕ → ℕ, Nonempty (TM2Computable encodeNat encodeNat f) ∧
    f (encode single) = 1 ∧ f (encode double) ≠ 1 := by
  obtain ⟨f, hf, h⟩ := tm2Decidable_functional
  exact ⟨f, hf, (h single).mpr single_functional, fun he =>
    double_not_functional ((h double).mp he)⟩

end Cslib.Automata.BuchiTransducer
