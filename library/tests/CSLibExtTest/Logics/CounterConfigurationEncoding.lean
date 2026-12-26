/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.CounterConfigurationEncoding
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the trace encoding of counter configurations

Any two tuples are encoded by a trace, which is then a valid pair of encoded configurations, and
adding every instruction label at every positive position of that trace keeps the encoding. A
projection encodes at most one tuple, and a projection with countdown markers at both 0 and 1
cannot encode a tuple. The ordinary configuration drops the countdown.
-/

namespace CSLibExtTest.Logics.CounterConfigurationEncoding

open Cslib.Temporal.CounterConfigurationEncoding

variable {n : ℕ}

/-- The trace whose projection `r` has the instruction label of `cfg r` at position zero only,
each counter marker at the position of its counter value, and the countdown marker at the
countdown. -/
private def encoding (cfg : Fin 2 → Configuration n) (k : ℕ) : Set (Fin 2 × Atom n) :=
  {p | match p.2 with
    | .label i => k = 0 ∧ i = (cfg p.1).label
    | .counter x => k = (cfg p.1).counter x
    | .countdown => k = (cfg p.1).countdown}

/-- The projection `r` of `encoding cfg` encodes `cfg r`. -/
private theorem encodes_encoding (cfg : Fin 2 → Configuration n) (r : Fin 2) :
    Encodes (encoding cfg) r (cfg r) :=
  ⟨fun _ => by simp [projection, encoding], fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- So `encoding cfg` is a valid pair of encoded configurations. -/
example (cfg : Fin 2 → Configuration n) : IsValidPair (encoding cfg) :=
  fun r => ⟨cfg r, encodes_encoding cfg r⟩

/-- Adding every instruction label at every positive position of `encoding cfg` keeps the
encoding of `cfg r`. -/
example (cfg : Fin 2 → Configuration n) (r : Fin 2) :
    Encodes (fun k => {p | p ∈ encoding cfg k ∨ 0 < k ∧ ∃ i, p.2 = Atom.label i}) r (cfg r) := by
  refine ⟨fun i => ?_, fun x k => ?_, fun k => ?_⟩ <;> simp [projection, encoding]

/-- A projection encodes at most one tuple. -/
example (w : ℕ → Set (Fin 2 × Atom n)) (r : Fin 2) (c c' : Configuration n)
    (h : Encodes w r c) (h' : Encodes w r c') : c = c' := by
  obtain ⟨hl, hc, ht⟩ := h
  obtain ⟨hl', hc', ht'⟩ := h'
  have hlabel : c.label = c'.label := (hl' _).1 ((hl _).2 rfl)
  have hcounter : c.counter = c'.counter := funext fun x => (hc' x _).1 ((hc x _).2 rfl)
  have hcountdown : c.countdown = c'.countdown := (ht' _).1 ((ht _).2 rfl)
  cases c
  cases c'
  simp only at hlabel hcounter hcountdown
  subst hlabel hcounter hcountdown
  rfl

/-- A projection with countdown markers at both 0 and 1 cannot encode a tuple. -/
example (w : ℕ → Set (Fin 2 × Atom n)) (r : Fin 2) (c : Configuration n)
    (h0 : (r, Atom.countdown) ∈ w 0) (h1 : (r, Atom.countdown) ∈ w 1) : ¬ Encodes w r c := by
  rintro ⟨-, -, ht⟩
  have h0' := (ht 0).1 h0
  have h1' := (ht 1).1 h1
  omega

/-- The ordinary configuration of `(ℓ₁, 3, 5, 7)` is `(ℓ₁, 3, 5)`. -/
example : (⟨0, ![3, 5], 7⟩ : Configuration 2).ordinary = (0, 3, 5) :=
  rfl

end CSLibExtTest.Logics.CounterConfigurationEncoding
