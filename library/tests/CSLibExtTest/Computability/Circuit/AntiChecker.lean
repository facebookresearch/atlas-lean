/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.AntiChecker

/-! Tests for the support and size bound of an anti-checker. -/

namespace Cslib.CircuitComplexityWanted

open Cslib.Circuits

-- One gate suffices to agree at a single input, even when there are no input wires.
example {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ¬ IsAntiChecker f 1 {x} := by
  let c : Circuit Boolean.signature n 1 :=
    ⟨.gate .empty ⟨.const (f x), Fin.elim0⟩, fun _ => .gate 0⟩
  intro h
  obtain ⟨y, hy, hne⟩ := isAntiChecker_iff.mp h c le_rfl
  rw [Set.mem_singleton_iff.mp hy] at hne
  exact hne rfl

-- On an empty support even a zero-gate projection has no counterexample.
example (f : BooleanFunction 1) (s : ℕ+) : ¬ IsAntiChecker f s ∅ := by
  intro h
  obtain ⟨x, hx, _⟩ := isAntiChecker_iff.mp h (Circuit.id _ 1) (Nat.zero_le _)
  exact Set.notMem_empty x hx

-- Counterexamples still work after adding inputs to the support.
example {n : ℕ} {f : BooleanFunction n} {s : ℕ+} {Y Z : Set (BitString n)}
    (h : IsAntiChecker f s Y) (hYZ : Y ⊆ Z) : IsAntiChecker f s Z := by
  refine isAntiChecker_iff.mpr fun c hc => ?_
  obtain ⟨x, hx, hne⟩ := isAntiChecker_iff.mp h c hc
  exact ⟨x, hYZ hx, hne⟩

-- The labels on an anti-checker certify a strict lower bound on unrestricted complexity.
example {n : ℕ} {f : BooleanFunction n} {s : ℕ+} {Y : Set (BitString n)}
    (h : IsAntiChecker f s Y) : (s : ℕ) < (circuitComplexity n).complexity f :=
  lt_of_lt_of_le h (complexityOn_le_complexity (I := Boolean.interpretation) (S := Y)
    (f := single f))

end Cslib.CircuitComplexityWanted
