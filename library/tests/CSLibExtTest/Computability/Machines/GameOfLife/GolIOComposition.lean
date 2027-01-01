/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Computability.Machines.GameOfLife.IOComposition

open Cslib.Computability.GameOfLife

/-- An arbitrary independent family, with matched global ports, has ordinary GoL endpoints. -/
example {ι : Type*} {c : ι → Modifiers} {s : ι → State}
    (hd : ∀ n i j, i ≠ j → Disjoint (c i n).area (c j n).area)
    (hw : ∀ n i, (c i n).WellFormed) (hr : ∀ i, Run (c i) (s i))
    (hc : ∀ n, (Modifier.iUnion (fun i => c i n)).CanClear) (k : ℕ) :
    ioSteps k (fun n => (Modifier.iUnion (fun i => c i n)).clear) 0
      (⋃ i, s i) (step^[k] (⋃ i, s i)) := by
  obtain ⟨t, ht⟩ := ((Run.iUnion hd hw hr).clear hc) k
  have he : t = step^[k] (⋃ i, s i) := ioSteps_clear_eq_iterate k ht
  simpa only [he] using ht

#print axioms Modifier.wellFormed_iUnion
#print axioms ioStep_iUnion
#print axioms ioSteps_iUnion
#print axioms Run.iUnion
