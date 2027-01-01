/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.IndexedShatteringWitnesses
public meta import MathlibExt.Complexity.IndexedShatteringWitnesses

open IndexedShattering
open Cslib.MachineLearning.PACLearning (SetShatters)
example (k : Nat) : ∃ S : Finset (Fin k), S.card = k ∧
    SetShatters (Set.range (fun (f : Fin k → Bool) j => f j)) (S : Set (Fin k)) := by
  apply (witnesses (I := Fin k → Bool) _ k).2; exact ⟨Function.Embedding.refl _,fun m => ⟨m,fun _ => rfl⟩⟩
example (C : Fin 3 → Fin 2 → Bool) : ¬∃ S : Finset (Fin 2), S.card=2 ∧
    SetShatters (Set.range C) (S : Set (Fin 2)) := by
  intro h; obtain ⟨p,ok⟩ := (witnesses C 2).1 h; have e := row_bound C p ok; exact (by decide : ¬4 ≤ 3) e
