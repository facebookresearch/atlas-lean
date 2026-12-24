/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaWordRollbackTagCapacity
public meta import CSLibExt.Computability.Automata.DfaWordRollbackTagCapacity

open RunBackup
private def reset : DFA Unit Bool := ⟨fun _ _ => false,true,Set.univ⟩
example (tag : ↥(Finset.univ : Finset Bool) → Fin 1) : ¬Safe reset [()] Finset.univ tag := by
  intro h; have e := h ⟨true,by simp⟩ ⟨false,by simp⟩ rfl (Subsingleton.elim ..); cases e
example : Safe reset [] (Finset.univ : Finset Bool) (fun _ => (0 : Fin 1)) := by
  intro x y e _; exact Subtype.ext e
