/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Hoare.AsyncDisk

/-!
# Persistence properties of file systems

`persistenceProperty` classifies the conditions on execution histories and observable states
that hold after every permitted crash followed by recovery, in the asynchronous disk model of
`CSLibExt.Logics.Hoare.AsyncDisk`. A condition qualifies exactly when it holds for every history
and every disk that a permitted crash followed by recovery can reach from that history's disk.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Hoare.AsyncDisk

/-- A persistence property of a fixed file system and configuration is a condition on execution
histories and observable states that holds after every permitted crash followed by recovery.
The predicate `qualifies` classifies all candidate conditions by exactly this guarantee.
A history includes a chosen crash point, with disk state `before history`. The predicate
`allowed history` restricts the asynchronous disk model's legal crash outcomes for this file
system and configuration; `recovery` and `observe` specify recovery and observable states.
Conditions may depend on the history, for example to express persistence order. There is
one crash followed by recovery, with no additional crashes during recovery.

Source: This classifier is motivated by the persistence properties studied in T. S. Pillai,
V. Chidambaram, R. Alagappan, S. Al-Kiswany, A. C. Arpaci-Dusseau and R. H. Arpaci-Dusseau,
*All file systems are not created equal: on the complexity of crafting crash-consistent
applications*, OSDI 2014. -/
def persistenceProperty (size : ℕ) (Value History Observation : Type*)
    (before : History → Disk size Value)
    (allowed : History → Disk size Value → Prop)
    (recovery : Disk size Value → Disk size Value → Prop)
    (observe : Disk size Value → Observation) :
    { qualifies : (History → Observation → Prop) → Prop //
      ∀ (condition : History → Observation → Prop),
        qualifies condition ↔
          ∀ (history : History) (after : Disk size Value),
            (model size Value).crashThenRecover
              (fun crashed recovered => allowed history crashed ∧ recovery crashed recovered)
              (before history) after →
            condition history (observe after) } :=
  ⟨fun condition => ∀ (history : History) (after : Disk size Value),
      (model size Value).crashThenRecover
        (fun crashed recovered => allowed history crashed ∧ recovery crashed recovered)
        (before history) after →
      condition history (observe after),
    fun _ => Iff.rfl⟩

end Cslib.Hoare.AsyncDisk
