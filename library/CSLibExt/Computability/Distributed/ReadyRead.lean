/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.OverwriteNewestRegister
public import CSLibExt.Foundations.Semantics.Peripheral.SampleReadyProtocol

/-!
# Ready checks on a numbered overwrite-newest register

The sample-ready protocol allows arbitrary publication tags. To interpret a tag as an ordinal,
we use the register history obtained by erasing polls, deliveries and retries. Matching this
projection with `run` numbers publications from one without counting reads by any reader.
-/

public section

namespace Cslib.Distributed.OverwriteNewestRegister

open Cslib.Semantics.Peripheral.OverwriteSampleRegister (Slot)
open Cslib.Semantics.Peripheral.SampleReadyProtocol

/-- **A ready check followed by an optional read never delivers an empty sample.** Start with
an idle driver and an empty register. The driver polls without changing the slot and reads
atomically only after a positive poll. Publications and other readers' destructive reads may
interleave arbitrarily. Suppose the register events of the finite trace are those of `run ops`,
so that publication numbers start at one and increase by one per publication. Each delivery
`(n, v)` then comes from the driver's last read, which returned `some (n, v)` rather than an
empty result. Only environment steps intervene between this read and delivery, and `v` is the
value of the `n`-th publication in `ops`.

Source: ATLAS roadmap, Sampled registers and polling drivers, *A ready check followed by an
optional read never delivers an empty sample* (first paragraph). -/
theorem ready_read_correct {α : Type*} (ops : List (Operation α)) (events : List (DriverLabel α))
    (x : Phase α × Slot α) (h : (driverLTS α).MTr (.idle, none) events x)
    (hrun : events.filterMap registerLabel? = (run ops).1) (i n : ℕ) (v : α)
    (hi : events[i]? = some (.deliver n v)) :
    (∃ j, j < i ∧ events[j]? = some (.read (some (n, v))) ∧
      ∀ k, j < k → k < i → ∃ μ, events[k]? = some (.env μ)) ∧
    0 < n ∧ (publications ops)[n - 1]? = some v := by
  obtain ⟨j, hj, hread, henv⟩ := exists_read_some_of_deliver events x h i n v hi
  refine ⟨⟨j, hj, hread, henv⟩, (trace_correct ops).1 n v ?_⟩
  rw [← hrun]
  exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hread, rfl⟩

end Cslib.Distributed.OverwriteNewestRegister
