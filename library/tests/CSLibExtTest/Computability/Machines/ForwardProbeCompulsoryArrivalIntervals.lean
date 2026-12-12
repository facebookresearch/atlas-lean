/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ForwardProbeCompulsoryArrivalIntervals
public meta import CSLibExt.Computability.Machines.ForwardProbeCompulsoryArrivalIntervals

open ParkingDeps
example : Parks (id : Fin 3 → Fin 3) (fun i => i.val) := by
  exact ⟨Fin.val_injective,fun i => ⟨⟨le_rfl,le_rfl⟩,fun _ h => h.1⟩⟩
