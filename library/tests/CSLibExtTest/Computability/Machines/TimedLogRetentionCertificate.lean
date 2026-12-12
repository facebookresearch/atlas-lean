/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TimedLogRetentionCertificate
public meta import CSLibExt.Computability.Machines.TimedLogRetentionCertificate

open RetainHead
example : Fits (fun i : Fin 2 => (i.val:Int)) (fun i => (i.val:Int)) {0,1} := by
  intro i _ j _ h; dsimp only; rw [abs_of_nonpos (by omega)]; omega
