/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PayoffAuditCertificate
import Mathlib.Tactic

open MathlibExt.GameTheory.PayoffAuditCertificate

example : Safe (fun _ : Unit => ()) (fun _ => 2) (fun _ => 4) (fun _ => 3)
    (fun _ => 0) (fun _ => 8) (fun _ => 1) false {()} := by
  intro x y hx _ _ q j; rw [q j (by simp)]; linarith [(hx ()).1]
