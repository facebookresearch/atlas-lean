/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.WaivedPeakIntervalAuditRedundancy
public meta import CSLibExt.Computability.Machines.WaivedPeakIntervalAuditRedundancy

import Mathlib.Tactic
open PeakAudit Finset
open MathlibExt.InformationTheory.BlockShuffleHammingSpectrum (mismatch)
private def book : Nat → Finset Nat
  | 1 => {0,1}
  | 2 => {1,2}
  | _ => ∅
example : mismatch (book 1) (book 2)=2 := by decide
example : price 3 (fun j => j+1) book=12 := by decide

private def priced : Nat → Finset Nat
  | 1 => {0,1,2} | 2 => {1,2} | _ => ∅
example : price 3 (fun j => j+1) priced=11 ∧ mismatch (priced 0) (priced 1)=3 ∧
    mismatch (priced 1) (priced 2)=1 ∧ mismatch (priced 2) (priced 0)=2 := by decide
