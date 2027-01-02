/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PartialTagEncryptThenMac

/-! # Regression tests for encrypt-then-MAC with an unauthenticated IV -/

namespace Cslib.Crypto.EncryptThenMacTests

open Cslib.Crypto.Framework Cslib.Crypto.EncryptThenMac

/- A toy keyed function and a deterministic MAC that tags a body with itself. -/
private def toyF (k x : ZMod 2) : ZMod 2 := k + x

private noncomputable def toyMac : MACScheme (ZMod 2) Unit (ZMod 2) :=
  detMac (PMF.pure ()) fun _ c => c

private theorem toyMac_correct : toyMac.Correct := by
  intro k _ m t ht
  simp [toyMac, detMac] at ht ⊢
  exact ht

/- The forger replaces the IV `r` by `r + 1`. -/
example : ctxtGame (partialTagScheme toyF toyMac)
    (ivSwapForger (0 : ZMod 2) (fun r => r + 1) (PMF.pure ())) = PMF.pure true :=
  ctxtGame_ivSwapForger toyF toyMac_correct 0 (fun r => by decide +revert) _

example : (ivSwapForger (T := ZMod 2) (0 : ZMod 2) (fun r : ZMod 2 => r + 1)
    (PMF.pure ())).QueryBounded 1 :=
  queryBounded_ivSwapForger _ _ _

end Cslib.Crypto.EncryptThenMacTests
