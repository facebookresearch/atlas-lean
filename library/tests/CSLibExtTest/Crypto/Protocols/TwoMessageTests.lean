/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.TwoMessage
import Mathlib.Data.ZMod.Defs

/-!
# Tests for two-message protocols and input-private evaluation

* `sendKey`: the protocol in which the sender sends its key is an input-private evaluation of
  every keyed function (`sendKey_isInputPrivateEvaluation`). This pins down that
  `IsInputPrivateEvaluation` asks nothing about what the receiver learns about the key, and
  nothing of the function.
* `echo`: correctness is asked only for the coins in the support of their distribution. The
  protocol satisfies the predicate when its coin is always `true` and not when it is uniform.
-/

namespace CSLibExtTest.Crypto.Protocols.TwoMessage

open Cslib.Crypto.Protocols

/-! ### The sender sends its key -/

/-- The receiver sends nothing, the sender returns its key `k`, and the receiver outputs
`F k x`. -/
noncomputable def sendKey {K X Y : Type*} (F : K → X → Y) :
    TwoMessageProtocol K X Y Unit Unit K where
  coins := PMF.pure ()
  request _ _ := ()
  reply k _ := k
  output x _ k := F k x

/-- Sending the key is an input-private evaluation of every keyed function. -/
theorem sendKey_isInputPrivateEvaluation {K X Y : Type*} (F : K → X → Y) :
    (sendKey F).IsInputPrivateEvaluation F where
  correct _ _ _ _ := rfl
  inputPrivate _ _ := rfl

/-! ### Correctness looks only at the coins in the support -/

/-- The receiver's message carries nothing, the sender returns its key, and the receiver outputs
the answer when its coin is `true` and `0` otherwise. -/
def echo (coins : PMF Bool) : TwoMessageProtocol (ZMod 5) Bool (ZMod 5) Bool Unit (ZMod 5) where
  coins := coins
  request _ _ := ()
  reply k _ := k
  output _ r n := if r then n else 0

-- With the coin always `true`, it is an input-private evaluation of `(k, x) ↦ k`.
example : (echo (PMF.pure true)).IsInputPrivateEvaluation (fun k _ => k) where
  correct _ _ r hr := by
    simp only [echo, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  inputPrivate _ _ := rfl

-- With a uniform coin it is not, since the coin `false` is in the support.
example :
    ¬ (echo (Cslib.Probability.PMF.uniformOfFintype Bool)).IsInputPrivateEvaluation
      (fun k _ => k) := by
  intro h
  have := h.correct true 1 false
    (by simp [echo, PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply])
  revert this
  decide

end CSLibExtTest.Crypto.Protocols.TwoMessage
