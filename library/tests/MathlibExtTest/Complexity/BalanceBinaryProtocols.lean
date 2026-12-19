/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalanceBinaryProtocols

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

-- A single leaf can already be balanced at depth zero.
example (b : Bool) : ∃ q : Protocol Unit Unit, q.eval = (Protocol.output b).eval ∧ q.depth = 0 := by
  obtain ⟨q,h,d⟩ := balanced_protocol (Protocol.output (X := Unit) (Y := Unit) b)
  simp [leaves] at d
  exact ⟨q,h,by exact_mod_cast d⟩
