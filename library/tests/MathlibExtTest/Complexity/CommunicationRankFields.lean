/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CommunicationRankFields

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

-- The real rank bounds the binary rank also for rectangular, rather than just square, matrices.
example (f : Fin 2 → Fin 3 → Bool) : (commMatrix (ZMod 2) f).rank ≤ (commMatrix ℚ f).rank :=
  (communication_rank_fields f).2.trans_eq (communication_rank_fields f).1.symm
