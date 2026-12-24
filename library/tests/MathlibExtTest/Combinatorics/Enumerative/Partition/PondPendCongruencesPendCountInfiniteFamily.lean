/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountInfiniteFamily

/-! # Tests for the infinite family of PEND congruences -/

open MetaMathlibExt

example (n : ℕ) : pendCount (27 * n + 19) ≡ 0 [MOD 3] :=
  pendCount_infinite_family 1 n (by decide)

example (n : ℕ) : pendCount (243 * n + 172) ≡ 0 [MOD 3] :=
  pendCount_infinite_family 2 n (by decide)
