/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.ComputerScience.RUMReadOverhead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the read overhead of the RUM model -/

namespace Cslib.StorageEngines.RUM.ReadOverheadTests

open Cslib.StorageEngines.RUM

/- Reading five units to retrieve two units of base data gives the overhead `5 / 2`. -/
example : readOverhead 2 5 (by norm_num) (by norm_num) = 5 / 2 := by
  norm_num [readOverhead]

/- Reading exactly the requested data gives the overhead `1`. -/
example (q : ℝ) (hq : 0 < q) : readOverhead q q hq hq.le = 1 := by
  simp [readOverhead, hq.ne']

/- Reading at least the requested data makes the overhead at least `1`. -/
example (q r : ℝ) (hq : 0 < q) (hr : q ≤ r) : 1 ≤ readOverhead q r hq (hq.le.trans hr) := by
  rw [readOverhead, le_div_iff₀ hq]
  linarith

/- On the page's domain the overhead is nonnegative. -/
example (q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r) : 0 ≤ readOverhead q r hq hr :=
  div_nonneg hr hq.le

/- At the boundary of the domain, a retrieval that reads nothing has the overhead `0`. -/
example (q : ℝ) (hq : 0 < q) : readOverhead q 0 hq le_rfl = 0 := by
  simp [readOverhead]

end Cslib.StorageEngines.RUM.ReadOverheadTests
