/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs

/-!
# Update overhead in the Read-Update-Memory model

`RUM.updateOverhead` compares volumes of data, not counts of write operations.
-/

@[expose] public section

namespace RUM

open scoped NNReal

/-- **Update overhead (write amplification).** For one logical change to the base data on
one storage medium, let `u` be its positive real size. In the same unit, let `w` be the
nonnegative real volume of all physical changes it causes, including writes to the base
data and to auxiliary structures such as indexes. The update overhead is `w / u`.
The domain excludes logical updates of size zero.

Source: M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and
M. Callaghan, *Designing Access Methods: The RUM Conjecture*, EDBT 2016 (§2, PDF p. 2,
opening paragraph and definition of UO; §4, PDF p. 4, opening discussion of the memory
hierarchy for the single-medium assumption). -/
noncomputable def updateOverhead (u : {x : ℝ // 0 < x}) (w : ℝ≥0) : ℝ :=
  (w : ℝ) / u.val

end RUM
