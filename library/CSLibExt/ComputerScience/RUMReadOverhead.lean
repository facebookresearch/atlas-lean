/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Read overhead in the RUM model

`Cslib.StorageEngines.RUM.readOverhead q r _ _` is the read overhead (read amplification) of one
retrieval by an access method in the Read-Update-Memory (RUM) model: the total volume `r ≥ 0` that
the access method reads, divided by the size `q > 0` of the base data retrieved.
-/

public section

namespace Cslib.StorageEngines.RUM

/-- **Read overhead in the RUM model.** For one retrieval, with $q > 0$ the size of the base data
retrieved and $r \ge 0$ the total volume read by the access method, which counts all the base data
read, not just the part requested, and reads of auxiliary data such as index entries, both measured
in the same unit, the read overhead (read amplification) is the ratio $\mathrm{RO} = r / q$.

The formula does not use the arguments `_hq : 0 < q` and `_hr : 0 ≤ r`, which restrict the
definition to the page's domain because Lean's division is total.

Source: as defined on the repository page `rum-read-overhead.md` in
`graph/roadmap/ComputerScience/computer-systems/storage-engines-and-amplification/`, for one
retrieval on a single storage medium, which credits M. Athanassoulis, M. S. Kester, L. M. Maas,
R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, *Designing Access Methods: The RUM Conjecture*,
EDBT 2016 (§2, PDF p. 2) (not read; unverified). -/
noncomputable def readOverhead (q r : ℝ) (_hq : 0 < q) (_hr : 0 ≤ r) : ℝ := r / q

end Cslib.StorageEngines.RUM
