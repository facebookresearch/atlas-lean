/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Memory overhead in the RUM model

`Cslib.StorageEngines.RUM.memoryOverhead b s` is the memory overhead (space amplification) of an
access method in the Read-Update-Memory (RUM) model: the total space `s` it occupies, base data
and auxiliary data together, divided by the space `b` of the base data alone.
-/

public section

namespace Cslib.StorageEngines.RUM

/-- **Memory overhead in the RUM model.** For the space $b$ occupied by the base data alone and the
total space $s$ occupied by the base data together with any auxiliary data an access method stores,
both measured in the same unit, the memory overhead (space amplification) is the ratio
$\mathrm{MO} = s / b$. For $b = 0$ the value is $0$, by the convention that division by zero gives
zero.

Source: introduced here, for all real $b$ and $s$, of the memory overhead on the repository page
`rum-memory-overhead.md` in
`graph/roadmap/ComputerScience/computer-systems/storage-engines-and-amplification/`, which is
defined there for an access method on a single storage medium, with $s \ge 0$ and $b > 0$ and no
ratio for $b = 0$; the page credits M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica,
S. Idreos, A. Ailamaki and M. Callaghan, *Designing Access Methods: The RUM Conjecture*, EDBT 2016
(§2, PDF p. 2) (not read; unverified). -/
noncomputable def memoryOverhead (b s : ℝ) : ℝ := s / b

end Cslib.StorageEngines.RUM
