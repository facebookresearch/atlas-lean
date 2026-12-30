/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinShellBoundsKlartag2007aWidthBound

/-!
# Tests for Klartag's first thin-shell bound

The width is finite in arbitrarily large dimensions.
-/

open MathlibExt.Probability.ThinShell
open scoped ENNReal

namespace MathlibExtTest.Probability.ThinShellBoundsKlartag2007aWidthBound

example (m : ℕ) : ∃ n : ℕ, m < n ∧ thinShellWidth n < ⊤ := by
  obtain ⟨C, _, N, _, h⟩ := klartag2007a_width_bound
  refine ⟨N + m + 1, by omega, ?_⟩
  exact (h _ (by omega)).trans_lt ENNReal.ofReal_lt_top

end MathlibExtTest.Probability.ThinShellBoundsKlartag2007aWidthBound
