/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReusedFlatSupportTest
import Mathlib.Tactic

/-! # A distinct-count test for reused flat supports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9 and flat sources, pp. 173–174; §7.3.1, multiple samples, pp. 225–227. Vadhan defines flat sources and analyzes products of independent sample laws. Here the hidden support itself is held fixed across draws, which can change the unconditional transcript law even though each coordinate is uniform. -/

open MathlibExt.Probability.ReusedFlatSupportTest Finset
namespace ReusedFlatSupportTestTest
-- For a hidden singleton among two labels, two draws are necessarily equal. The
-- specified all-false transcript has mass one half, twice its fresh-uniform mass.
example : shared 1 (fun _ : Fin 2 ↦ false)=1/2 := by
  have h := (distinguish (X := Bool) 1 2 (by decide) (by decide)).1 (fun _ ↦ false)
  have c : (univ.image (fun _ : Fin 2 ↦ false)).card=1 := by decide +kernel
  norm_num [c] at h; exact h
end ReusedFlatSupportTestTest
