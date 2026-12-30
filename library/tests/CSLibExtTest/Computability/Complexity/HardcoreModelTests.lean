/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.HardcoreModel

/-!
# Tests for low-complexity models

These examples check the grid steps, the grid values and the signs used by the energy-increment
construction.
-/

namespace Cslib.Complexity.HardcoreModel.Tests

-- A step down stops at the lowest level.
example : (advance (M := 2) ⟨0, by decide⟩ true).val = 0 := by decide

-- A step up stops at the highest level.
example : (advance (M := 2) ⟨4, by decide⟩ false).val = 4 := by decide

-- Inner levels move by one in either direction.
example : (advance (M := 2) ⟨2, by decide⟩ true).val = 1 := by decide

example : (advance (M := 2) ⟨2, by decide⟩ false).val = 3 := by decide

-- The extreme levels stand for -1 and 1, the middle level for 0.
example : gridVal 2 ⟨0, by decide⟩ = -1 := by norm_num [gridVal]

example : gridVal 2 ⟨4, by decide⟩ = 1 := by norm_num [gridVal]

example : gridVal 2 ⟨2, by decide⟩ = 0 := by norm_num [gridVal]

-- True has sign -1 and false has sign 1.
example : bitSign true = -1 := by norm_num [bitSign]

example : bitSign false = 1 := by norm_num [bitSign]

private def bits : Fin 3 → Bool := ![true, true, false]

-- The sign of a parity of three bits is the product of their signs.
example : bitSign (decide ((Finset.univ.filter fun i => bits i).card % 2 = 1)) = 1 := by
  rw [bitSign_parity]
  simp [Fin.prod_univ_three, bits, bitSign]

-- The residual of the middle level against the target false is M.
example : residual (M := 3) false ⟨3, by decide⟩ = 3 := by norm_num [residual, bitSign]

end Cslib.Complexity.HardcoreModel.Tests
