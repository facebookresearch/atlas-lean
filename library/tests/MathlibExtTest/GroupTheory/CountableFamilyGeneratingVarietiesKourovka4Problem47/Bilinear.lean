/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Bilinear

namespace GroupLawSeparation

example (i j : Q) : act i⁻¹ (act i (basis j)) = basis j := by
  rw [act_act, inv_mul_cancel, act_one]

example (b : ℕ → F) (a c : A) :
    let v := basis 1 + basis (translate c)
    β b 1 v (act (translate a) v) + β b 1 (act (translate a) v) v = 0 := by
  intro v
  rw [translated_diag]
  simp [v, CharTwo.add_self_eq_zero]

example (b : ℕ → F) (a : A) (k : Q) :
    β b k (basis k) (act (translate a) (basis k)) +
      β b k (act (translate a) (basis k)) (basis k) = observe b a := by
  rw [translated_diag]
  simp

end GroupLawSeparation
