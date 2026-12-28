/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CommutatorOnCentralQuotient
import Mathlib.GroupTheory.Perm.Basic

namespace MathlibExt.GroupTheory

open BasicCommutatorEqualityKourovka11Problem20Wanted (kcomm)

-- Both representatives can change at once.
example {G : Type*} [Group G] (x y : G) (z w : Subgroup.center G) :
    kcomm (x * z) (y * w) = kcomm x y := by
  obtain ⟨f, hf⟩ := exists_kcomm_quotient_center G
  rw [← hf, ← hf, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff _).mpr z.property, (QuotientGroup.eq_one_iff _).mpr w.property,
    mul_one, mul_one]

-- A three-cycle and a transposition distinguish the two commutator conventions.
private abbrev S₃ := Equiv.Perm (Fin 3)
private def cycle : S₃ := Equiv.swap 0 1 * Equiv.swap 1 2
private def swap : S₃ := Equiv.swap 0 1

open scoped commutatorElement in
example :
    ((exists_kcomm_quotient_center S₃).choose (QuotientGroup.mk cycle, QuotientGroup.mk swap) : S₃)
      0 = 1 ∧ ⁅cycle, swap⁆ 0 = 2 := by
  rw [(exists_kcomm_quotient_center S₃).choose_spec]
  decide

end MathlibExt.GroupTheory
