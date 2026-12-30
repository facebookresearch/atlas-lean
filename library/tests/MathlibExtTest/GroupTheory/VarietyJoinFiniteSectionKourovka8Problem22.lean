/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22
import MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22.Evaluation

namespace GroupLawSeparation

-- The identity substitution gives a nonzero finite reading of the reference word.
example : ∃ (J : Subgroup (FreeGroup ℕ)) (_ : J.FiniteIndex) (g : J →* Lift pairForm),
    Reads g W 1 ∧ W ∉ g.ker.map J.subtype := by
  obtain ⟨_, _, J, _, g, _, hJ, hc, he⟩ := exists_readings
  have e := (he (MonoidHom.id _)).1
  rw [hc, MonoidHom.id_apply] at e
  refine ⟨J, hJ, g, e, ?_⟩
  obtain ⟨x, hx, hg⟩ := e
  rintro ⟨y, hy, heq⟩
  have h : y = x := Subtype.ext (heq.trans hx.symm)
  exact one_ne_zero (congrArg Lift.z (hg.symm.trans (h ▸ (show g y = 1 from hy))))

-- The periodic selector must discard even shifts.
example {l : K →ₗ[F] F} {a : A} (ha : Repeats l a) (hz : total l a = 0) :
    selected l (H 10 a) = selected l (H 2 a) := by
  have h := selected_prime ha hz 2 (show Nat.Prime 5 by decide) (show Odd 5 from ⟨2, rfl⟩)
  have e : l (shift 6 a).1 = l (shift 2 a).1 := ha 2
  norm_num [H, e, add_twice] at h
  exact CharTwo.add_eq_zero.mp h

end GroupLawSeparation

namespace MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22Wanted

example : ¬ finiteGroupInJoinIsSectionOfProduct := finiteGroupInJoinIsSectionOfProduct_refuted

end MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22Wanted
