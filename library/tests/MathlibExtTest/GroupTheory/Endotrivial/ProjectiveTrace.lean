/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ProjectiveTrace

namespace Endotrivial

-- In modular characteristic the trivial line cannot have a norm identity.
example {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) = 0) :
    ¬ CategoryTheory.Projective (Rep.trivial k G k) := by
  intro h
  obtain ⟨T, ht⟩ := (projective_iff _).mp h
  have e := LinearMap.congr_fun ht (1 : k)
  change (Representation.norm ((Representation.trivial k G k).linHom
    (Representation.trivial k G k)) T) 1 = (1 : k) at e
  simp [Representation.norm, LinearMap.sum_apply, Representation.linHom_apply,
    nsmul_eq_mul, hc] at e

-- Restrict to one coordinate of the permutation representation.
example {k G X : Type} [Field k] [Group G] [MulAction G X] (f : X → k) (x : X) (g : G) :
    translate k G X k g f (g • x) = f x := by
  change f (g⁻¹ • g • x) = f x
  rw [inv_smul_smul]

end Endotrivial
