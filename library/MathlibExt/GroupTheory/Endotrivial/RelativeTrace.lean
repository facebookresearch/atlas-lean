/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.PairTrace
import MathlibExt.GroupTheory.Endotrivial.NormRestriction

/-!
# Detecting norms on a subgroup

For a finite group acting on a finite set, we test an invariant matrix over
a field on pairs of points. Vanishing on pairs fixed by a common nonidentity
element of a subgroup of invertible index suffices for the linear map to be
in the image of the conjugation norm.
-/

@[expose] public section

namespace Endotrivial

/-- Let `S` and `H` be subgroups of a group acting on a finite set, with `H` finite
and `[H : S ∩ H]` nonzero in the field. An `H`-invariant matrix vanishing on each
block fixed by a nontrivial subgroup of `S` acts by an endomorphism in the
image of the conjugation norm for `H`, by `norm_of_restriction`. -/
theorem relative_norm {G X k : Type} [Group G] [MulAction G X] [Field k] [Fintype X]
    {S H : Subgroup G} [Fintype H] (hi : (S.relIndex H : k) ≠ 0)
    (A : Matrix X X k) (ha : Invariant H A)
    (hf : ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
      j ∈ MulAction.fixedPoints D X → A i j = 0) :
    A.mulVecLin ∈ LinearMap.range ((translate k H X k).linHom (translate k H X k)).norm := by
  classical
  let R := S.subgroupOf H
  apply norm_of_restriction _ R hi
  · intro g
    apply LinearMap.ext
    intro f
    rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ha.commutes, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hr : Invariant R A := fun g => ha g.val
  apply hr.norm
  intro g hg i j fi fj
  let a := g.val.val
  have hn : a ≠ 1 := fun h => hg (Subtype.ext (Subtype.ext h))
  have fix (x : X) (fx : g • x = x) : x ∈ MulAction.fixedPoints (Subgroup.zpowers a) X := by
    have h : Subgroup.zpowers a ≤ MulAction.stabilizer G x := Subgroup.zpowers_le.mpr fx
    exact fun d => h d.2
  exact hf _ (Subgroup.zpowers_le.mpr g.2) (Subgroup.zpowers_ne_bot.mpr hn) i j
    (fix i fi) (fix j fj)

end Endotrivial
