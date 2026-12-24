/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Frobenius permutation actions

A Frobenius action of a group $G$ on a set $X$ is a transitive action on at least two points in
which every point stabilizer is nontrivial and no element other than the identity fixes two
distinct points. A point stabilizer is then a Frobenius complement, and the identity together
with the fixed-point-free elements is the Frobenius kernel.

## Main definitions

* `MulAction.IsFrobenius`: the action of $G$ on $X$ is a Frobenius action.

## Implementation notes

The source states the definition for a finite permutation group acting transitively on more than
one point. The definition here takes any group action: neither finiteness nor faithfulness is
assumed. Faithfulness follows from the conditions, since an element acting trivially fixes two
distinct points (`MulAction.IsFrobenius.faithfulSMul`). The source phrases the last condition as
$G_\alpha \cap G_\beta = 1$ for distinct points $\alpha$ and $\beta$
(`MulAction.isFrobenius_iff_stabilizer_inf_eq_bot`).

## References

* [P. Perumal, *On the Theory of the Frobenius Groups*
  (§2.2, Definition 2.2.1 and Notes 2.2.1–2.2.3, pp. 23–24)][perumal2012frobenius]
-/

@[expose] public section

namespace MulAction

/-- **Frobenius permutation action.** Let a group $G$ act on a set $X$. The action is a
*Frobenius action* if $X$ has at least two points, the action is transitive (for all
$x, y \in X$ there is $g \in G$ with $g \cdot x = y$), the stabilizer
$G_x = \{g \in G : g \cdot x = x\}$ of every point $x \in X$ is nontrivial, and no element of $G$
other than the identity fixes two distinct points of $X$. A point stabilizer $G_x$ of a Frobenius
action is called a *Frobenius complement*, and the identity together with the elements of $G$
that fix no point of $X$ is called its *Frobenius kernel*.

Source: introduced here, for the Frobenius groups, complements and kernels of
[P. Perumal, *On the Theory of the Frobenius Groups*
(§2.2, Definition 2.2.1 and Notes 2.2.1–2.2.3, pp. 23–24)][perumal2012frobenius],
which are stated there for a finite permutation group acting transitively on more than one
point. -/
def IsFrobenius (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nontrivial X ∧ IsPretransitive G X ∧ (∀ x : X, stabilizer G x ≠ ⊥) ∧
    ∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y

variable {G X : Type*} [Group G] [MulAction G X]

-- The last condition says that the stabilizers of two distinct points meet only in the
-- identity, which is how the source phrases it.
theorem isFrobenius_iff_stabilizer_inf_eq_bot :
    IsFrobenius G X ↔ Nontrivial X ∧ IsPretransitive G X ∧ (∀ x : X, stabilizer G x ≠ ⊥) ∧
      ∀ x y : X, x ≠ y → stabilizer G x ⊓ stabilizer G y = ⊥ := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x y hxy
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    by_contra hg1
    exact hxy (h g hg1 x y (mem_stabilizer_iff.1 hg.1) (mem_stabilizer_iff.1 hg.2))
  · intro h g hg x y hx hy
    by_contra hxy
    have hmem : g ∈ stabilizer G x ⊓ stabilizer G y :=
      ⟨mem_stabilizer_iff.2 hx, mem_stabilizer_iff.2 hy⟩
    rw [h x y hxy, Subgroup.mem_bot] at hmem
    exact hg hmem

-- A Frobenius action is faithful: an element acting trivially fixes two distinct points.
theorem IsFrobenius.faithfulSMul (h : IsFrobenius G X) : FaithfulSMul G X := by
  obtain ⟨hX, -, -, hfix⟩ := h
  obtain ⟨x, y, hxy⟩ := hX.exists_pair_ne
  refine ⟨fun {g₁ g₂} heq => ?_⟩
  by_contra hne
  have hg : g₁⁻¹ * g₂ ≠ 1 := fun he => hne (inv_mul_eq_one.1 he)
  refine hxy (hfix _ hg x y ?_ ?_) <;> rw [mul_smul, inv_smul_eq_iff, heq]

end MulAction
