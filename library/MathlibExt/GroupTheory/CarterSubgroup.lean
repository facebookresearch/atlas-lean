/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Carter subgroups

A Carter subgroup of an arbitrary group is nilpotent as a group in its own right and equals
its normalizer in the ambient group. Finiteness and solubility are not part of the definition.

## References

* E. P. Vdovin, [workshop notes on Carter subgroups](https://www.math.unipd.it/~detomi/workshop/vdovin.pdf),
  p. 1, opening paragraph.
-/

@[expose] public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **Carter subgroup.** A subgroup $K$ of a group $G$ is a Carter subgroup if $K$ is nilpotent
(as a group) and $N_G(K) = K$. The ambient group need not be finite or soluble. See E. P. Vdovin,
[workshop notes on Carter subgroups](https://www.math.unipd.it/~detomi/workshop/vdovin.pdf), p. 1,
opening paragraph. -/
def IsCarterSubgroup (K : Subgroup G) : Prop :=
  Group.IsNilpotent K ∧ normalizer (K : Set G) = K

/-- **Carter subgroup criterion.** A subgroup $K$ of a group $G$ is a Carter subgroup if and
only if $K$ is nilpotent and every element of $G$ normalizing $K$ belongs to $K$. -/
theorem isCarterSubgroup_iff_normalizer_le (K : Subgroup G) :
    K.IsCarterSubgroup ↔ Group.IsNilpotent K ∧ normalizer (K : Set G) ≤ K := by
  constructor
  · rintro ⟨hnil, hnorm⟩
    exact ⟨hnil, hnorm.le⟩
  · rintro ⟨hnil, hle⟩
    exact ⟨hnil, le_antisymm hle K.le_normalizer⟩

end Subgroup
