/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Groups that are $\mathcal P$-by-$\mathbb Z$

For a group property $\mathcal P$, a group $G$ is $\mathcal P$-by-$\mathbb Z$ when it has a
normal subgroup with property $\mathcal P$ whose quotient is infinite cyclic, a *base group* of
$G$. A group is $\ast$-by-$\mathbb Z$ when it has a base group, which happens exactly when it maps
onto $\mathbb Z$, and a *unique $\mathbb Z$-extension* when it has exactly one base group.

## Main definitions

* `Subgroup.IsBaseGroup K`: `K` is normal and `G ⧸ K` is isomorphic to $\mathbb Z$.
* `IsPByZ P G`, `IsStarByZ G`, `IsUniqueZExtension G`.
* `IsFGByZ`, `IsFPByZ`, `IsAbelianByZ`, `IsFiniteByZ`, `IsFreeByZ`: the classes of
  $\mathcal P$-by-$\mathbb Z$ groups for the properties of being finitely generated, finitely
  presented, abelian, finite and free.

## Main statements

* `isStarByZ_iff`: a group is $\ast$-by-$\mathbb Z$ exactly when some homomorphism maps it onto
  $\mathbb Z$.

## Implementation notes

$\mathbb Z$ as a multiplicative group is `Multiplicative ℤ`. A property of groups is a predicate
`P : (H : Type u) → [Group H] → Prop`, applied to a base group `K` as the group `↥K`.

## References

* [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite cyclic
  extensions* (§2)][cavallo2016algorithmicArxivV2]
-/

public section

universe u

variable {G : Type u} [Group G]

/-- **Base group.** A normal subgroup `K` of `G` whose quotient group `G ⧸ K` is isomorphic to
$\mathbb Z$ (`Multiplicative ℤ`).

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
def Subgroup.IsBaseGroup (K : Subgroup G) : Prop :=
  ∃ _ : K.Normal, Nonempty (G ⧸ K ≃* Multiplicative ℤ)

/-- **$\mathcal P$-by-$\mathbb Z$ group.** For a property `P` of groups, `G` is
$\mathcal P$-by-$\mathbb Z$ when some base group `K` of `G` has the property `P`.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
def IsPByZ (P : (H : Type u) → [Group H] → Prop) (G : Type u) [Group G] : Prop :=
  ∃ K : Subgroup G, K.IsBaseGroup ∧ P K

/-- **$\ast$-by-$\mathbb Z$ group.** `G` has a base group, with no condition on it.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
def IsStarByZ (G : Type u) [Group G] : Prop :=
  ∃ K : Subgroup G, K.IsBaseGroup

/-- **Unique $\mathbb Z$-extension.** Exactly one normal subgroup `K` of `G` has
`G ⧸ K` isomorphic to $\mathbb Z$.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
def IsUniqueZExtension (G : Type u) [Group G] : Prop :=
  ∃! K : Subgroup G, K.IsBaseGroup

/-- **Finitely generated-by-$\mathbb Z$ group.** `G` has a finitely generated base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
def IsFGByZ (G : Type u) [Group G] : Prop :=
  IsPByZ (fun H _ => Group.FG H) G

/-- **Finitely presented-by-$\mathbb Z$ group.** `G` has a finitely presented base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
def IsFPByZ (G : Type u) [Group G] : Prop :=
  IsPByZ (fun H _ => Group.IsFinitelyPresented H) G

/-- **Abelian-by-$\mathbb Z$ group.** `G` has an abelian base group (`IsMulCommutative`).

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
def IsAbelianByZ (G : Type u) [Group G] : Prop :=
  IsPByZ (fun H _ => IsMulCommutative H) G

/-- **Finite-by-$\mathbb Z$ group.** `G` has a finite base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
def IsFiniteByZ (G : Type u) [Group G] : Prop :=
  IsPByZ (fun H _ => Finite H) G

/-- **Free-by-$\mathbb Z$ group.** `G` has a free base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
def IsFreeByZ (G : Type u) [Group G] : Prop :=
  IsPByZ (fun H _ => IsFreeGroup H) G

/-- **Unfolding base groups.** `K` is a base group of `G` exactly when it is normal and, for that
normality, `G ⧸ K` is isomorphic to $\mathbb Z$.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
theorem Subgroup.isBaseGroup_iff (K : Subgroup G) :
    K.IsBaseGroup ↔ ∃ _ : K.Normal, Nonempty (G ⧸ K ≃* Multiplicative ℤ) := by
  rw [Subgroup.IsBaseGroup]

/-- **Unfolding $\mathcal P$-by-$\mathbb Z$.** `G` is $\mathcal P$-by-$\mathbb Z$ exactly when
some base group of `G` has the property `P`.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
theorem isPByZ_iff (P : (H : Type u) → [Group H] → Prop) :
    IsPByZ P G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ P K := by
  rw [IsPByZ]

/-- **Unfolding $\ast$-by-$\mathbb Z$.** `G` is $\ast$-by-$\mathbb Z$ exactly when it has a base
group.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
theorem isStarByZ_iff_exists_isBaseGroup : IsStarByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup := by
  rw [IsStarByZ]

/-- **Unfolding unique $\mathbb Z$-extensions.** `G` is a unique $\mathbb Z$-extension exactly
when it has exactly one base group.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
theorem isUniqueZExtension_iff : IsUniqueZExtension G ↔ ∃! K : Subgroup G, K.IsBaseGroup := by
  rw [IsUniqueZExtension]

/-- **Unfolding fg-by-$\mathbb Z$.** `G` has a finitely generated base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
theorem isFGByZ_iff : IsFGByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ Group.FG K := by
  rw [IsFGByZ, isPByZ_iff]

/-- **Unfolding fp-by-$\mathbb Z$.** `G` has a finitely presented base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
theorem isFPByZ_iff :
    IsFPByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ Group.IsFinitelyPresented K := by
  rw [IsFPByZ, isPByZ_iff]

/-- **Unfolding abelian-by-$\mathbb Z$.** `G` has an abelian base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
theorem isAbelianByZ_iff :
    IsAbelianByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ IsMulCommutative K := by
  rw [IsAbelianByZ, isPByZ_iff]

/-- **Unfolding finite-by-$\mathbb Z$.** `G` has a finite base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
theorem isFiniteByZ_iff : IsFiniteByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ Finite K := by
  rw [IsFiniteByZ, isPByZ_iff]

/-- **Unfolding free-by-$\mathbb Z$.** `G` has a free base group.

Source: the ATLAS roadmap page *Groups that are P-by-Z*. -/
theorem isFreeByZ_iff : IsFreeByZ G ↔ ∃ K : Subgroup G, K.IsBaseGroup ∧ IsFreeGroup K := by
  rw [IsFreeByZ, isPByZ_iff]

/-- **$\ast$-by-$\mathbb Z$ groups are those that map onto $\mathbb Z$.** `G` has a base group
exactly when some group homomorphism from `G` to $\mathbb Z$ is surjective.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of infinite
cyclic extensions* (§2, p. 3)][cavallo2016algorithmicArxivV2]. -/
theorem isStarByZ_iff : IsStarByZ G ↔ ∃ f : G →* Multiplicative ℤ, Function.Surjective f := by
  rw [isStarByZ_iff_exists_isBaseGroup]
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨hn, ⟨e⟩⟩ := (Subgroup.isBaseGroup_iff K).mp hK
    exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
      e.surjective.comp (QuotientGroup.mk'_surjective K)⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.ker, (Subgroup.isBaseGroup_iff _).mpr
      ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩⟩⟩
