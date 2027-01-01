/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.FullGroup
public import Mathlib.Algebra.Group.End
import Mathlib.Data.Int.Order.Lemmas

/-! # Integer permutations on a free dense orbit

Restriction to one orbit with no repetitions identifies each orbit map with an integer
permutation. Boundedness of full-group cocycles gives bounded displacement, and density
makes the resulting group homomorphism faithful.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- The subgroup of integer permutations whose displacement has uniformly bounded absolute value. -/
@[expose] def wobblingGroup : Subgroup (Equiv.Perm ℤ) where
  carrier := {g | ∃ C : ℕ, ∀ j, (g j - j).natAbs ≤ C}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    refine ⟨B + C, fun j => ?_⟩
    have he : (f * g) j - j = (f (g j) - g j) + (g j - j) := by
      rw [Equiv.Perm.mul_apply]; omega
    exact he ▸ (Int.natAbs_add_le ..).trans (Nat.add_le_add (hB (g j)) (hC j))
  inv_mem' := by
    rintro g ⟨C, hC⟩
    refine ⟨C, fun j => ?_⟩
    have h := hC (g.symm j)
    rw [g.apply_symm_apply] at h
    change (g.symm j - j).natAbs ≤ C
    rwa [← Int.natAbs_neg, neg_sub]

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (p : X)

/-- The evaluation map from integer time to the orbit of `p` under `T`. -/
@[expose] def orbitPoint (n : ℤ) : X := (T ^ n) p

private noncomputable def index (g : fullGroup T) (j : ℤ) : ℤ :=
  g.property.choose (orbitPoint T p j) + j

private theorem index_spec (g : fullGroup T) (j : ℤ) :
    orbitPoint T p (index T p g j) = g.val (orbitPoint T p j) := by
  rw [index, orbitPoint, zpow_add, Homeomorph.mul_apply]
  exact (g.property.choose_spec.2 _).symm

private theorem index_mul (free : Function.Injective (orbitPoint T p)) (f g : fullGroup T) (j : ℤ) :
    index T p (f * g) j = index T p f (index T p g j) := by
  apply free
  simp only [index_spec, Subgroup.coe_mul, Homeomorph.mul_apply]

private theorem index_one (free : Function.Injective (orbitPoint T p)) (j : ℤ) :
    index T p 1 j = j := free (index_spec T p 1 j)

private noncomputable def indexPerm (free : Function.Injective (orbitPoint T p))
    (g : fullGroup T) : Equiv.Perm ℤ where
  toFun := index T p g
  invFun := index T p g⁻¹
  left_inv j := by rw [← index_mul T p free, inv_mul_cancel, index_one T p free]
  right_inv j := by rw [← index_mul T p free, mul_inv_cancel, index_one T p free]

private theorem index_bounded [CompactSpace X] (free : Function.Injective (orbitPoint T p))
    (g : fullGroup T) : indexPerm T p free g ∈ wobblingGroup := by
  obtain ⟨c, C, _, h⟩ := exists_bounded_cocycle T g
  refine ⟨C, fun j => ?_⟩
  have he : index T p g j = c (orbitPoint T p j) + j := by
    apply free
    rw [index_spec, (h _).1]
    change _ = (T ^ (c (orbitPoint T p j) + j)) p
    rw [zpow_add, Homeomorph.mul_apply]
    rfl
  change (index T p g j - j).natAbs ≤ C
  simpa only [he, add_sub_cancel_right] using (h (orbitPoint T p j)).2

/-- Restriction of full-group elements of a compact system to a free orbit, expressed as
bounded-displacement permutations of integer time. -/
noncomputable def orbitHom [CompactSpace X] (free : Function.Injective (orbitPoint T p)) :
    fullGroup T →* wobblingGroup where
  toFun g := ⟨indexPerm T p free g, index_bounded T p free g⟩
  map_one' := Subtype.ext (Equiv.ext (index_one T p free))
  map_mul' f g := Subtype.ext (Equiv.ext (index_mul T p free f g))

/-- The integer permutation from orbit restriction agrees with the original full-group action
at each point of the chosen free orbit in a compact system. -/
theorem orbitHom_spec [CompactSpace X] (free : Function.Injective (orbitPoint T p))
    (g : fullGroup T) (j : ℤ) :
    orbitPoint T p ((orbitHom T p free g).val j) = g.val (orbitPoint T p j) := index_spec T p g j

/-- Restriction to a free dense orbit of a compact Hausdorff system is injective. -/
theorem orbitHom_injective [CompactSpace X] [T2Space X] (free : Function.Injective (orbitPoint T p))
    (dense : DenseRange (orbitPoint T p)) : Function.Injective (orbitHom T p free) := by
  intro f g he
  apply Subtype.ext
  apply Homeomorph.ext
  have hag : f.val ∘ orbitPoint T p = g.val ∘ orbitPoint T p := by
    funext j
    simp only [Function.comp_apply, ← orbitHom_spec T p free, he]
  exact congrFun (dense.equalizer f.val.continuous g.val.continuous hag)

end MathlibExt.GroupTheory.JuschenkoMonod
