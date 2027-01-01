/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.HalfLine
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Free abelian subgroups of the half-line model

Independent powers of bumps supported on disjoint intervals give a copy of
`ℤᵐ` for each finite rank `m`. Disjointness detects each factor of a product
that is the identity.
-/

@[expose] public section

namespace ThompsonPL

private theorem coord_disjoint {m : ℕ} {i j : Fin m} (h : i ≠ j) (a b : Multiplicative ℤ) :
    ((bump i).val ^ a.toAdd).Disjoint ((bump j).val ^ b.toAdd) :=
  (bump_disjoint (fun e ↦ h (Fin.ext e))).zpow_disjoint_zpow _ _

/-- The homomorphism acting on the `i`-th interval by the `i`-th power of its bump. -/
def abelianMap (m : ℕ) : (Fin m → Multiplicative ℤ) →* splitGroup :=
  MonoidHom.noncommPiCoprod (fun i : Fin m ↦ zpowersHom _ (bump i)) (by
    intro i j h a b
    apply Subtype.ext
    exact (coord_disjoint h a b).commute.eq)

private theorem one_of_disjoint_prod {α ι : Type*} {f : ι → Equiv.Perm α}
    (h : Pairwise fun i j ↦ (f i).Disjoint (f j)) (s : Finset ι) (c)
    (he : s.noncommProd f c = 1) : ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi] at he
    have hd := Equiv.Perm.disjoint_noncommProd_right (k := f) (s := s)
      (fun _ _ _ _ hij ↦ (h hij).commute) (fun j hj ↦ h (show i ≠ j by rintro rfl; contradiction))
    obtain ⟨hi', hs⟩ := hd.mul_eq_one_iff.mp he
    exact (Finset.forall_mem_insert _ _ _).mpr ⟨hi', ih _ hs⟩

/-- Independent powers act faithfully, including for the empty family. -/
theorem abelianMap_injective (m : ℕ) : Function.Injective (abelianMap m) := by
  apply (injective_iff_map_eq_one _).2
  intro v hv
  let p (i : Fin m) := (bump i).val ^ (v i).toAdd
  have hd : Pairwise fun i j ↦ (p i).Disjoint (p j) := fun _ _ h ↦ coord_disjoint h _ _
  have hc : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Function.onFun Commute p) :=
    fun _ _ _ _ h ↦ (hd h).commute
  let q (i : Fin m) := bump i ^ (v i).toAdd
  have hc' : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Function.onFun Commute q) :=
    fun _ _ _ _ h ↦ Subtype.ext (hd h).commute.eq
  have he : Finset.univ.noncommProd p hc = 1 :=
    (Finset.map_noncommProd Finset.univ q hc' splitGroup.subtype).symm.trans
      (congrArg splitGroup.subtype hv)
  have hall := one_of_disjoint_prod hd Finset.univ hc he
  funext i
  have hi : bump i ^ (v i).toAdd = 1 := Subtype.ext (hall i (Finset.mem_univ i))
  apply Multiplicative.toAdd.injective
  apply (injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder _ (bump_ne_one i)))
  change bump i ^ (v i).toAdd = bump i ^ (0 : ℤ)
  simpa only [zpow_zero] using hi

end ThompsonPL
