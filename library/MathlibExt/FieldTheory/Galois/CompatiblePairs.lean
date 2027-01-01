/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure

/-!
# The Galois group of a compositum as a group of compatible pairs

For two finite Galois extensions, extend the automorphisms separately to their compositum.
They can be made equal there exactly when their restrictions to the intersection agree. Under
the Galois correspondence the intersection of the two fields corresponds to the product of
their fixing subgroups.
-/

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/- Two prescribed images have a common lift if the given lifts differ by a product of elements
of the respective kernels. -/
private theorem exists_common_lift {L G H : Type*} [Group L] [Group G] [Group H]
    (f : L →* G) (g : L →* H) (s t : L) (h : s⁻¹ * t ∈ f.ker ⊔ g.ker) :
    ∃ u, f u = f s ∧ g u = g t := by
  obtain ⟨a, ha, b, hb, he⟩ := Subgroup.mem_sup_of_normal_right.mp h
  have hu : s * a = t * b⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, mul_inv_cancel_left]
  exact ⟨s * a, by rw [map_mul, MonoidHom.mem_ker.mp ha, mul_one],
    by rw [hu, map_mul, map_inv, MonoidHom.mem_ker.mp hb, inv_one, mul_one]⟩

/-- **Galois automorphisms of a compositum are compatible pairs.** Let $A$ and $B$ be finite
Galois extensions of $F$ in a common field. The intersection $D$ and compositum $L$ are finite
Galois over $F$. Restriction to $A$ and $B$ gives an isomorphism from the Galois group of $L/F$
onto the subgroup of pairs of automorphisms over $F$ that agree on $D$.

See also J. S. Milne, Fields and Galois Theory, version 5.10 (2022) (not read; unverified), and
Keith Conrad, The Galois Correspondence at Work (not read; unverified). This formalization makes
no claim of independence or priority. -/
public theorem restrictNormalHomSupProd_range_iff (A B : IntermediateField F E)
    [FiniteDimensional F A] [FiniteDimensional F B] [IsGalois F A] [IsGalois F B] :
    let D := A ⊓ B
    let L := A ⊔ B
    let r := restrictNormalHomSupProd A B
    FiniteDimensional F D ∧ IsGalois F D ∧ FiniteDimensional F L ∧ IsGalois F L ∧
      (∃ e : Gal(L/F) ≃* r.range, ∀ σ, (e σ : Gal(A/F) × Gal(B/F)) = r σ) ∧
      ∀ σ : Gal(A/F) × Gal(B/F), σ ∈ r.range ↔
        ∀ x : D, (σ.1 ⟨x.val, x.property.1⟩ : E) = (σ.2 ⟨x.val, x.property.2⟩ : E) := by
  intro D L r
  have hD : FiniteDimensional F D :=
    FiniteDimensional.of_injective (inclusion (show D ≤ A from inf_le_left)).toLinearMap
      (inclusion_injective (show D ≤ A from inf_le_left))
  have hGD : IsGalois F D := isGalois_iff.mpr
    ⟨Algebra.IsSeparable.of_algHom F A (inclusion inf_le_left), normal_inf F E A B⟩
  have hGL : IsGalois F L := isGalois_iff.mpr ⟨isSeparable_sup F E A B, normal_sup F E A B⟩
  let : Algebra A L := (inclusion (show A ≤ L from le_sup_left)).toAlgebra
  let : Algebra B L := (inclusion (show B ≤ L from le_sup_right)).toAlgebra
  let f : Gal(L/F) →* Gal(A/F) := AlgEquiv.restrictNormalHom A
  let g : Gal(L/F) →* Gal(B/F) := AlgEquiv.restrictNormalHom B
  have hf (s : Gal(L/F)) (x : A) : (f s x : E) = (s (algebraMap A L x) : E) :=
    congrArg Subtype.val (s.restrictNormal_commutes A x)
  have hg (t : Gal(L/F)) (x : B) : (g t x : E) = (t (algebraMap B L x) : E) :=
    congrArg Subtype.val (t.restrictNormal_commutes B x)
  refine ⟨hD, hGD, inferInstance, hGL,
    ⟨MonoidHom.ofInjective (restrictNormalHomSupProd_injective A B), fun _ => rfl⟩, ?_⟩
  rintro ⟨σ, τ⟩
  constructor
  · rintro ⟨s, he⟩ x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f s, g s) = (σ, τ) from he)
    exact (hf s ⟨x.val, x.property.1⟩).trans (hg s ⟨x.val, x.property.2⟩).symm
  · intro h
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := A) L σ
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := B) L τ
    have hk : s⁻¹ * t ∈ f.ker ⊔ g.ker := by
      have he : f.ker ⊔ g.ker = (restrict (show A ≤ L from le_sup_left) ⊓
          restrict (show B ≤ L from le_sup_right)).fixingSubgroup := by
        unfold f g
        rw [AlgEquiv.ker_restrictNormalHom, AlgEquiv.ker_restrictNormalHom]
        exact (congrArg OrderDual.ofDual
          (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := L) |>.map_inf
            (restrict (show A ≤ L from le_sup_left))
            (restrict (show B ≤ L from le_sup_right)))).symm
      rw [he, mem_fixingSubgroup_iff]
      intro x hx
      have ha := (mem_restrict (show A ≤ L from le_sup_left) x).mp hx.1
      have hb := (mem_restrict (show B ≤ L from le_sup_right) x).mp hx.2
      have he := (hf s ⟨x.val, ha⟩).symm.trans ((h ⟨x.val, ha, hb⟩).trans (hg t ⟨x.val, hb⟩))
      change s.symm (t x) = x
      exact s.symm_apply_eq.mpr (Subtype.ext he.symm)
    obtain ⟨u, hu, hv⟩ := exists_common_lift f g s t hk
    exact ⟨u, Prod.ext hu hv⟩

end IntermediateField
