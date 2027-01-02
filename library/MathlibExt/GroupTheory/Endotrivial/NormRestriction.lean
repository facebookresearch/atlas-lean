/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.Index

/-!
# Norm images under restriction

For a linear representation of a finite group, a norm remains a norm on every
subgroup. For invariant vectors the converse holds if the index is nonzero
in the ground field.
-/

@[expose] public section

namespace Endotrivial

variable {G k V : Type*} [Group G] [Fintype G] [AddCommGroup V]
  [Field k] [Module k V]

private theorem coset_sum (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] (f : G → V) :
    ∑ g, f g = ∑ x : G ⧸ H, ∑ a : H, f (x.out * a) := by
  let e : (G ⧸ H) × H → G := fun t => t.1.out * t.2
  have left (x : G ⧸ H) (a : H) : (↑(x.out * (a : G)) : G ⧸ H) = x :=
    (QuotientGroup.mk_mul_of_mem _ a.2).trans (QuotientGroup.out_eq' x)
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      change x.out * (a : G) = y.out * (b : G) at h
      have hxy := (left x a).symm.trans ((congrArg (QuotientGroup.mk (s := H)) h).trans (left y b))
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro g
      let x : G ⧸ H := g
      have ha : x.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' x)
      exact ⟨(x, ⟨_, ha⟩), mul_inv_cancel_left _ _⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective e he _ f fun _ => rfl).symm

/-- In a linear representation of a finite group over a field, the image of
`Representation.norm` lies in the norm image for any subgroup. -/
theorem norm_restrict (ρ : Representation k G V) (H : Subgroup G) [Fintype H] :
    LinearMap.range ρ.norm ≤ LinearMap.range (Representation.norm (ρ.comp H.subtype)) := by
  classical
  rintro _ ⟨x, rfl⟩
  refine ⟨∑ t : G ⧸ H, ρ (t.out)⁻¹ x, ?_⟩
  rw [map_sum]
  conv_rhs =>
    rw [Representation.norm, LinearMap.sum_apply, ← Equiv.sum_comp (Equiv.inv G) (fun g => ρ g x),
      coset_sum H]
  apply Finset.sum_congr rfl
  intro t _
  rw [Representation.norm, LinearMap.sum_apply,
    ← Equiv.sum_comp (Equiv.inv H) (fun a => (ρ.comp H.subtype) a (ρ t.out⁻¹ x))]
  simp only [Equiv.inv_apply, mul_inv_rev, MonoidHom.comp_apply, Subgroup.coe_inv,
    Subgroup.subtype_apply,
    map_mul, mul_apply_eq_comp]

/-- For a linear representation of a finite group over a field, an invariant
vector in the norm image for a subgroup belongs to the full norm image when
the subgroup index is nonzero in the field. -/
theorem norm_of_restriction (ρ : Representation k G V) (H : Subgroup G) [Fintype H]
    (hi : (H.index : k) ≠ 0) {x : V} (hx : ∀ g, ρ g x = x)
    (h : x ∈ LinearMap.range (Representation.norm (ρ.comp H.subtype))) :
    x ∈ LinearMap.range ρ.norm := by
  classical
  obtain ⟨y, hy⟩ := h
  have hnorm : ρ.norm y = (H.index : k) • x := by
    rw [Representation.norm, LinearMap.sum_apply, coset_sum H]
    calc
      _ = ∑ _t : G ⧸ H, x := by
        apply Finset.sum_congr rfl
        intro t _
        have ht := congrArg (ρ t.out) hy
        rw [hx, Representation.norm, LinearMap.sum_apply, map_sum] at ht
        simpa only [map_mul, mul_apply_eq_comp, MonoidHom.comp_apply, Subgroup.subtype_apply]
          using ht
      _ = _ := by simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  exact ⟨(H.index : k)⁻¹ • y, by rw [map_smul, hnorm, inv_smul_smul₀ hi]⟩

end Endotrivial
