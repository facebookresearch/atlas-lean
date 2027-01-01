/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ProjectiveTrace

/-!
# Splitting off a projective complement

We use the concrete product representation for the biproduct. With a
specified equivariant inclusion and retraction, the complement is the
kernel of the retraction.
-/

@[expose] public section

namespace Endotrivial

variable {k G : Type} [Field k] [Group G] [Fintype G]

/-- For two representations `M` and `L` of a finite group over a field, `M`
is isomorphic to `L` plus a projective representation exactly when there
are equivariant maps `u : L → M` and `v : M → L` with `v u = 1` and `1 - u v`
in the norm image for the conjugation action on the endomorphisms of `M`. -/
theorem complement_iff (M L : Rep.{0} k G) :
    (∃ P : Rep.{0} k G, CategoryTheory.Projective P ∧
      Nonempty (M ≅ CategoryTheory.Limits.biprod L P)) ↔
    ∃ (u : L →ₗ[k] M) (v : M →ₗ[k] L),
      (∀ g x, u (L.ρ g x) = M.ρ g (u x)) ∧ (∀ g x, v (M.ρ g x) = L.ρ g (v x)) ∧
      (∀ x, v (u x) = x) ∧ LinearMap.id - u ∘ₗ v ∈ LinearMap.range (M.ρ.linHom M.ρ).norm := by
  constructor
  · rintro ⟨P, hp, ⟨i⟩⟩
    let e := (i.trans (CategoryTheory.Limits.biprod.isoProd L P)).trans
      (Rep.prodIsoProduct L P).symm
    let j : (L × P) →ₗ[k] M := e.inv.hom.toLinearMap
    let r : M →ₗ[k] (L × P) := e.hom.hom.toLinearMap
    have hj (g : G) (x : L) (y : P) : j (L.ρ g x, P.ρ g y) = M.ρ g (j (x, y)) :=
      Rep.hom_comm_apply e.inv g (x, y)
    have hr (g : G) (x : M) : r (M.ρ g x) = (L.ρ g (r x).1, P.ρ g (r x).2) :=
      Rep.hom_comm_apply e.hom g x
    have h₁ (x : L × P) : r (j x) = x := Rep.hom_inv_apply _ _ e x
    have h₂ (x : M) : j (r x) = x := Rep.inv_hom_apply _ _ e x
    refine ⟨j ∘ₗ LinearMap.inl k L P, LinearMap.fst k L P ∘ₗ r, ?_, ?_, ?_, ?_⟩
    · intro g x
      simpa only [map_zero, LinearMap.comp_apply, LinearMap.inl_apply] using hj g x 0
    · exact fun g x => congrArg Prod.fst (hr g x)
    · exact fun x => congrArg Prod.fst (h₁ (x, 0))
    · have h := norm_sandwich P.ρ M.ρ (LinearMap.snd k L P ∘ₗ r)
        (j ∘ₗ LinearMap.inr k L P) (fun g x => congrArg Prod.snd (hr g x))
        (fun g y => by
          simpa only [map_zero, LinearMap.comp_apply, LinearMap.inr_apply] using hj g 0 y)
        ((projective_iff P).mp hp)
      refine Eq.subst (motive := fun A => A ∈ LinearMap.range (M.ρ.linHom M.ρ).norm) ?_ h
      ext x
      change j (0, (r x).2) = x - j ((r x).1, 0)
      rw [eq_sub_iff_add_eq, ← map_add]
      simpa using h₂ x
  · rintro ⟨u, v, hu, hv, h, ht⟩
    let K := LinearMap.ker v
    have hi (g : G) : K ≤ K.comap (M.ρ g) := by
      intro x hx
      change v (M.ρ g x) = 0
      rw [hv, show v x = 0 from hx, map_zero]
    let P := M.subrepresentation K hi
    let r : M →ₗ[k] K := LinearMap.codRestrict K (LinearMap.id - u ∘ₗ v)
      fun x => show v (x - u (v x)) = 0 by rw [map_sub, h, sub_self]
    have hr (g : G) (x : M) : r (M.ρ g x) = P.ρ g (r x) := by
      apply Subtype.ext
      change M.ρ g x - u (v (M.ρ g x)) = M.ρ g (x - u (v x))
      rw [map_sub, hv, hu]
    refine ⟨P, (projective_iff P).mpr ?_, ?_⟩
    · have hn := norm_sandwich M.ρ P.ρ K.subtype r (fun _ _ => rfl) hr ht
      have he : r ∘ₗ (LinearMap.id - u ∘ₗ v) ∘ₗ K.subtype = LinearMap.id := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (x.val - u (v x.val)) - u (v (x.val - u (v x.val))) = x.val
        simp only [show v x.val = 0 from x.2, map_zero, sub_zero]
      exact he ▸ hn
    · let j : (L × K) →ₗ[k] M := u.coprod K.subtype
      have h₁ : (v.prod r) ∘ₗ j = LinearMap.id := by
        apply LinearMap.ext
        rintro ⟨x, y⟩
        have hy : v (u x + y.val) = x := by rw [map_add, h, show v y.val = 0 from y.2, add_zero]
        refine Prod.ext hy (Subtype.ext ?_)
        change u x + y.val - u (v (u x + y.val)) = y.val
        rw [hy, add_sub_cancel_left]
      have h₂ : j ∘ₗ (v.prod r) = LinearMap.id := by
        ext x
        exact add_sub_cancel _ _
      let a : M.ρ.Equiv (L.ρ.prod P.ρ) :=
        Representation.Equiv.mk (LinearEquiv.ofLinearMap (v.prod r) j h₁ h₂) fun g =>
          LinearMap.ext fun x => Prod.ext (hv g x) (hr g x)
      exact ⟨((Rep.mkIso a).trans (Rep.prodIsoProduct L P)).trans
        (CategoryTheory.Limits.biprod.isoProd L P).symm⟩

end Endotrivial
