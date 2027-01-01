/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.Invariants

/-!
# Projectivity and the trace on endomorphisms

For a finite group and a field, a representation is projective exactly when
its identity lies in the norm image for the conjugation action. In one direction
we lift through a sum of translates. In the other we take the norm of a linear
lift composed with a preimage of the identity.
-/

@[expose] public section

namespace Endotrivial

variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- For a group acting on `X` and a vector space `V`, its action on functions
from `X` to `V` by precomposition with the inverse action. -/
def translate (k G X V : Type) [Field k] [Group G] [MulAction G X] [AddCommGroup V]
    [Module k V] : Representation k G (X → V) where
  toFun g := LinearMap.pi fun x => LinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

variable [Fintype G]

/-- For representations of a finite group over a field, composing a norm
endomorphism of `V` on both sides by equivariant linear maps from `W` to `V`
and from `V` to `W` gives a norm endomorphism of `W`. -/
theorem norm_sandwich (ρ : Representation k G V) (σ : Representation k G W)
    (u : W →ₗ[k] V) (v : V →ₗ[k] W) (hu : ∀ g x, u (σ g x) = ρ g (u x))
    (hv : ∀ g x, v (ρ g x) = σ g (v x)) {A : Module.End k V}
    (hA : A ∈ LinearMap.range (ρ.linHom ρ).norm) :
    v ∘ₗ A ∘ₗ u ∈ LinearMap.range (σ.linHom σ).norm := by
  obtain ⟨T, rfl⟩ := hA
  refine ⟨v ∘ₗ T ∘ₗ u, ?_⟩
  ext x
  simp only [Representation.norm, LinearMap.sum_apply, Representation.linHom_apply,
    LinearMap.comp_apply, map_sum, hu, hv]

private theorem projective_norm (M : Rep.{0} k G) (hM : CategoryTheory.Projective M) :
    LinearMap.id ∈ LinearMap.range (M.ρ.linHom M.ρ).norm := by
  classical
  let F := Rep.of (translate k G G M)
  let L : (G → M) →ₗ[k] M := ∑ g : G, M.ρ g ∘ₗ LinearMap.proj g
  have hL (f : G → M) : L f = ∑ g, M.ρ g (f g) := by
    simp [L, LinearMap.sum_apply]
  have he (g : G) (f : G → M) : L (F.ρ g f) = M.ρ g (L f) := by
    rw [hL, hL, map_sum, ← Equiv.sum_comp (Equiv.mulLeft g) (fun h => M.ρ h ((F.ρ g f) h))]
    apply Finset.sum_congr rfl
    intro h _
    change M.ρ (g * h) (f (g⁻¹ * (g * h))) = _
    rw [inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
  let e : F ⟶ M := Rep.ofHom (L.intertwiningMap_of_isIntertwiningMap F.ρ M.ρ he)
  have : CategoryTheory.Epi e := (Rep.epi_iff_surjective e).mpr fun x => by
    refine ⟨Pi.single 1 x, ?_⟩
    change L _ = x
    rw [hL, Fintype.sum_eq_single 1]
    · simp
    · intro g hg
      simp [Pi.single_eq_of_ne hg]
  obtain ⟨j, hj⟩ := CategoryTheory.Projective.factors (CategoryTheory.CategoryStruct.id M) e
  refine ⟨LinearMap.proj 1 ∘ₗ j.hom.toLinearMap, ?_⟩
  ext x
  have h : L (j.hom x) = x := congrArg (fun z : M ⟶ M => z.hom x) hj
  rw [hL] at h
  rw [Representation.norm, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro g _
  change M.ρ g (j.hom (M.ρ g⁻¹ x) 1) = M.ρ g (j.hom x g)
  rw [Rep.hom_comm_apply]
  change M.ρ g (j.hom x ((g⁻¹)⁻¹ * 1)) = _
  rw [inv_inv, mul_one]

/-- A representation of a finite group over a field is a projective object
precisely when the identity is in the image of `Representation.norm` for
the conjugation action on its endomorphisms. -/
theorem projective_iff (M : Rep.{0} k G) :
    CategoryTheory.Projective M ↔ LinearMap.id ∈ LinearMap.range (M.ρ.linHom M.ρ).norm := by
  refine ⟨projective_norm M, ?_⟩
  rintro ⟨T, hT⟩
  constructor
  intro E X f e epi
  obtain ⟨L, hL⟩ := e.hom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((Rep.epi_iff_surjective e).mp epi))
  have hsec (x : X) : e.hom (L x) = x := LinearMap.congr_fun hL x
  let l := L ∘ₗ f.hom.toLinearMap ∘ₗ T
  let A := (M.ρ.linHom E.ρ).norm l
  have he : M.ρ.IsIntertwiningMap E.ρ A :=
    (Representation.mem_linHom_invariants_iff_isIntertwining A).mp fun g =>
      (M.ρ.linHom E.ρ).self_norm_apply g l
  refine ⟨Rep.ofHom (A.intertwiningMap_of_isIntertwiningMap M.ρ E.ρ he.isIntertwining), ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext x
  change e.hom (A x) = f.hom x
  calc
    _ = f.hom (((M.ρ.linHom M.ρ).norm T) x) := by
      simp only [A, l, Representation.norm, LinearMap.sum_apply, Representation.linHom_apply,
        LinearMap.comp_apply, map_sum]
      apply Finset.sum_congr rfl
      intro g _
      change e.hom (E.ρ g (L (f.hom _))) = f.hom (M.ρ g _)
      rw [Rep.hom_comm_apply, hsec, Rep.hom_comm_apply]
    _ = f.hom x := by rw [hT]; rfl

end Endotrivial
