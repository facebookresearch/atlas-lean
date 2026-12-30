/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ElementaryCenter
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.ZMod

/-!
# Splitting subgroups of a product with an elementary abelian factor
-/

@[expose] public section

namespace HeinekenWitness.Key

private instance instEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Every subgroup of an elementary abelian eleven-group admits a homomorphic retraction. -/
theorem elementary_retraction {U : Type*} [CommGroup U] (hu : ∀ u :
    U, u ^ 11 = 1) (K : Subgroup U) :
    ∃ p : U →* K, ∀ k : K, p k.val = k := by
  let instU : Module F (Additive U) := AddCommGroup.zmodModule hu
  have hK (x : K) : x ^ 11 = 1 := Subtype.ext (hu x.val)
  let instK : Module F (Additive K) := AddCommGroup.zmodModule hK
  let i : Additive K →ₗ[F] Additive U := K.subtype.toAdditive.toZModLinearMap 11
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg Additive.toMul h)
  obtain ⟨Q, hQ⟩ := i.range.exists_isCompl
  let r := LinearMap.linearProjOfIsCompl Q i hi hQ
  exact ⟨MonoidHom.toAdditive.symm r.toAddMonoidHom, fun k =>
    congrArg Additive.toMul (LinearMap.linearProjOfIsCompl_apply_left Q i hi hQ (Additive.ofMul k))⟩

/-- If `U` is abelian of exponent dividing eleven and `E ≤ W × U` projects onto `W`, then `E` is
isomorphic to the product of `W` and its intersection with the second axis. The first coordinate
of the isomorphism is the original projection onto `W`. -/
theorem split_projection {W U : Type*} [Group W] [CommGroup U] (hu : ∀ u : U, u ^ 11 = 1)
    (E : Subgroup (W × U)) (hs : Function.Surjective ((MonoidHom.fst W U).comp E.subtype)) :
    ∃ e : E ≃* W × E.comap (MonoidHom.inr W U), ∀ x : E, (e x).1 = x.val.1 := by
  let K := E.comap (MonoidHom.inr W U)
  obtain ⟨p, hp⟩ := elementary_retraction hu K
  let i : K →* E :=
    { toFun := fun k => ⟨(1, k.val), k.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
  let r := (MonoidHom.fst W U).comp E.subtype
  let t := p.comp ((MonoidHom.snd W U).comp E.subtype)
  have ht (k : K) : t (i k) = k := hp k
  let f := r.prod t
  have hfinj : Function.Injective f := (injective_iff_map_eq_one f).mpr (fun x hx => by
    have h₁ : x.val.1 = 1 := congrArg Prod.fst hx
    have h₂ : p x.val.2 = 1 := congrArg Prod.snd hx
    have hk : x.val.2 ∈ K := by
      change (1, x.val.2) ∈ E
      rw [← h₁]; exact x.property
    have h := (hp ⟨x.val.2, hk⟩).symm.trans h₂
    exact Subtype.ext (Prod.ext h₁ (congrArg Subtype.val h)))
  have hsur : Function.Surjective f := by
    rintro ⟨w, k⟩
    obtain ⟨x, hx⟩ := hs w
    refine ⟨x * i ((t x)⁻¹ * k), Prod.ext ?_ ?_⟩
    · change r (x * i _) = w
      rw [map_mul, show r (i ((t x)⁻¹ * k)) = 1 from rfl, mul_one]; exact hx
    · change t (x * i _) = k
      rw [map_mul, ht, mul_inv_cancel_left]
  exact ⟨MulEquiv.ofBijective f ⟨hfinj, hsur⟩, fun _ => rfl⟩

open scoped IsMulCommutative in
/-- The splitting applies to any of the central complements appearing in a key group. -/
theorem split_key_projection {T W : Type*} [Group T] [Group W] (h : Member T) (U : Subgroup T)
    (hu : U ≤ J T) (E : Subgroup (W × U)) (hs :
      Function.Surjective ((MonoidHom.fst W U).comp E.subtype)) :
    ∃ e : E ≃* W × E.comap (MonoidHom.inr W U), ∀ x : E, (e x).1 = x.val.1 := by
  have he := elementary_le (derived_center_elementary h) hu
  have instAb : IsMulCommutative U := ⟨⟨fun x y => Subtype.ext (he.1 _ x.property _ y.property).eq⟩⟩
  exact split_projection (fun x : U => Subtype.ext (he.2 _ x.property)) E hs

end HeinekenWitness.Key
