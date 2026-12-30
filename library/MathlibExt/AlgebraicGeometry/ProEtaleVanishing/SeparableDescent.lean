/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.GaloisCochains
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Descent of vanishing from a separable closure

Let `A` be an algebra over a field `K` whose absolute Galois group has no cohomology with values in
smooth modules killed by `ℓ` in degrees at least two. If the cohomology of `A ⊗_K K^sep` with
coefficients `ℤ/ℓ` vanishes above `e`, then the cohomology of `A` vanishes above `e + 1`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian Simplicial
open TopologicalSpace Topology
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- Classes with coefficients `ℤ/ℓ` are killed by `ℓ`.
theorem nsmul_ext_contSheaf {S : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Sheaf (ProEt.topology S) Ab.{u + 1}} {q : ℕ}
    (y : Ext.{u + 1} G (contSheaf S (ZMod ℓ)) q) : ℓ • y = 0 := by
  let c : (ZMod ℓ →ₜ+ ZMod ℓ) →+ (contSheaf S (ZMod ℓ) ⟶ contSheaf S (ZMod ℓ)) :=
    { toFun := contMap S
      map_zero' := contMap_zero S
      map_add' := contMap_add S }
  let p : (contSheaf S (ZMod ℓ) ⟶ contSheaf S (ZMod ℓ)) →+
      Ext.{u + 1} G (contSheaf S (ZMod ℓ)) q :=
    { toFun := fun f ↦ y.comp (Ext.mk₀ f) (add_zero q)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f f' ↦ by rw [Ext.mk₀_add, Ext.comp_add] }
  have h1 : p (c (ContinuousAddMonoidHom.id _)) = y := Ext.comp_mk₀_id y
  have h2 : ℓ • ContinuousAddMonoidHom.id (ZMod ℓ) = 0 := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    let ev : (ZMod ℓ →ₜ+ ZMod ℓ) →+ ZMod ℓ :=
      { toFun := fun f ↦ f x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    refine (map_nsmul ev ℓ (ContinuousAddMonoidHom.id (ZMod ℓ))).trans ?_
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  rw [← h1, ← map_nsmul, ← map_nsmul, h2, map_zero, map_zero]

section Descent

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra K A] {S : Scheme.{u}}
  {V : S.ProEt} (iso : (toScheme S).obj V ≅ Spec (.of A))

variable (K) in
-- `Spec (A ⊗_K K^sep) → Spec A` is a cover.
theorem isCover_sepι : IsCover (sepι K iso) := by
  refine isCover_of_surjective _ (isAffine_V iso) (isAffine_sepObj K iso) fun v ↦ ?_
  have hff : Module.FaithfullyFlat A (TensorSep K A) :=
    inferInstanceAs (Module.FaithfullyFlat A (A ⊗[K] SeparableClosure K))
  obtain ⟨w, hw⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A)
    (B := TensorSep K A) (iso.hom v)
  refine ⟨w, ?_⟩
  have h1 : (toScheme S).map (sepι K iso) w =
      iso.inv (Spec.map (CommRingCat.ofHom (algebraMap A (TensorSep K A))) w) :=
    Scheme.Hom.comp_apply _ _ _
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap A (TensorSep K A))) w = iso.hom v := hw
  rw [h1, h2, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

-- **Descent of vanishing.**
theorem eq_zero_of_vanish_sepClass {ℓ : ℕ} [Fact ℓ.Prime]
    (hF : ∀ q, AffineInj (contSheaf S (ZMod ℓ)) q)
    (h2 : ∀ (M : Type (u + 1)) [AddCommGroup M] [DistribMulAction (GalSep K) M],
      IsSmooth (GalSep K) M → (∀ m : M, ℓ • m = 0) → VanishTwo (GalSep K) (GalSep K) M) {e : ℕ}
    (hvan : ∀ q, e < q → ∀ z : SepClass K iso (contSheaf S (ZMod ℓ)) q, z = 0) {m : ℕ}
    (hm : e + 1 < m)
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj V) (contSheaf S (ZMod ℓ)) m) :
    y = 0 := by
  let F := contSheaf S (ZMod ℓ)
  let C := (cechAug.{u + 1} (ProEt.topology S)).obj (Arrow.mk (sepι K iso))
  have hC : ∀ n, C.ExactAt n := cechAug_exactAt.{u + 1} _ (sepι K iso) (isCover_sepι K iso)
  have hcol : ∀ n q, e < q → ∀ z : CechClass K iso n F q, z = 0 := fun n q hq z ↦
    eq_zero_of_graph hF z fun g ↦ hvan q hq _
  refine ext_eq_zero_of_two_columns (K := C) hC (F := F) (fun b m hm z hz ↦ ?_)
    (fun c hc z ↦ hcol 0 c hc z) (fun c hc z ↦ hcol 1 c hc z) hm y
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let z' : CechClass K iso (n + 2) F b := z
  obtain ⟨ψ, hψ, hψz⟩ := exists_dFin_eq h2 n (SepClass K iso F b) (isSmooth_sepClass hF)
    (fun x ↦ nsmul_ext_contSheaf ℓ x) (cochain z') (isCochain_cochain hF z') fun g ↦ by
      rw [← cochain_d]
      have h3 : pull (C.d (n + 2 + 2) (n + 2 + 1)) z' = 0 := hz
      exact (congrArg (fun t : CechClass K iso (n + 3) F b ↦ cochain t g) h3).trans
        (cochain_zero g)
  obtain ⟨η, hη⟩ := exists_class_of_cochain (n := n + 1) ψ hψ
  refine ⟨η, ?_⟩
  have h4 : ∀ g, cochain (n := n + 2) (pull (C.d (n + 3) (n + 2)) η) g = cochain z' g := fun g ↦ by
    have h5 : cochain η = ψ := funext hη
    rw [← hψz, ← h5]
    exact cochain_d η g
  let t : CechClass K iso (n + 2) F b := pull (C.d (n + 3) (n + 2)) η
  have h6 : t - z' = 0 := eq_zero_of_graph hF (t - z') fun g ↦
    (cochain_sub t z' g).trans (sub_eq_zero.2 (h4 g))
  exact sub_eq_zero.1 h6

end Descent

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
