/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Line

/-!
# The twisted line over an affine base

Let `p : W ⟶ T` be a flat surjective morphism of affine schemes over a field containing a primitive
`n`-th root of unity, with `n` invertible, and `c` a cocycle for `p` with values in `ℤ/n`. There are
finitely many sections `f_i` of the line twisted by `c` and `g_i` of the line twisted by the
opposite cocycle with `∑ f_i g_i = 1` (`exists_isSection_family`).
-/

@[expose] public section

universe u

open TensorProduct

namespace TwistedForm

variable {A D : Type*} [CommRing A] [CommRing D] [Algebra A D]

-- The unit cocycle condition `u₁₂ u₂₃ = u₁₃` in `D ⊗ (D ⊗ D)`.
private def IsCocycle (u : D ⊗[A] D) : Prop :=
  Algebra.TensorProduct.map (AlgHom.id A D)
      (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := D) (B := D)) u *
    (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := D ⊗[A] D)) u =
  Algebra.TensorProduct.map (AlgHom.id A D)
    (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := D)) u

-- The map `f ↦ 1 ⊗ f - u (f ⊗ 1)`.
private noncomputable def delta (u : D ⊗[A] D) : D →ₗ[A] D ⊗[A] D :=
  TensorProduct.mk A D D 1 - (LinearMap.mulLeft A u) ∘ₗ (TensorProduct.mk A D D).flip 1

-- The descended module of a unit cocycle: the `f` with `1 ⊗ f = u (f ⊗ 1)`.
private noncomputable def form (u : D ⊗[A] D) : Submodule A D := LinearMap.ker (delta u)

private lemma mem_form {u : D ⊗[A] D} {f : D} :
    f ∈ form u ↔ (1 : D) ⊗ₜ[A] f = u * (f ⊗ₜ[A] (1 : D)) := by
  simp [form, delta, sub_eq_zero]

private lemma mul_mem_form {u v : D ⊗[A] D} {f g : D} (hf : f ∈ form u) (hg : g ∈ form v) :
    f * g ∈ form (u * v) := by
  rw [mem_form] at *
  rw [show (1 : D) ⊗ₜ[A] (f * g) = ((1 : D) ⊗ₜ[A] f) * ((1 : D) ⊗ₜ[A] g) by simp,
    show (f * g) ⊗ₜ[A] (1 : D) = (f ⊗ₜ[A] (1 : D)) * (g ⊗ₜ[A] (1 : D)) by simp, hf, hg]
  ring

private lemma algebraMap_mem_form_one (a : A) : algebraMap A D a ∈ form (1 : D ⊗[A] D) := by
  rw [mem_form, one_mul, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

private lemma mem_form_one [Module.FaithfullyFlat A D] {f : D} :
    f ∈ form (1 : D ⊗[A] D) ↔ ∃ a, algebraMap A D a = f := by
  constructor
  · intro h
    rw [mem_form, one_mul] at h
    exact ((Algebra.IsEffective.of_faithfullyFlat A D) f).1
      ((Algebra.TensorProduct.includeLeftSubRight_apply (R := A) f).trans (sub_eq_zero.2 h.symm))
  · rintro ⟨a, rfl⟩
    exact algebraMap_mem_form_one a

private lemma delta_lTensor {u : D ⊗[A] D} (hu : IsCocycle u) : (delta u).lTensor D u = 0 := by
  have h1 : ∀ x : D ⊗[A] D, (delta u).lTensor D x =
      Algebra.TensorProduct.map (AlgHom.id A D)
        (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := D)) x -
      (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := D ⊗[A] D)) u *
        Algebra.TensorProduct.map (AlgHom.id A D)
          (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := D) (B := D)) x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul a b => simp [delta]
  rw [h1, ← hu]
  ring

private lemma exists_finset_sum_mul_eq_one [Module.Flat A D] {u : D ⊗[A] D} (hu : IsCocycle u)
    (h1 : Algebra.TensorProduct.lmul' A (S := D) u = 1) :
    ∃ (s : Finset (D × D)), (∀ p ∈ s, p.2 ∈ form u) ∧ ∑ p ∈ s, p.1 * p.2 = 1 := by
  have h := Module.Flat.lTensor_exact D (LinearMap.exact_subtype_ker_map (delta u))
  obtain ⟨y, hy⟩ := (h u).1 (delta_lTensor hu)
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset y
  refine ⟨S.image (fun p ↦ (p.1, (p.2 : D))), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact q.2.2
  · rw [Finset.sum_image]
    · refine Eq.trans ?_ ((congrArg (Algebra.TensorProduct.lmul' A (S := D)) hy).trans h1)
      simp
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (Subtype.ext hab.2)

-- Invertibility of the descended module: there are finitely many `f_i` in it and `g_i` in the
-- descended module of the inverse cocycle with `∑ f_i g_i = 1`.
private theorem exists_dual_family [Module.FaithfullyFlat A D] {u v : D ⊗[A] D} (huv : u * v = 1)
    (hu : IsCocycle u) (hv : IsCocycle v)
    (hu1 : Algebra.TensorProduct.lmul' A (S := D) u = 1)
    (hv1 : Algebra.TensorProduct.lmul' A (S := D) v = 1) :
    ∃ (m : ℕ) (f g : Fin m → D), (∀ i, f i ∈ form u) ∧ (∀ i, g i ∈ form v) ∧
      ∑ i, f i * g i = 1 := by
  classical
  obtain ⟨s, hs, hs1⟩ := exists_finset_sum_mul_eq_one hu hu1
  obtain ⟨t, ht, ht1⟩ := exists_finset_sum_mul_eq_one hv hv1
  have hmem : ∀ p ∈ s, ∀ q ∈ t, ∃ a, algebraMap A D a = p.2 * q.2 := by
    intro p hp q hq
    rw [← mem_form_one, ← huv]
    exact mul_mem_form (hs p hp) (ht q hq)
  choose! a ha using hmem
  let J : Ideal A := Ideal.span ((s ×ˢ t).image fun x ↦ a x.1 x.2)
  have hJ : J.map (algebraMap A D) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : D) = ∑ p ∈ s, ∑ q ∈ t, (p.1 * q.1) * algebraMap A D (a p q) := by
      calc (1 : D) = (∑ p ∈ s, p.1 * p.2) * ∑ q ∈ t, q.1 * q.2 := by rw [hs1, ht1, one_mul]
        _ = _ := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
          rw [ha p hp q hq]
          ring
    rw [h1]
    refine Ideal.sum_mem _ fun p hp ↦ Ideal.sum_mem _ fun q hq ↦ Ideal.mul_mem_left _ _ ?_
    refine Ideal.mem_map_of_mem _ (Ideal.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩)
  have hJ' : (1 : A) ∈ J := by
    rw [← Ideal.eq_top_iff_one, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := D) J, hJ,
      Ideal.comap_top]
  replace hJ' : (1 : A) ∈ Submodule.span A ((fun x : (D × D) × (D × D) ↦ a x.1 x.2) ''
      ((s ×ˢ t : Finset _) : Set ((D × D) × (D × D)))) := by
    rw [← Finset.coe_image]
    exact hJ'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun A).1 hJ'
  let e := (s ×ˢ t).equivFin
  refine ⟨_, fun i ↦ c (e.symm i) • (e.symm i).1.1.2, fun i ↦ (e.symm i).1.2.2, ?_, ?_, ?_⟩
  · intro i
    exact Submodule.smul_mem _ _ (hs _ (Finset.mem_product.1 (e.symm i).2).1)
  · intro i
    exact ht _ (Finset.mem_product.1 (e.symm i).2).2
  · rw [Equiv.sum_comp e.symm (fun x ↦ c x • x.1.1.2 * x.1.2.2), ← map_one (algebraMap A D), ← hc,
      map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := Finset.mem_product.1 x.2
    rw [smul_eq_mul, map_mul, ha _ hx.1 _ hx.2, Algebra.smul_def]
    ring

end TwistedForm

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

section OfRingHom

variable {W T : Scheme.{u}} [IsAffine W] {B B' : Type u} [CommRing B] [CommRing B']

private lemma isoSpec_inv_appTop' (W : Scheme.{u}) [IsAffine W] :
    W.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(W, ⊤)).inv := by
  have h : W.toSpecΓ.appTop ≫ W.isoSpec.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_toSpecΓ, Scheme.Hom.id_appTop]
  rw [Scheme.toSpecΓ_appTop] at h
  exact ((Iso.inv_comp_eq_id _).1 h).symm ▸ rfl

-- The point of an affine scheme `W` with values in a commutative ring `B` given by a ring
-- homomorphism from the functions on `W` to `B`.
noncomputable def affinePoint (φ : Γ(W, ⊤) →+* B) : Spec (.of B) ⟶ W :=
  Spec.map (CommRingCat.ofHom φ) ≫ W.isoSpec.inv

/-- The inverse image of a function along `affinePoint φ` (`Scheme.Hom.comp_appTop`,
`Scheme.ΓSpecIso_inv_naturality`). -/
lemma appTop_affinePoint (φ : Γ(W, ⊤) →+* B) (s : Γ(W, ⊤)) :
    (affinePoint φ).appTop.hom s = (Scheme.ΓSpecIso (.of B)).inv.hom (φ s) := by
  have h : (affinePoint φ).appTop = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv := by
    rw [affinePoint, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality, isoSpec_inv_appTop']
    rfl
  rw [h]
  rfl

/-- `affinePoint` of a composite of ring homomorphisms (`Spec.map_comp`). -/
lemma affinePoint_comp (φ : Γ(W, ⊤) →+* B) (g : B →+* B') :
    affinePoint (g.comp φ) = Spec.map (CommRingCat.ofHom g) ≫ affinePoint φ := by
  rw [affinePoint, affinePoint, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

private lemma affinePoint_comp_eq [IsAffine T] (p : W ⟶ T) {φ ψ : Γ(W, ⊤) →+* B}
    (h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom) : affinePoint φ ≫ p = affinePoint ψ ≫ p := by
  apply ext_of_isAffine
  ext s
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact (appTop_affinePoint φ _).trans ((congrArg _ (RingHom.congr_fun h s)).trans
    (appTop_affinePoint ψ _).symm)

-- The morphism to an affine scheme `Spec B` given by a ring map from `B`.
private lemma exists_toSpec {Z : Scheme.{u}} (ψ : B →+* Γ(Z, ⊤)) : ∃ τ : Z ⟶ Spec (.of B),
    ∀ b, τ.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b) = ψ b := by
  refine ⟨Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ), fun b ↦ ?_⟩
  have h1 : (Scheme.ΓSpecIso (.of B)).inv ≫ (Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).appTop =
      CommRingCat.ofHom ψ := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun φ ↦ φ.hom b) h1

end OfRingHom

section Descent

-- Descent of functions. Let `p : W ⟶ T` be a flat, surjective and quasi-compact morphism of
-- schemes. A function on `W` that has the same inverse image under any two morphisms `a` and `b` to
-- `W` with `a ≫ p = b ≫ p` is the inverse image of a function on `T`.
lemma exists_appTop_eq {W T : Scheme.{u}} (p : W ⟶ T) [Flat p] [Surjective p] [QuasiCompact p]
    (s : Γ(W, ⊤)) (h : ∀ ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ W), a ≫ p = b ≫ p →
      a.appTop.hom s = b.appTop.hom s) : ∃ r : Γ(T, ⊤), p.appTop.hom r = s := by
  let v := AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (X := W)
  have hs : v (v.symm fun _ ↦ s) ⟨⟩ = s := by rw [Equiv.apply_symm_apply]
  let d := EffectiveEpi.desc p (v.symm fun _ ↦ s) fun {Z} a b hab ↦
    (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).injective (funext fun _ ↦ by
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp, hs]
      exact h a b hab)
  have hd : p ≫ d = v.symm fun _ ↦ s := EffectiveEpi.fac _ _ _
  refine ⟨AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} d ⟨⟩, ?_⟩
  exact (AffineSpace.toSpecMvPolyIntEquiv_comp _ p d ⟨⟩).symm.trans
    ((congrArg (fun f ↦ v f ⟨⟩) hd).trans hs)

end Descent

namespace ContCocycle

variable {K : Type u} [Field K] {n : ℕ} {ζ : K} {W T : Scheme.{u}}
  {p : W ⟶ T} {c : ContCocycle p (ZMod n)} {t : T ⟶ Spec (.of K)}

-- Composition of a pair of points with `τ` takes an exponential of the value of a cocycle to an
-- exponential of the value at the composites.
lemma isRootFn_val_comp {Z Z' : Scheme.{u}} {a₀ b₀ : Z' ⟶ W} {h₀ : a₀ ≫ p = b₀ ≫ p}
    {s : Γ(Z', ⊤)} (hs : IsRootFn ζ (a₀ ≫ p ≫ t) (c.val a₀ b₀ h₀) s) (τ : Z ⟶ Z') {a b : Z ⟶ W}
    (ha : τ ≫ a₀ = a) (hb : τ ≫ b₀ = b) (h : a ≫ p = b ≫ p) :
    IsRootFn ζ (a ≫ p ≫ t) (c.val a b h) (τ.appTop.hom s) := by
  subst ha hb
  have h1 := hs.comp τ
  rw [← c.val_comp τ a₀ b₀ h₀ h] at h1
  rw [Category.assoc]
  exact h1

section Affine

variable [IsAffine W] [IsAffine T] {B B' : Type u} [CommRing B] [CommRing B']

variable (ζ c t) in
-- The element `e` of `B` is `ζ` to the power the value of the cocycle on a pair of points with
-- values in `B`.
private def IsRootElt (φ ψ : Γ(W, ⊤) →+* B) (h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom)
    (e : B) : Prop :=
  IsRootFn ζ (affinePoint φ ≫ p ≫ t)
    (c.val (affinePoint φ) (affinePoint ψ) (affinePoint_comp_eq p h))
    ((Scheme.ΓSpecIso (.of B)).inv.hom e)

private lemma IsRootElt.map {φ ψ : Γ(W, ⊤) →+* B}
    {h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom} {e : B} (he : IsRootElt ζ c t φ ψ h e)
    (g : B →+* B') :
    IsRootElt ζ c t (g.comp φ) (g.comp ψ) (by rw [RingHom.comp_assoc, h, RingHom.comp_assoc])
      (g e) := by
  have h1 := Scheme.IsRootFn.comp he (Spec.map (CommRingCat.ofHom g))
  have h2 : Spec.map (CommRingCat.ofHom g) ≫ affinePoint φ ≫ p ≫ t =
      affinePoint (g.comp φ) ≫ p ≫ t := by rw [affinePoint_comp, Category.assoc]
  have h3 : (Spec.map (CommRingCat.ofHom g)).appTop.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom e) = (Scheme.ΓSpecIso (.of B')).inv.hom (g e) :=
    congrArg (fun φ ↦ φ.hom e) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm
  have h4 : (c.val (affinePoint φ) (affinePoint ψ) (affinePoint_comp_eq p h)).comp
      (Spec.map (CommRingCat.ofHom g)).base.hom =
      c.val (affinePoint (g.comp φ)) (affinePoint (g.comp ψ)) (affinePoint_comp_eq p
        (by rw [RingHom.comp_assoc, h, RingHom.comp_assoc])) := by
    rw [← c.val_comp (Spec.map (CommRingCat.ofHom g)) (affinePoint φ) (affinePoint ψ)
      (affinePoint_comp_eq p h) (by
        rw [Category.assoc, Category.assoc, affinePoint_comp_eq p h])]
    exact c.val_congr (affinePoint_comp φ g).symm (affinePoint_comp ψ g).symm _ _
  rw [h2, h3, h4] at h1
  exact h1

private lemma IsRootElt.congr {φ ψ φ' ψ' : Γ(W, ⊤) →+* B}
    {h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom} {e : B} (he : IsRootElt ζ c t φ ψ h e)
    (hφ : φ = φ') (hψ : ψ = ψ') :
    IsRootElt ζ c t φ' ψ' (by rw [← hφ, ← hψ]; exact h) e := by
  subst hφ hψ
  exact he

private lemma exists_isRootElt (hζ : IsPrimitiveRoot ζ n) (φ ψ : Γ(W, ⊤) →+* B)
    (h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom) : ∃ e, IsRootElt ζ c t φ ψ h e := by
  obtain ⟨s, hs⟩ := Scheme.exists_isRootFn hζ (affinePoint φ ≫ p ≫ t)
    (c.val (affinePoint φ) (affinePoint ψ) (affinePoint_comp_eq p h))
  refine ⟨(Scheme.ΓSpecIso (.of B)).hom.hom s, ?_⟩
  have h1 : (Scheme.ΓSpecIso (.of B)).inv.hom ((Scheme.ΓSpecIso (.of B)).hom.hom s) = s :=
    congrArg (fun φ ↦ φ.hom s) (Scheme.ΓSpecIso (.of B)).hom_inv_id
  rw [IsRootElt, h1]
  exact hs

private lemma IsRootElt.self (hn : (n : K) ≠ 0) {φ : Γ(W, ⊤) →+* B} {e : B}
    (he : IsRootElt ζ c t φ φ rfl e) : e = 1 := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of _)).inv).injective
  rw [IsRootElt, c.val_self] at he
  rw [map_one]
  exact he.unique hn Scheme.isRootFn_zero

private lemma IsRootElt.mul [NeZero n] (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    {φ ψ χ : Γ(W, ⊤) →+* B}
    {h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom} {h' : ψ.comp p.appTop.hom = χ.comp p.appTop.hom}
    {h'' : φ.comp p.appTop.hom = χ.comp p.appTop.hom}
    {e e' e'' : B} (he : IsRootElt ζ c t φ ψ h e) (he' : IsRootElt ζ c t ψ χ h' e')
    (he'' : IsRootElt ζ c t φ χ h'' e'') : e * e' = e'' := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of _)).inv).injective
  rw [map_mul]
  have h1 : affinePoint ψ ≫ p ≫ t = affinePoint φ ≫ p ≫ t := by
    rw [← Category.assoc, ← Category.assoc, affinePoint_comp_eq p h]
  rw [IsRootElt, h1] at he'
  have h2 := Scheme.IsRootFn.mul hζ he he'
  rw [c.val_add] at h2
  exact h2.unique hn he''

private lemma IsRootElt.mul_neg [NeZero n] (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    {φ ψ : Γ(W, ⊤) →+* B} {h : φ.comp p.appTop.hom = ψ.comp p.appTop.hom}
    {e e' : B} (he : IsRootElt ζ c t φ ψ h e) (he' : IsRootElt ζ c.neg t φ ψ h e') :
    e * e' = 1 := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of _)).inv).injective
  rw [map_mul, map_one]
  have h2 := Scheme.IsRootFn.mul hζ he he'
  have h3 : c.val (affinePoint φ) (affinePoint ψ) (affinePoint_comp_eq p h) +
      c.neg.val (affinePoint φ) (affinePoint ψ) (affinePoint_comp_eq p h) = 0 := add_neg_cancel _
  rw [h3] at h2
  exact h2.unique hn Scheme.isRootFn_zero

omit [IsAffine W] [IsAffine T] in
-- The two inclusions of the functions on the covering in `D ⊗ D` agree on functions on the base.
private lemma includeLeft_comp_eq :
    letI := p.appTop.hom.toAlgebra
    (Algebra.TensorProduct.includeLeftRingHom (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
      (B := Γ(W, ⊤))).comp p.appTop.hom = (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤))
        (A := Γ(W, ⊤)) (B := Γ(W, ⊤))).toRingHom.comp p.appTop.hom := by
  let := p.appTop.hom.toAlgebra
  ext a
  exact (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
    (B := Γ(W, ⊤))).commutes a |>.symm

variable (ζ c t) in
-- The element of `D ⊗ D` attached to the cocycle, for `D` the ring of functions on the covering, is
-- a unit cocycle.
private lemma exists_unit [NeZero n] (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    letI := p.appTop.hom.toAlgebra
    ∃ u : Γ(W, ⊤) ⊗[Γ(T, ⊤)] Γ(W, ⊤), TwistedForm.IsCocycle u ∧
      Algebra.TensorProduct.lmul' Γ(T, ⊤) (S := Γ(W, ⊤)) u = 1 ∧
      IsRootElt ζ c t Algebra.TensorProduct.includeLeftRingHom
        (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
          (B := Γ(W, ⊤))).toRingHom includeLeft_comp_eq u := by
  let := p.appTop.hom.toAlgebra
  obtain ⟨u, hu⟩ := exists_isRootElt (c := c) (t := t) hζ _ _ (includeLeft_comp_eq (p := p))
  refine ⟨u, ?_, ?_, hu⟩
  · have h₁₂ := hu.map (Algebra.TensorProduct.map (AlgHom.id Γ(T, ⊤) Γ(W, ⊤))
      (Algebra.TensorProduct.includeLeft (R := Γ(T, ⊤)) (S := Γ(T, ⊤)) (A := Γ(W, ⊤))
        (B := Γ(W, ⊤)))).toRingHom
    have h₂₃ := hu.map (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
      (B := Γ(W, ⊤) ⊗[Γ(T, ⊤)] Γ(W, ⊤))).toRingHom
    have h₁₃ := hu.map (Algebra.TensorProduct.map (AlgHom.id Γ(T, ⊤) Γ(W, ⊤))
      (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
        (B := Γ(W, ⊤)))).toRingHom
    refine IsRootElt.mul hn hζ h₁₂ (h₂₃.congr ?_ rfl) (h₁₃.congr ?_ ?_)
    · ext a
      simp
    · ext a
      simp
    · ext a
      simp
  · have := hu.map (Algebra.TensorProduct.lmul' Γ(T, ⊤) (S := Γ(W, ⊤))).toRingHom
    refine IsRootElt.self (c := c) (t := t) hn (φ := RingHom.id _) (this.congr ?_ ?_)
    · ext a
      simp
    · ext a
      simp

-- For flat coverings of affine schemes, being a section can be checked in `D ⊗ D`.
private lemma isSection_of_mem_form (hn : (n : K) ≠ 0) :
    letI := p.appTop.hom.toAlgebra
    ∀ (u : Γ(W, ⊤) ⊗[Γ(T, ⊤)] Γ(W, ⊤)) (_ : IsRootElt ζ c t Algebra.TensorProduct.includeLeftRingHom
        (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
          (B := Γ(W, ⊤))).toRingHom includeLeft_comp_eq u)
      (s : Γ(W, ⊤)), s ∈ TwistedForm.form u → IsSection ζ c t s := by
  let := p.appTop.hom.toAlgebra
  intro u hu s hs
  rw [TwistedForm.mem_form] at hs
  intro Z a b hab e he
  let := (a ≫ p).appTop.hom.toAlgebra
  let α : Γ(W, ⊤) →ₐ[Γ(T, ⊤)] Γ(Z, ⊤) := { a.appTop.hom with
    commutes' := fun r ↦ by
      change a.appTop.hom (p.appTop.hom r) = (a ≫ p).appTop.hom r
      rw [Scheme.Hom.comp_appTop]
      rfl }
  let β : Γ(W, ⊤) →ₐ[Γ(T, ⊤)] Γ(Z, ⊤) := { b.appTop.hom with
    commutes' := fun r ↦ by
      change b.appTop.hom (p.appTop.hom r) = (a ≫ p).appTop.hom r
      rw [hab, Scheme.Hom.comp_appTop]
      rfl }
  obtain ⟨τ, hτ⟩ := exists_toSpec (Algebra.TensorProduct.productMap α β).toRingHom
  have ha : τ ≫ affinePoint Algebra.TensorProduct.includeLeftRingHom = a := by
    apply ext_of_isAffine
    ext s
    rw [Scheme.Hom.comp_appTop]
    refine (congrArg _ (appTop_affinePoint _ s)).trans ((hτ _).trans ?_)
    exact Algebra.TensorProduct.productMap_left_apply α β s
  have hb : τ ≫ affinePoint (Algebra.TensorProduct.includeRight (R := Γ(T, ⊤)) (A := Γ(W, ⊤))
      (B := Γ(W, ⊤))).toRingHom = b := by
    apply ext_of_isAffine
    ext s
    rw [Scheme.Hom.comp_appTop]
    refine (congrArg _ (appTop_affinePoint _ s)).trans ((hτ _).trans ?_)
    exact Algebra.TensorProduct.productMap_right_apply α β s
  have he' : τ.appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom u) = e :=
    (isRootFn_val_comp hu τ ha hb hab).unique hn he
  have h2 := congrArg (fun x ↦ τ.appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom x)) hs
  simp only [map_mul] at h2
  rw [he'] at h2
  have h3 : τ.appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom
      ((1 : Γ(W, ⊤)) ⊗ₜ[Γ(T, ⊤)] s)) = b.appTop.hom s :=
    (hτ _).trans (Algebra.TensorProduct.productMap_right_apply α β s)
  have h4 : τ.appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom
      (s ⊗ₜ[Γ(T, ⊤)] (1 : Γ(W, ⊤)))) = a.appTop.hom s :=
    (hτ _).trans (Algebra.TensorProduct.productMap_left_apply α β s)
  rw [h3, h4] at h2
  exact h2

-- Descent of the twisted line. Let `p : W ⟶ T` be a flat and surjective morphism of affine schemes
-- over a field containing a primitive `n`-th root of unity, with `n` invertible, and `c` a cocycle
-- for `p` with values in `ℤ/n`. There are finitely many functions `f_i` and `g_i` on `W` with
-- `∑ f_i g_i = 1` such that the `f_i` are sections of the line twisted by `c` and the `g_i` are
-- sections of the line twisted by the opposite cocycle (`IsSection`).
theorem exists_isSection_family [NeZero n] [Flat p] [Surjective p] (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (c : ContCocycle p (ZMod n)) (t : T ⟶ Spec (.of K)) :
    ∃ (m : ℕ) (f g : Fin m → Γ(W, ⊤)), (∀ i, IsSection ζ c t (f i)) ∧
      (∀ i, IsSection ζ c.neg t (g i)) ∧ ∑ i, f i * g i = 1 := by
  let := p.appTop.hom.toAlgebra
  have hff := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := p)).1
    ⟨inferInstance, inferInstance⟩
  have : Module.FaithfullyFlat Γ(T, ⊤) Γ(W, ⊤) := hff
  obtain ⟨u, hu, hu1, hu'⟩ := exists_unit ζ c t hn hζ
  obtain ⟨v, hv, hv1, hv'⟩ := exists_unit ζ c.neg t hn hζ
  obtain ⟨m, f, g, hf, hg, hfg⟩ :=
    TwistedForm.exists_dual_family (IsRootElt.mul_neg hn hζ hu' hv') hu hv hu1 hv1
  exact ⟨m, f, g, fun i ↦ isSection_of_mem_form hn u hu' _ (hf i),
    fun i ↦ isSection_of_mem_form hn v hv' _ (hg i), hfg⟩

end Affine

end ContCocycle

end AlgebraicGeometry
