/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Curve.GluedChartsProper
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Curve
public import MathlibExt.AlgebraicGeometry.ProperGlobalSections

/-!
# Cocycles on constant families of curves over a local ring

Let `K` be a field containing a primitive `n`-th root of unity, with `n` invertible in `K`. On the
product of a proper curve over `K`, given as the two-chart model of a function field, with the
spectrum of a noetherian local `K`-algebra, a cocycle with values in `ℤ/n` that is a coboundary on
the closed fibre and along a constant section is a coboundary (`isCoboundary_of_curveFamily`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct IntermediateField
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve AlgebraicCurve.CurveModel

namespace AlgebraicGeometry.ContCocycle

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] (t : L)

section Localization

variable (A : Type u) [CommRing A] [Algebra K A]

private lemma exists_incl₀_eq [ht : Fact (t ≠ 0)] (b : chartRing K ({t, t⁻¹} : Set L)) :
    ∃ (m : ℕ) (a : chartRing K ({t} : Set L)), incl₀ K t a = incl₀ K t (tChart K t) ^ m * b := by
  have hb : (b : L) ∈ chartRing K (insert t⁻¹ {t}) := by
    rw [Set.insert_eq, Set.union_comm, ← Set.insert_eq]
    exact b.2
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_chartRing (Set.mem_singleton t) ht.out hb
  exact ⟨m, ⟨_, hm⟩, Subtype.ext (by simp)⟩

private lemma exists_inclInf_eq [ht : Fact (t ≠ 0)] (b : chartRing K ({t, t⁻¹} : Set L)) :
    ∃ (m : ℕ) (a : chartRing K ({t⁻¹} : Set L)),
      inclInf K t a = inclInf K t (tInvChart K t) ^ m * b := by
  have hb : (b : L) ∈ chartRing K (insert t⁻¹⁻¹ {t⁻¹}) := by
    rw [inv_inv]
    exact b.2
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_chartRing (Set.mem_singleton t⁻¹) (inv_ne_zero ht.out) hb
  exact ⟨m, ⟨_, hm⟩, Subtype.ext (by simp)⟩

-- Clearing denominators after a base change.
private lemma exists_map_eq_pow_mul {B B' : Type u} [CommRing B] [Algebra K B] [CommRing B']
    [Algebra K B'] (ρ : B →ₐ[K] B') (x : B) (h : ∀ b : B', ∃ (m : ℕ) (a : B), ρ a = ρ x ^ m * b)
    (r : A ⊗[K] B') : ∃ (m : ℕ) (a : A ⊗[K] B),
      Algebra.TensorProduct.map (AlgHom.id A A) ρ a =
        Algebra.TensorProduct.map (AlgHom.id A A) ρ (1 ⊗ₜ x) ^ m * r := by
  induction r using TensorProduct.inductionOn with
  | add r s hr hs =>
    obtain ⟨m, a, ha⟩ := hr
    obtain ⟨m', a', ha'⟩ := hs
    refine ⟨m + m', (1 ⊗ₜ x) ^ m' * a + (1 ⊗ₜ x) ^ m * a', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, ha']
    ring
  | tmul a b =>
    obtain ⟨m, b', hb'⟩ := h b
    refine ⟨m, a ⊗ₜ b', ?_⟩
    simp [hb', Algebra.TensorProduct.tmul_pow]

end Localization

section Finite

variable [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L]

-- The chart ring is spanned over `K` by the products of powers of the coordinate and finitely many
-- elements.
private lemma exists_finset_span_chartRing : ∃ S : Finset (chartRing K ({t} : Set L)),
    ∀ b, b ∈ Submodule.span K {y | ∃ i : ℕ, ∃ s ∈ S, y = tChart K t ^ i * s} := by
  obtain ⟨S, hS⟩ := (finite_chartRing K t).fg_top
  refine ⟨S, fun b ↦ ?_⟩
  set N := Submodule.span K {y | ∃ i : ℕ, ∃ s ∈ S, y = tChart K t ^ i * s} with hN
  have h1 : ∀ y ∈ N, tChart K t * y ∈ N := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, s, hs, rfl⟩ := hy
      exact Submodule.subset_span ⟨i + 1, s, hs, by ring⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact N.add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact N.smul_mem _ hy
  have h2 : ∀ (c : Algebra.adjoin K ({t} : Set L)), ∀ y ∈ N, c • y ∈ N := by
    rintro ⟨c, hc⟩
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      intro y hy
      obtain rfl : x = t := hx
      exact h1 y hy
    | algebraMap r =>
      intro y hy
      have : (⟨algebraMap K L r, Subalgebra.algebraMap_mem _ r⟩ :
          Algebra.adjoin K ({t} : Set L)) • y = r • y :=
        Subtype.ext (Algebra.smul_def r (y : L)).symm
      rw [this]
      exact N.smul_mem r hy
    | add x y hx hy ihx ihy =>
      intro z hz
      have : (⟨x + y, add_mem hx hy⟩ : Algebra.adjoin K ({t} : Set L)) • z =
          (⟨x, hx⟩ : Algebra.adjoin K ({t} : Set L)) • z +
            (⟨y, hy⟩ : Algebra.adjoin K ({t} : Set L)) • z := by
        rw [← add_smul]
        rfl
      rw [this]
      exact N.add_mem (ihx z hz) (ihy z hz)
    | mul x y hx hy ihx ihy =>
      intro z hz
      have : (⟨x * y, mul_mem hx hy⟩ : Algebra.adjoin K ({t} : Set L)) • z =
          (⟨x, hx⟩ : Algebra.adjoin K ({t} : Set L)) •
            ((⟨y, hy⟩ : Algebra.adjoin K ({t} : Set L)) • z) := by
        rw [← mul_smul]
        rfl
      rw [this]
      exact ihx _ (ihy z hz)
  have hb : b ∈ Submodule.span (Algebra.adjoin K ({t} : Set L)) (S : Set _) := hS ▸ trivial
  induction hb using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨0, y, hy, by simp⟩
  | zero => exact N.zero_mem
  | add y z _ _ hy hz => exact N.add_mem hy hz
  | smul a y _ hy => exact h2 a y hy

-- The base change of the chart ring to a `K`-algebra `A` is spanned over `A` by the products of
-- powers of the coordinate and finitely many elements.
private lemma exists_finset_span_tensor (A : Type u) [CommRing A] [Algebra K A] :
    ∃ S : Finset (A ⊗[K] chartRing K ({t} : Set L)), ∀ r, r ∈ Submodule.span A
      {y | ∃ i : ℕ, ∃ s ∈ S, y = ((1 : A) ⊗ₜ[K] tChart K t) ^ i * s} := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_span_chartRing (K := K) t
  refine ⟨S.image fun s ↦ 1 ⊗ₜ s, fun r ↦ ?_⟩
  induction r using TensorProduct.inductionOn with
  | add r s hr hs => exact Submodule.add_mem _ hr hs
  | tmul a b =>
    have h1 : a ⊗ₜ[K] b = a • ((1 : A) ⊗ₜ[K] b) := by simp [TensorProduct.smul_tmul']
    rw [h1]
    refine Submodule.smul_mem _ _ ?_
    clear h1
    have h2 := hS b
    induction h2 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, s, hs, rfl⟩ := hy
      refine Submodule.subset_span ⟨i, 1 ⊗ₜ s, Finset.mem_image_of_mem _ hs, ?_⟩
      simp [Algebra.TensorProduct.tmul_pow]
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      have : (1 : A) ⊗ₜ[K] (c • y) = (algebraMap K A c) • ((1 : A) ⊗ₜ[K] y) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hy

end Finite

section Constants

variable [Algebra.IsSeparable K⟮t⟯ L] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L]
  [FiniteDimensional K⟮t⁻¹⟯ L] [Algebra.IsSeparable K⟮t⁻¹⟯ L]

-- A pair of functions on the two charts that agree on the overlap is given by an element of `K`.
private lemma exists_eq_algebraMap_of_incl_eq (e₀ : chartRing K ({t} : Set L) →ₐ[K] K)
    (b₁ : chartRing K ({t} : Set L)) (b₂ : chartRing K ({t⁻¹} : Set L))
    (h : incl₀ K t b₁ = inclInf K t b₂) :
    ∃ a : K, algebraMap K _ a = b₁ ∧ algebraMap K _ a = b₂ := by
  obtain ⟨d₁, hd₁⟩ := (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (X := X₀ K t)).surjective
    fun _ ↦ (Scheme.ΓSpecIso (.of _)).inv.hom b₁
  obtain ⟨d₂, hd₂⟩ := (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (X := XInf K t)).surjective
    fun _ ↦ (Scheme.ΓSpecIso (.of _)).inv.hom b₂
  have hw : f₀ K t ≫ d₁ = fInf K t ≫ d₂ := by
    apply (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).injective
    funext i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp, hd₁, hd₂]
    have h₁ : (f₀ K t).appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom b₁) =
        (Scheme.ΓSpecIso (.of _)).inv.hom (incl₀ K t b₁) :=
      congrArg (fun φ ↦ φ.hom b₁) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (incl₀ K t).toRingHom)).symm
    have h₂ : (fInf K t).appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom b₂) =
        (Scheme.ΓSpecIso (.of _)).inv.hom (inclInf K t b₂) :=
      congrArg (fun φ ↦ φ.hom b₂) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (inclInf K t).toRingHom)).symm
    exact h₁.trans ((congrArg _ h).trans h₂.symm)
  let d : glued K t ⟶ _ := pushout.desc d₁ d₂ hw
  have h₁ : ι₀ K t ≫ d = d₁ := pushout.inl_desc _ _ _
  have h₂ : ιInf K t ≫ d = d₂ := pushout.inr_desc _ _ _
  have hs : (Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫ ι₀ K t) ≫ gluedToBase K t = 𝟙 _ := by
    rw [Category.assoc, ι₀_gluedToBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : e₀.toRingHom.comp (algebraMap K (chartRing K ({t} : Set L))) = RingHom.id K :=
      e₀.comp_algebraMap
    rw [this, CommRingCat.ofHom_id, Spec.map_id]
  have := isIso_appTop_of_isIntegral_of_universallyClosed (gluedToBase K t) _ hs
  obtain ⟨a, ha⟩ : ∃ a, constFn (gluedToBase K t) a =
      AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} d ⟨⟩ :=
    ((ConcreteCategory.isIso_iff_bijective _).1 this).2 _
  refine ⟨a, ?_, ?_⟩
  · apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of _)).inv).injective
    refine Eq.trans ?_ (congrFun hd₁ ⟨⟩)
    rw [← h₁, AffineSpace.toSpecMvPolyIntEquiv_comp, ← ha]
    refine Eq.trans ?_ (constFn_comp _ _ _)
    rw [ι₀_gluedToBase, constFn_specMap]
  · apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of _)).inv).injective
    refine Eq.trans ?_ (congrFun hd₂ ⟨⟩)
    rw [← h₂, AffineSpace.toSpecMvPolyIntEquiv_comp, ← ha]
    refine Eq.trans ?_ (constFn_comp _ _ _)
    rw [ιInf_gluedToBase, constFn_specMap]

-- A pair of functions on the base changes of the two charts to a `K`-algebra `A` that agree on the
-- overlap is given by an element of `A`.
private lemma exists_eq_algebraMap_of_map_eq (e₀ : chartRing K ({t} : Set L) →ₐ[K] K)
    (A : Type u) [CommRing A] [Algebra K A]
    (r₁ : A ⊗[K] chartRing K ({t} : Set L)) (r₂ : A ⊗[K] chartRing K ({t⁻¹} : Set L))
    (h : Algebra.TensorProduct.map (AlgHom.id A A) (incl₀ K t) r₁ =
      Algebra.TensorProduct.map (AlgHom.id A A) (inclInf K t) r₂) :
    ∃ a : A, algebraMap A _ a = r₁ ∧ algebraMap A _ a = r₂ := by
  let δ : (chartRing K ({t} : Set L) × chartRing K ({t⁻¹} : Set L)) →ₗ[K]
      chartRing K ({t, t⁻¹} : Set L) :=
    (incl₀ K t).toLinearMap ∘ₗ LinearMap.fst K _ _ -
      (inclInf K t).toLinearMap ∘ₗ LinearMap.snd K _ _
  let ι : K →ₗ[K] (chartRing K ({t} : Set L) × chartRing K ({t⁻¹} : Set L)) :=
    (Algebra.linearMap K _).prod (Algebra.linearMap K _)
  have hex : Function.Exact ι δ := by
    rintro ⟨b₁, b₂⟩
    constructor
    · intro hb
      obtain ⟨a, ha₁, ha₂⟩ := exists_eq_algebraMap_of_incl_eq t e₀ b₁ b₂ (sub_eq_zero.1 hb)
      exact ⟨a, Prod.ext ha₁ ha₂⟩
    · rintro ⟨a, ha⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
      exact sub_eq_zero.2 (((incl₀ K t).commutes a).trans ((inclInf K t).commutes a).symm)
  have hex' := Module.Flat.lTensor_exact A hex
  let e := TensorProduct.prodRight K K A (chartRing K ({t} : Set L)) (chartRing K ({t⁻¹} : Set L))
  have h1 : ∀ x, (δ.lTensor A) x =
      Algebra.TensorProduct.map (AlgHom.id A A) (incl₀ K t) (e x).1 -
        Algebra.TensorProduct.map (AlgHom.id A A) (inclInf K t) (e x).2 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, Prod.fst_add, Prod.snd_add, map_add, map_add]
      abel
    | tmul a b => simp [δ, e]
  obtain ⟨y, hy⟩ := (hex' (e.symm (r₁, r₂))).1 (by
    rw [h1, LinearEquiv.apply_symm_apply, h, sub_self])
  have h2 : ∀ y : A ⊗[K] K, e ((ι.lTensor A) y) =
      (algebraMap A _ (TensorProduct.rid K A y), algebraMap A _ (TensorProduct.rid K A y)) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]; rfl
    | tmul a b =>
      simp only [ι, e, LinearMap.lTensor_tmul, LinearMap.prod_apply,
        TensorProduct.prodRight_tmul, TensorProduct.rid_tmul]
      refine Prod.ext ?_ ?_ <;>
      · change a ⊗ₜ[K] algebraMap K _ b = (b • a) ⊗ₜ[K] 1
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have h3 := h2 y
  rw [hy, LinearEquiv.apply_symm_apply] at h3
  exact ⟨_, (Prod.ext_iff.1 h3).1.symm, (Prod.ext_iff.1 h3).2.symm⟩

end Constants

section Square

variable [Fact (t ≠ 0)]

-- The gluing square of the two charts is cartesian.
private lemma isPullback_glued : IsPullback (f₀ K t) (fInf K t) (ι₀ K t) (ιInf K t) := by
  let e : XOverlap K t ⟶ pullback (ι₀ K t) (ιInf K t) :=
    pullback.lift (f₀ K t) (fInf K t) (glue_condition K t)
  have h₁ : e ≫ pullback.fst (ι₀ K t) (ιInf K t) = f₀ K t := pullback.lift_fst _ _ _
  have : IsOpenImmersion (e ≫ pullback.fst (ι₀ K t) (ιInf K t)) := by rw [h₁]; infer_instance
  have : IsOpenImmersion e := .of_comp e (pullback.fst (ι₀ K t) (ιInf K t))
  have : Surjective e := by
    refine ⟨fun y ↦ ?_⟩
    have h : ι₀ K t (pullback.fst (ι₀ K t) (ιInf K t) y) =
        ιInf K t (pullback.snd (ι₀ K t) (ιInf K t) y) :=
      congrArg (fun φ : pullback (ι₀ K t) (ιInf K t) ⟶ _ ↦ φ y) pullback.condition
    obtain ⟨k, fi, fj, x, hx, hx'⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
      (F := span (f₀ K t) (fInf K t)) (i := WalkingSpan.left) (j := WalkingSpan.right)).1 h
    have key : ∃ x' : XOverlap K t, f₀ K t x' = pullback.fst (ι₀ K t) (ιInf K t) y := by
      match k, fi, fj, x, hx with
      | none, fi, _, x, hx =>
        obtain rfl := Subsingleton.elim fi WalkingSpan.Hom.fst
        exact ⟨x, hx⟩
      | some .left, _, fj, _, _ => exact (nomatch fj)
      | some .right, fi, _, _, _ => exact (nomatch fi)
    obtain ⟨x', hx'⟩ := key
    refine ⟨x', (pullback.fst (ι₀ K t) (ιInf K t)).isOpenEmbedding.injective ?_⟩
    rw [← hx']
    exact congrArg (fun φ : XOverlap K t ⟶ _ ↦ φ x') h₁
  have : Epi e.base := (TopCat.epi_iff_surjective _).2 e.surjective
  have : IsIso e := IsOpenImmersion.isIso e
  exact .of_iso_pullback ⟨glue_condition K t⟩ (asIso e) h₁ (pullback.lift_snd _ _ _)

end Square

section Tensor

variable (A : Type u) [CommRing A] [Algebra K A]

-- The spectrum of a base change is a fibre product.
private lemma isPullback_specMap_tensor (B : Type u) [CommRing B] [Algebra K B] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A)
      (B := B)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B))))
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K A B)).flip

variable {A} [Fact (t ≠ 0)] {Z : Scheme.{u}} {zC : Z ⟶ glued K t} {zA : Z ⟶ Spec (.of A)}

-- The chart of a constant family of curves given by a chart of the curve.
private lemma exists_chart (H : IsPullback zC zA (gluedToBase K t)
    (Spec.map (CommRingCat.ofHom (algebraMap K A)))) {B : Type u} [CommRing B] [Algebra K B]
    (ι : Spec (.of B) ⟶ glued K t)
    (hι : ι ≫ gluedToBase K t = Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    ∃ j : Spec (.of (A ⊗[K] B)) ⟶ Z,
      j ≫ zA = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A)
        (B := B)).toRingHom)) j ι zC := by
  have h₁ := isPullback_specMap_tensor (K := K) A B
  let j : Spec (.of (A ⊗[K] B)) ⟶ Z := H.lift
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A)
      (B := B)).toRingHom) ≫ ι) (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B)))) (by
        rw [Category.assoc, hι, h₁.w])
  refine ⟨j, H.lift_snd _ _ _, ?_⟩
  have h₂ : j ≫ zA = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B))) := H.lift_snd _ _ _
  rw [← h₂, ← hι] at h₁
  exact IsPullback.of_bot h₁ (H.lift_fst _ _ _).symm H

omit [Fact (t ≠ 0)] in
private lemma specMap_includeRight_comp {B B' : Type u} [CommRing B] [Algebra K B] [CommRing B']
    [Algebra K B'] (ρ : B →ₐ[K] B') :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A)
      (B := B')).toRingHom) ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A A) ρ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A)
        (B := B)).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2

omit [Fact (t ≠ 0)] in
private lemma specMap_map_comp_algebraMap {B B' : Type u} [CommRing B] [Algebra K B] [CommRing B']
    [Algebra K B'] (ρ : B →ₐ[K] B') :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A A) ρ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B))) =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] B'))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (Algebra.TensorProduct.map (AlgHom.id A A) ρ).comp_algebraMap

-- The square of the two charts of a constant family of curves is cartesian.
private lemma isPullback_charts (H : IsPullback zC zA (gluedToBase K t)
    (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    {j₁ : Spec (.of (A ⊗[K] chartRing K ({t} : Set L))) ⟶ Z}
    {j₂ : Spec (.of (A ⊗[K] chartRing K ({t⁻¹} : Set L))) ⟶ Z}
    (hj₁ : j₁ ≫ zA = Spec.map (CommRingCat.ofHom (algebraMap A _)))
    (hj₂ : j₂ ≫ zA = Spec.map (CommRingCat.ofHom (algebraMap A _)))
    (P₁ : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K)
      (A := A) (B := chartRing K ({t} : Set L))).toRingHom)) j₁ (ι₀ K t) zC)
    (P₂ : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K)
      (A := A) (B := chartRing K ({t⁻¹} : Set L))).toRingHom)) j₂ (ιInf K t) zC) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A A) (incl₀ K t)).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A A) (inclInf K t)).toRingHom)) j₁ j₂ := by
  have h₃ := isPullback_specMap_tensor (K := K) A (chartRing K ({t, t⁻¹} : Set L))
  have h₁ := isPullback_specMap_tensor (K := K) A (chartRing K ({t} : Set L))
  have e : f₀ K t ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L)))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t, t⁻¹} : Set L)))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  rw [← e, ← specMap_map_comp_algebraMap (incl₀ K t)] at h₃
  have s₁ := IsPullback.of_bot h₃ (specMap_includeRight_comp (incl₀ K t)) h₁
  have s₂ := s₁.paste_horiz (isPullback_glued t).flip
  have hc : Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id A A) (inclInf K t)).toRingHom) ≫ j₂ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A A) (incl₀ K t)).toRingHom) ≫ j₁ := by
    apply H.hom_ext
    · rw [Category.assoc, Category.assoc, ← P₁.w, ← P₂.w, ← Category.assoc, ← Category.assoc,
        ← specMap_includeRight_comp, ← specMap_includeRight_comp, Category.assoc, Category.assoc]
      congr 1
      exact (glue_condition K t).symm
    · rw [Category.assoc, Category.assoc, hj₁, hj₂, specMap_map_comp_algebraMap,
        specMap_map_comp_algebraMap]
  rw [show fInf K t = Spec.map (CommRingCat.ofHom (inclInf K t).toRingHom) from rfl,
    specMap_includeRight_comp, P₁.w] at s₂
  exact (IsPullback.of_right s₂ hc P₂).flip

end Tensor

section Family

variable [Algebra.IsSeparable K⟮t⟯ L] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L]
  [FiniteDimensional K⟮t⁻¹⟯ L] [Algebra.IsSeparable K⟮t⁻¹⟯ L]
  {A : Type u} [CommRing A] [Algebra K A] {Z : Scheme.{u}} {zC : Z ⟶ glued K t}
  {zA : Z ⟶ Spec (.of A)}

-- Constant families of curves. Let `K` be a field containing a primitive `n`-th root of unity, with
-- `n` invertible in `K`, `L` a field that is finite and separable over `K(t)` and over `K(t⁻¹)` for
-- a nonzero element `t`, and `Z` the product of the two-chart model of `L` with the spectrum of a
-- noetherian local `K`-algebra. A cocycle with values in `ℤ/n` for an affine, flat and surjective
-- morphism to `Z` is a coboundary if it is one on the closed fibre and along the constant section
-- given by a rational point of the chart where `t` is regular.
theorem isCoboundary_of_curveFamily [IsNoetherianRing A] [IsLocalRing A]
    (H : IsPullback zC zA (gluedToBase K t) (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (e₀ : chartRing K ({t} : Set L) →ₐ[K] K) {n : ℕ} [NeZero n] {ζ : K} {W : Scheme.{u}}
    {p : W ⟶ Z} [Flat p] [Surjective p] [IsAffineHom p] {c : ContCocycle p (ZMod n)}
    (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (h₀ : ∀ s : Spec (.of A) ⟶ Z, s ≫ zA = 𝟙 _ →
      s ≫ zC = Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫
        Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫ ι₀ K t → c.TrivialOn s)
    (h : c.TrivialOn (pullback.fst zA (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))))) : c.IsCoboundary := by
  obtain ⟨j₁, hj₁, P₁⟩ := exists_chart t H (ι₀ K t) (ι₀_gluedToBase K t)
  obtain ⟨j₂, hj₂, P₂⟩ := exists_chart t H (ιInf K t) (ιInf_gluedToBase K t)
  have : IsOpenImmersion j₁ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) P₁ inferInstance
  have : IsOpenImmersion j₂ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) P₂ inferInstance
  obtain ⟨S, hS⟩ := exists_finset_span_tensor (K := K) t A
  let y₀ : A ⊗[K] chartRing K ({t} : Set L) →ₐ[A] A :=
    Algebra.TensorProduct.lift (AlgHom.id A A) ((Algebra.ofId K A).comp e₀) fun _ _ ↦ .all _ _
  refine ContCocycle.isCoboundary_of_twoCharts hn hζ
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) hj₁ hj₂ (fun x ↦ ?_)
    (isPullback_charts t H hj₁ hj₂ P₁ P₂) (x₁ := 1 ⊗ₜ tChart K t) (x₂ := 1 ⊗ₜ tInvChart K t) ?_
    (exists_map_eq_pow_mul A (incl₀ K t) _ (exists_incl₀_eq t))
    (exists_map_eq_pow_mul A (inclInf K t) _ (exists_inclInf_eq t)) S hS
    (exists_eq_algebraMap_of_map_eq t e₀ A) y₀ (h₀ _ ?_ ?_) h
  · refine (mem_range_ι₀_or_mem_range_ιInf K t (zC x)).imp ?_ ?_
    · rintro ⟨y, hy⟩
      obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
      refine ⟨P₁.isoPullback.inv w, ?_⟩
      rw [← hw, ← Scheme.Hom.comp_apply, P₁.isoPullback_inv_snd]
    · rintro ⟨y, hy⟩
      obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
      refine ⟨P₂.isoPullback.inv w, ?_⟩
      rw [← hw, ← Scheme.Hom.comp_apply, P₂.isoPullback_inv_snd]
  · have ht : incl₀ K t (tChart K t) * inclInf K t (tInvChart K t) = 1 := by
      apply Subtype.ext
      have : t ≠ 0 := Fact.out
      simp [this]
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ht, AlgHom.id_apply, one_mul]
    rfl
  · rw [Category.assoc, hj₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : y₀.toRingHom.comp (algebraMap A _) = RingHom.id A := y₀.comp_algebraMap
    rw [this, CommRingCat.ofHom_id, Spec.map_id]
  · rw [Category.assoc, ← P₁.w, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext b
    simp [y₀, Algebra.ofId_apply]

end Family

end AlgebraicGeometry.ContCocycle
