/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Ideal.Pure

/-!
# Limits of étale schemes with affine transition morphisms

In a cofiltered diagram of schemes with affine transition morphisms, if every transition morphism
into an object of the diagram is étale and surjective, the projection from the limit to this object
is weakly étale and surjective.
-/

universe u

section DirectedColimit

open TensorProduct

-- A surjective ring homomorphism whose kernel `I` satisfies `x ∈ x I` for every `x ∈ I` is flat.
private lemma RingHom.Flat.of_surjective_of_forall_exists {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hφ : Function.Surjective φ) (h : ∀ x, φ x = 0 → ∃ y, φ y = 0 ∧ x = x * y) :
    φ.Flat := by
  let := φ.toAlgebra
  have h₁ : (RingHom.ker φ).Pure := by
    refine Ideal.Pure.of_inf_eq_mul _ fun J _ ↦ le_antisymm ?_ Ideal.mul_le_inf
    rintro x ⟨hx, hxJ⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    rw [hxy, mul_comm (RingHom.ker φ) J]
    exact Ideal.mul_mem_mul hxJ hy
  have h₂ : Module.Flat S (S ⧸ RingHom.ker φ) := h₁
  let e : (S ⧸ RingHom.ker φ) ≃ₗ[S] T :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S T) hφ).toLinearEquiv
  exact Module.Flat.of_linearEquiv e.symm

namespace Algebra

variable {R A J : Type*} [CommRing R] [CommRing A] [Algebra R A] {C : J → Type*}
  [∀ j, CommRing (C j)] [∀ j, Algebra R (C j)]

-- The `R`-algebra `A`, with homomorphisms `ι j` from `R`-algebras `C j`, is the directed colimit of
-- the `C j`: any two of these algebras map to a third one compatibly with `ι`, every element of `A`
-- comes from one of them, and an element of `C j` that vanishes in `A` vanishes in some `C l` under
-- a homomorphism compatible with `ι`.
private structure IsDirectedColimit (ι : ∀ j, C j →ₐ[R] A) : Prop where
  directed : ∀ j k, ∃ (l : J) (f : C j →ₐ[R] C l) (g : C k →ₐ[R] C l),
    (ι l).comp f = ι j ∧ (ι l).comp g = ι k
  surjective : ∀ a, ∃ (j : J) (c : C j), ι j c = a
  eq_zero : ∀ (j : J) (c : C j), ι j c = 0 → ∃ (l : J) (f : C j →ₐ[R] C l),
    (ι l).comp f = ι j ∧ f c = 0

namespace IsDirectedColimit

variable {ι : ∀ j, C j →ₐ[R] A} (h : IsDirectedColimit ι)

include h

private lemma exists_lift :
    ∀ {n : ℕ} (x : Fin n → A), ∃ (j : J) (y : Fin n → C j), ∀ i, ι j (y i) = x i
  | 0, x => by
    obtain ⟨j, -, -⟩ := h.surjective 0
    exact ⟨j, Fin.elim0, fun i ↦ i.elim0⟩
  | n + 1, x => by
    obtain ⟨j, y, hy⟩ := exists_lift fun i : Fin n ↦ x i.succ
    obtain ⟨k, c, hc⟩ := h.surjective (x 0)
    obtain ⟨l, f, g, hf, hg⟩ := h.directed j k
    refine ⟨l, Fin.cons (g c) fun i ↦ f (y i), fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact (DFunLike.congr_fun hg c).trans hc
    · exact (DFunLike.congr_fun hf (y i)).trans (hy i)

-- A directed colimit of flat algebras over a commutative ring is flat.
private theorem flat [∀ j, Module.Flat R (C j)] : Module.Flat R A := by
  refine .of_forall_isTrivialRelation fun {l f x} hx ↦ ?_
  obtain ⟨j, y, hy⟩ := h.exists_lift x
  obtain ⟨k, g, hg, hg0⟩ := h.eq_zero j (∑ i, f i • y i) (by simpa [map_sum, hy] using hx)
  have h2 : ∑ i, f i • g (y i) = 0 := by simpa [map_sum] using hg0
  obtain ⟨m, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h2
  refine ⟨m, a, fun j ↦ ι k (z j), fun i ↦ ?_, ha⟩
  have h3 : ι k (g (y i)) = x i := (DFunLike.congr_fun hg (y i)).trans (hy i)
  rw [← h3]
  exact (congrArg (ι k) (hz i)).trans (by simp [map_sum])

private lemma exists_tensor (s : A ⊗[R] A) :
    ∃ (j : J) (t : C j ⊗[R] C j), Algebra.TensorProduct.map (ι j) (ι j) t = s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨j, y, hy⟩ := h.exists_lift ![a, b]
    exact ⟨j, y 0 ⊗ₜ y 1, by simp [hy]⟩
  | add s s' hs hs' =>
    obtain ⟨j, t, rfl⟩ := hs
    obtain ⟨k, t', rfl⟩ := hs'
    obtain ⟨l, f, g, hf, hg⟩ := h.directed j k
    refine ⟨l, Algebra.TensorProduct.map f f t + Algebra.TensorProduct.map g g t', ?_⟩
    rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp, hf, hg]

omit h in
private lemma lmul'_map {S S' : Type*} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (f : S →ₐ[R] S') (t : S ⊗[R] S) :
    Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map f f t) =
      f (Algebra.TensorProduct.lmul' R t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s s' hs hs' => rw [map_add, map_add, map_add, map_add, hs, hs']

omit h in
private lemma mul_elem_eq_zero {S : Type*} [CommRing S] [Algebra R S] [FormallyUnramified R S]
    [EssFiniteType R S] (t : S ⊗[R] S) (ht : Algebra.TensorProduct.lmul' R t = 0) :
    t * FormallyUnramified.elem R S = 0 := by
  have h (t : S ⊗[R] S) : t * FormallyUnramified.elem R S =
      Algebra.TensorProduct.lmul' R t ⊗ₜ[R] 1 * FormallyUnramified.elem R S := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have h₁ : a ⊗ₜ[R] b = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b) := by simp
      have h₂ : (a * b) ⊗ₜ[R] (1 : S) = (a ⊗ₜ[R] 1) * (b ⊗ₜ[R] 1) := by simp
      rw [Algebra.TensorProduct.lmul'_apply_tmul, h₁, h₂, mul_assoc,
        FormallyUnramified.one_tmul_mul_elem, mul_assoc]
    | add t₁ t₂ h₁ h₂ => rw [map_add, TensorProduct.add_tmul, add_mul, add_mul, h₁, h₂]
  rw [h, ht, TensorProduct.zero_tmul, zero_mul]

-- A directed colimit of étale algebras over a commutative ring is weakly étale.
private theorem weaklyEtale [∀ j, Algebra.Etale R (C j)] : WeaklyEtale R A where
  flat := h.flat
  flat_lmul' := by
    refine RingHom.Flat.of_surjective_of_forall_exists _ (fun a ↦ ⟨a ⊗ₜ 1, by simp⟩) fun s hs ↦ ?_
    obtain ⟨j, t, rfl⟩ := h.exists_tensor s
    obtain ⟨k, g, hg, hg0⟩ := h.eq_zero j _ ((lmul'_map (ι j) t).symm.trans hs)
    have h₁ : Algebra.TensorProduct.map (ι k) (ι k) (Algebra.TensorProduct.map g g t) =
        Algebra.TensorProduct.map (ι j) (ι j) t := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hg]
    have h₂ := mul_elem_eq_zero (Algebra.TensorProduct.map g g t) ((lmul'_map g t).trans hg0)
    refine ⟨Algebra.TensorProduct.map (ι k) (ι k) (1 - FormallyUnramified.elem R (C k)), ?_, ?_⟩
    · refine (lmul'_map (ι k) _).trans ?_
      rw [map_sub, map_one, FormallyUnramified.lmul_elem, sub_self, map_zero]
    · rw [← h₁, ← map_mul, mul_sub, mul_one, h₂, sub_zero]

omit h in
private lemma mem_map_algHom {S S' : Type*} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (f : S →ₐ[R] S') {m : Ideal R} {c : S} (hc : c ∈ m.map (algebraMap R S)) :
    f c ∈ m.map (algebraMap R S') := by
  have := Ideal.mem_map_of_mem (f : S →+* S') hc
  rwa [Ideal.map_map, f.comp_algebraMap] at this

-- A directed colimit of faithfully flat algebras over a commutative ring is faithfully flat.
private theorem faithfullyFlat [∀ j, Module.FaithfullyFlat R (C j)] :
    Module.FaithfullyFlat R A := by
  have := h.flat
  refine ⟨fun m hm htop ↦ ?_⟩
  have key (a : A) (ha : a ∈ m.map (algebraMap R A)) :
      ∃ (j : J) (c : C j), ι j c = a ∧ c ∈ m.map (algebraMap R (C j)) := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨j, -, -⟩ := h.surjective 0
      exact ⟨j, algebraMap R (C j) r, (ι j).commutes r, Ideal.mem_map_of_mem _ hr⟩
    | zero =>
      obtain ⟨j, -, -⟩ := h.surjective 0
      exact ⟨j, 0, map_zero _, Ideal.zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨j, c, rfl, hc⟩ := ha
      obtain ⟨k, d, rfl, hd⟩ := hb
      obtain ⟨l, f, g, hf, hg⟩ := h.directed j k
      refine ⟨l, f c + g d, ?_, Ideal.add_mem _ (mem_map_algHom f hc) (mem_map_algHom g hd)⟩
      rw [map_add, ← hf, ← hg]
      rfl
    | smul b a _ ha =>
      obtain ⟨j, c, rfl, hc⟩ := ha
      obtain ⟨k, d, rfl⟩ := h.surjective b
      obtain ⟨l, f, g, hf, hg⟩ := h.directed j k
      refine ⟨l, g d * f c, ?_, Ideal.mul_mem_left _ _ (mem_map_algHom f hc)⟩
      rw [map_mul, ← hf, ← hg]
      rfl
  have h1 : (1 : A) ∈ m.map (algebraMap R A) := by
    have : (1 : A) ∈ m • (⊤ : Submodule R A) := by
      rw [htop]
      exact Submodule.mem_top
    rwa [Ideal.smul_top_eq_map] at this
  obtain ⟨j, c, hc, hcm⟩ := key 1 h1
  obtain ⟨k, g, hg, hg0⟩ := h.eq_zero j (c - 1) (by rw [map_sub, hc, map_one, sub_self])
  rw [map_sub, map_one, sub_eq_zero] at hg0
  have h2 : (1 : C k) ∈ m.map (algebraMap R (C k)) := by
    rw [← hg0]
    exact mem_map_algHom g hcm
  refine Module.FaithfullyFlat.submodule_ne_top (R := R) (M := C k) hm ?_
  rw [Ideal.smul_top_eq_map, (Ideal.eq_top_iff_one _).2 h2]
  rfl

end IsDirectedColimit

end Algebra

end DirectedColimit

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace AlgebraicGeometry

-- A morphism of affine schemes given by a weakly étale algebra is weakly étale.
private lemma weaklyEtale_specMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [h : Algebra.WeaklyEtale R S] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R S))) where
  flat := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 h.flat)
  flat_diagonal := by
    have : Flat (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom)) :=
      Flat.SpecMap_iff.2 h.flat_lmul'
    rw [diagonal_SpecMap]
    infer_instance

private lemma weaklyEtale_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine X] [IsAffine Y]
    (h : letI := f.appTop.hom.toAlgebra; Algebra.WeaklyEtale Γ(Y, ⊤) Γ(X, ⊤)) : WeaklyEtale f := by
  let := f.appTop.hom.toAlgebra
  have : WeaklyEtale (Spec.map f.appTop) := weaklyEtale_specMap Γ(Y, ⊤) Γ(X, ⊤)
  have e : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, Scheme.isoSpec_hom_naturality]
  rw [e]
  infer_instance

section Affine

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]

include hc

private lemma weaklyEtale_and_surjective_of_isAffine (t : I)
    (h : ∀ {j} (f : j ⟶ t), Etale (D.map f)) (h' : ∀ {j} (f : j ⟶ t), Surjective (D.map f)) :
    WeaklyEtale (c.π.app t) ∧ Surjective (c.π.app t) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have (i : I) : IsAffine (((Functor.const I).obj c.pt).obj i) := ‹IsAffine c.pt›
  let : Algebra Γ(D.obj t, ⊤) Γ(c.pt, ⊤) := (c.π.app t).appTop.hom.toAlgebra
  let (j : Over t) : Algebra Γ(D.obj t, ⊤) Γ(D.obj j.left, ⊤) := (D.map j.hom).appTop.hom.toAlgebra
  let g {j k : Over t} (f : k ⟶ j) : Γ(D.obj j.left, ⊤) →ₐ[Γ(D.obj t, ⊤)] Γ(D.obj k.left, ⊤) :=
    { (D.map f.left).appTop.hom with
      commutes' := fun a ↦ by
        change (D.map f.left).appTop.hom ((D.map j.hom).appTop.hom a) = (D.map k.hom).appTop.hom a
        rw [← Over.w f, D.map_comp, Scheme.Hom.comp_appTop]
        rfl }
  let ι (j : Over t) : Γ(D.obj j.left, ⊤) →ₐ[Γ(D.obj t, ⊤)] Γ(c.pt, ⊤) :=
    { (c.π.app j.left).appTop.hom with
      commutes' := fun a ↦ by
        change (c.π.app j.left).appTop.hom ((D.map j.hom).appTop.hom a) = (c.π.app t).appTop.hom a
        rw [← c.w j.hom, Scheme.Hom.comp_appTop]
        rfl }
  have hg {j k : Over t} (f : k ⟶ j) : (ι k).comp (g f) = ι j := by
    refine AlgHom.ext fun a ↦ ?_
    change (c.π.app k.left).appTop.hom ((D.map f.left).appTop.hom a) = (c.π.app j.left).appTop.hom a
    rw [← c.w f.left, Scheme.Hom.comp_appTop]
    rfl
  have hι : Algebra.IsDirectedColimit ι := by
    refine ⟨fun j k ↦ ⟨IsCofiltered.min j k, g (IsCofiltered.minToLeft j k),
      g (IsCofiltered.minToRight j k), hg _, hg _⟩, fun a ↦ ?_, fun j b hb ↦ ?_⟩
    · obtain ⟨i, b, hb⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc a
      refine ⟨Over.mk (IsCofiltered.minToRight i t),
        (D.map (IsCofiltered.minToLeft i t)).appTop.hom b, ?_⟩
      refine Eq.trans ?_ hb
      change (c.π.app (IsCofiltered.min i t)).appTop.hom _ = _
      rw [← c.w (IsCofiltered.minToLeft i t), Scheme.Hom.comp_appTop]
      rfl
    · obtain ⟨k, f, hf⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit D c hc j.left b hb
      let f' : Over.mk (f ≫ j.hom) ⟶ j := Over.homMk f
      exact ⟨Over.mk (f ≫ j.hom), g f', hg f', hf⟩
  have het (j : Over t) : Algebra.Etale Γ(D.obj t, ⊤) Γ(D.obj j.left, ⊤) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 (h j.hom)
  have hff (j : Over t) : Module.FaithfullyFlat Γ(D.obj t, ⊤) Γ(D.obj j.left, ⊤) := by
    have := h j.hom
    exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := D.map j.hom)).1
      ⟨inferInstance, h' j.hom⟩
  exact ⟨weaklyEtale_of_isAffine _ hι.weaklyEtale,
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := c.π.app t)).2
      hι.faithfullyFlat).2⟩

end Affine

@[expose] public section

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  (hc : IsLimit c) [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]

include hc in
/-- In a cofiltered diagram with affine transition morphisms, if every transition morphism into `t`
is étale and surjective, the limit projection at `t` is weakly étale and surjective. -/
theorem weaklyEtale_and_surjective_of_isLimit (t : I) (h : ∀ {j} (f : j ⟶ t), Etale (D.map f))
    (h' : ∀ {j} (f : j ⟶ t), Surjective (D.map f)) :
    WeaklyEtale (c.π.app t) ∧ Surjective (c.π.app t) := by
  have key (U : (D.obj t).affineOpens) :
      WeaklyEtale (c.π.app t ∣_ U.1) ∧ Surjective (c.π.app t ∣_ U.1) := by
    have (j : Over t) : IsAffine ((opensDiagram D t U.1).obj j) := U.2.preimage _
    have hres {j : Over t} (f : j ⟶ Over.mk (𝟙 t)) (P : MorphismProperty Scheme.{u}) :
        P ((opensDiagram D t U.1).map f) ↔ P (D.map f.left ∣_ (D.map (𝟙 t) ⁻¹ᵁ U.1)) := by
      rw [← Scheme.Hom.resLE_eq_morphismRestrict]
      refine (D.map f.left).resLE_congr _ rfl ?_ P
      rw [← Scheme.Hom.comp_preimage, ← D.map_comp]
      exact congrArg (fun φ ↦ D.map φ ⁻¹ᵁ U.1) (Over.w f).symm
    have h₁ := weaklyEtale_and_surjective_of_isAffine (opensDiagram D t U.1) (opensCone D c t U.1)
      (isLimitOpensCone D c hc t U.1) (Over.mk (𝟙 t)) (fun {j} f ↦ (hres f @Etale).2 ?_)
      (fun {j} f ↦ (hres f @Surjective).2 ?_)
    · have e : D.map (𝟙 t) ⁻¹ᵁ U.1 = U.1 := by simp
      rw [← Scheme.Hom.resLE_eq_morphismRestrict]
      exact ⟨((c.π.app t).resLE_congr _ e rfl @WeaklyEtale).1 h₁.1,
        ((c.π.app t).resLE_congr _ e rfl @Surjective).1 h₁.2⟩
    · have : IsZariskiLocalAtTarget @Etale := HasRingHomProperty.instIsZariskiLocalAtTarget _
      exact IsZariskiLocalAtTarget.restrict (P := @Etale) (h f.left) _
    · exact IsZariskiLocalAtTarget.restrict (P := @Surjective) (h' f.left) _
  exact ⟨IsZariskiLocalAtTarget.of_iSup_eq_top _ (iSup_affineOpens_eq_top _) fun U ↦ (key U).1,
    IsZariskiLocalAtTarget.of_iSup_eq_top _ (iSup_affineOpens_eq_top _) fun U ↦ (key U).2⟩

end

end AlgebraicGeometry
