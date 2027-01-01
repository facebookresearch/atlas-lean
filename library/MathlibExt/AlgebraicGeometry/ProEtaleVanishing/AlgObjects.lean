/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.NisnevichNbhd
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.MVSquare
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.HenselianIntegral
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.IdempotentColimit
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.SeparableClosure

/-!
# Affine objects given by weakly étale algebras

Objects `algObj V iso B hB` of the pro-étale site for a weakly étale algebra `B` over the ring of an
affine object `V`, clopen descent for classes on them, and continuity along idempotent
neighbourhoods.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- An algebraic extension of a separably closed field is separably closed.
theorem isSepClosed_of_isAlgebraic (k κ : Type*) [Field k] [Field κ] [Algebra k κ] [IsSepClosed k]
    [Algebra.IsAlgebraic k κ] : IsSepClosed κ := by
  refine IsSepClosed.of_exists_root _ fun p hp hirr hsep ↦ ?_
  have : Fact (Irreducible p) := ⟨hirr⟩
  let L := AdjoinRoot p
  let x := AdjoinRoot.root p
  have : Module.Finite κ L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Algebra.IsAlgebraic κ L := Algebra.IsAlgebraic.of_finite κ L
  · have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.trans k κ L
    have h1 : IsPurelyInseparable k L := by
      rw [← separableClosure.eq_bot_iff]
      exact IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _
    have h2 : IsPurelyInseparable κ L := IsPurelyInseparable.tower_top k κ L
    have hx : IsSeparable κ x := by
      have h3 : minpoly κ x ∣ p := minpoly.dvd κ x (AdjoinRoot.aeval_eq p ▸ AdjoinRoot.mk_self)
      exact hsep.of_dvd h3
    obtain ⟨y, hy⟩ := IsPurelyInseparable.inseparable κ x hx
    refine ⟨y, (AdjoinRoot.of p).injective ?_⟩
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    have h4 : Polynomial.aeval x p = 0 := AdjoinRoot.aeval_eq p ▸ AdjoinRoot.mk_self
    rw [← hy] at h4
    exact h4

-- The statement that henselian local rings over separably closed fields whose residue field has
-- transcendence degree `≤ e` have no pro-étale cohomology with coefficients `ℤ/ℓ` above `e`.
def VanishHensel (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) : Prop :=
  ∀ ⦃S : Scheme.{u}⦄ ⦃V : S.ProEt⦄ ⦃A : Type u⦄ [CommRing A] [HenselianLocalRing A]
    (_ : (toScheme S).obj V ≅ Spec (.of A)) (k' : Type u) [Field k'] [IsSepClosed k']
    [Algebra k' A], (ℓ : k') ≠ 0 → Algebra.trdeg k' (IsLocalRing.ResidueField A) ≤ e →
      ∀ ⦃m : ℕ⦄, e < m → ∀ y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj V)
        (contSheaf S (ZMod ℓ)) m, y = 0

theorem vanishHensel_zero (ℓ : ℕ) [Fact ℓ.Prime] : VanishHensel.{u} ℓ 0 := by
  intro S V A _ _ iso k' _ _ _ hℓ htr m hm y
  have h0 : Algebra.trdeg k' (IsLocalRing.ResidueField A) = 0 := le_antisymm (by exact_mod_cast htr)
    zero_le
  have : Algebra.IsAlgebraic k' (IsLocalRing.ResidueField A) := trdeg_eq_zero_iff.1 h0
  have : IsSepClosed (IsLocalRing.ResidueField A) :=
    isSepClosed_of_isAlgebraic k' (IsLocalRing.ResidueField A)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact eq_zero_of_henselian _ iso y

-- The object of the pro-étale site given by a weakly étale algebra over the ring of an affine
-- object.
noncomputable def algObj {S : Scheme.{u}} (V : S.ProEt) {A : Type u} [CommRing A]
    (iso : (toScheme S).obj V ≅ Spec (.of A)) (B : Type u) [CommRing B] [Algebra A B]
    (hB : Algebra.WeaklyEtale A B) : S.ProEt :=
  overObj V (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ iso.inv) (by
    rw [MorphismProperty.cancel_right_of_respectsIso @WeaklyEtale, weaklyEtale_SpecMap_iff]
    exact hB)

-- An element of a local ring whose residue is transcendental generates a rational function field
-- inside the ring.
theorem exists_ratFunc_ringHom {A : Type u} [CommRing A] [IsLocalRing A] (k' : Type u) [Field k']
    [Algebra k' A] (t : A) (ht : Transcendental k' (IsLocalRing.residue A t)) :
    ∃ φ : RatFunc k' →+* A, φ.comp (algebraMap k' (RatFunc k')) = algebraMap k' A ∧
      φ RatFunc.X = t := by
  let f := (Polynomial.aeval t : Polynomial k' →ₐ[k'] A).toRingHom
  have hunit : ∀ p : nonZeroDivisors (Polynomial k'), IsUnit (f p) := by
    rintro ⟨p, hp⟩
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have h1 : IsLocalRing.residue A (f p) = Polynomial.aeval (IsLocalRing.residue A t) p :=
      (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom k' A (IsLocalRing.ResidueField A)) t p).symm
    rw [h1]
    exact fun h0 ↦ ht ⟨p, hp0, h0⟩
  refine ⟨IsLocalization.lift (M := nonZeroDivisors (Polynomial k')) (S := RatFunc k') hunit,
    ?_, ?_⟩
  · ext c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k'),
      IsLocalization.lift_eq]
    exact (Polynomial.aeval t).commutes c
  · rw [← RatFunc.algebraMap_X, IsLocalization.lift_eq]
    exact Polynomial.aeval_X t

-- A separable closure is weakly étale.
theorem weaklyEtale_separableClosure (K : Type u) [Field K] :
    Algebra.WeaklyEtale K (SeparableClosure K) := by
  refine ⟨inferInstance, flat_lmul'_of_finite_descent fun {l} b ↦ ?_⟩
  classical
  choose S hS using fun i ↦ TensorProduct.exists_finset (b i)
  let T : Finset (SeparableClosure K) :=
    Finset.univ.biUnion fun i ↦ (S i).image Prod.fst ∪ (S i).image Prod.snd
  let F : IntermediateField K (SeparableClosure K) := IntermediateField.adjoin K (T : Set _)
  have hFfin : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsSeparable.isSeparable K x).isIntegral
  have hFsep : Algebra.IsSeparable K F :=
    Algebra.isSeparable_tower_bot_of_isSeparable K F (SeparableClosure K)
  have : Algebra.FiniteType K F := inferInstance
  have : Algebra.FinitePresentation K F := Algebra.FinitePresentation.of_finiteType.1 this
  have hFet : Algebra.Etale K F := ⟨Algebra.FormallyEtale.of_isSeparable K F, inferInstance⟩
  have hmem : ∀ i, ∀ p ∈ S i, p.1 ∈ F ∧ p.2 ∈ F := fun i p hp ↦
    ⟨IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩),
     IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩)⟩
  refine ⟨F, inferInstance, inferInstance, F.val, ?_, fun i ↦ ?_⟩
  · have h1 := Algebra.WeaklyEtale.flat_lmul' K F
    have h2 : (F.val : F →+* SeparableClosure K).Flat := by
      let _ := (F.val : F →+* SeparableClosure K).toAlgebra
      exact @Module.Flat.of_free F (SeparableClosure K) _ _ _ (Module.Free.of_divisionRing F _)
    exact h1.comp h2
  · refine ⟨∑ p ∈ (S i).attach, (⟨p.1.1, (hmem i p.1 p.2).1⟩ : F) ⊗ₜ
      (⟨p.1.2, (hmem i p.1 p.2).2⟩ : F), ?_⟩
    rw [map_sum, hS i, ← Finset.sum_attach (S i) (fun p ↦ p.1 ⊗ₜ[K] p.2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul]
    rfl

theorem weaklyEtale_tensor_separableClosure (K : Type u) [Field K] (A : Type u) [CommRing A]
    [Algebra K A] : Algebra.WeaklyEtale A (A ⊗[K] SeparableClosure K) := by
  have := weaklyEtale_separableClosure K
  infer_instance

theorem trdeg_ratFunc (k' : Type u) [Field k'] : Algebra.trdeg k' (RatFunc k') = 1 := by
  rw [trdeg_fractionRing_eq (D := Polynomial k'), Polynomial.trdeg_of_isDomain]

-- The residue field has transcendence degree one less over `k'(t)` than over `k'`.
theorem trdeg_residueField_ratFunc {A : Type u} [CommRing A] [IsLocalRing A] (k' : Type u)
    [Field k'] [Algebra (RatFunc k') A] [Algebra k' A] [IsScalarTower k' (RatFunc k') A] {e : ℕ}
    (htr : Algebra.trdeg k' (IsLocalRing.ResidueField A) = ((e + 1 : ℕ) : Cardinal)) :
    Algebra.trdeg (RatFunc k') (IsLocalRing.ResidueField A) = e := by
  have : FaithfulSMul k' (RatFunc k') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul (RatFunc k') (IsLocalRing.ResidueField A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have h1 := trdeg_add_eq k' (RatFunc k') (A := IsLocalRing.ResidueField A)
  rw [trdeg_ratFunc, htr] at h1
  have hlt : Algebra.trdeg (RatFunc k') (IsLocalRing.ResidueField A) < Cardinal.aleph0 := by
    have h2 : Algebra.trdeg (RatFunc k') (IsLocalRing.ResidueField A) ≤ ((e + 1 : ℕ) : Cardinal) :=
      h1 ▸ le_add_self
    exact h2.trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
  rw [hn] at h1 ⊢
  have h3 : ((1 + n : ℕ) : Cardinal) = ((e + 1 : ℕ) : Cardinal) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact h1
  have h4 := Nat.cast_injective h3
  congr 1
  omega

section Clopen

variable {S : Scheme.{u}}

-- Sections over a cover by pairwise disjoint open subobjects are families of sections.
theorem bijective_sections_of_disjoint {W : S.ProEt} {ι : Type u}
    (O : ι → ((toScheme S).obj W).Opens) (hcov : ∀ w, ∃ i, w ∈ O i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (G : Sheaf (ProEt.topology S) Ab.{u + 1}) :
    Function.Bijective fun (s : G.obj.obj (op W)) (i : ι) ↦ G.obj.map (restrictι W (O i)).op s := by
  have hG : Presieve.IsSheaf (ProEt.topology S) (G.obj ⋙ forget Ab.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget Ab.{u + 1})).1 G.property)
  have hmem := ofArrows_mem_topology_of_isOpenMap (fun i ↦ restrictObj W (O i))
    (fun i ↦ restrictι W (O i)) (fun i ↦ (O i).ι.isOpenEmbedding.isOpenMap)
    fun w ↦ by
      obtain ⟨i, hi⟩ := hcov w
      exact ⟨i, ⟨w, hi⟩, rfl⟩
  have h1 := (Presieve.isSheafFor_iff_generate _).2 (hG _ hmem)
  rw [Presieve.isSheafFor_arrows_iff] at h1
  have hcomp : ∀ x : ∀ i, G.obj.obj (op (restrictObj W (O i))),
      Presieve.Arrows.Compatible (G.obj ⋙ forget Ab.{u + 1}) (fun i ↦ restrictι W (O i)) x := by
    intro x i j Z a b hab
    by_cases hij : i = j
    · subst hij
      have h2 : Mono (restrictι W (O i)) :=
        mono_of_isOpenImmersion _ (inferInstanceAs (IsOpenImmersion (O i).ι))
      rw [cancel_mono] at hab
      rw [hab]
    · have h2 : IsEmpty Z.left := by
        refine ⟨fun z ↦ ?_⟩
        have h3 := congrArg (fun φ ↦ (toScheme S).map φ z) hab
        simp only [Functor.map_comp, Scheme.Hom.comp_apply] at h3
        have h4 : (toScheme S).map (restrictι W (O i)) ((toScheme S).map a z) ∈ O i :=
          ((toScheme S).map a z).2
        have h5 : (toScheme S).map (restrictι W (O j)) ((toScheme S).map b z) ∈ O j :=
          ((toScheme S).map b z).2
        rw [h3] at h4
        have h6 : (toScheme S).map (restrictι W (O j)) ((toScheme S).map b z) ∈ O i ⊓ O j :=
          ⟨h4, h5⟩
        rw [disjoint_iff.1 (hdisj i j hij)] at h6
        exact h6
      have h3 : ∀ s : G.obj.obj (op Z), s = 0 := fun s ↦
        section_eq_zero.{u + 1} _ G ⊥ (ProEt.bot_mem_topology Z) s fun _ _ h ↦ h.elim
      exact (h3 _).trans (h3 _).symm
  refine ⟨fun s t hst ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, -, hr⟩ := h1 (fun i ↦ G.obj.map (restrictι W (O i)).op s) (hcomp _)
    rw [hr s fun i ↦ rfl, hr t fun i ↦ (congrFun hst i).symm]
  · obtain ⟨r, hr, -⟩ := h1 x (hcomp x)
    exact ⟨r, funext hr⟩

-- A class vanishing on each member of a finite cover by pairwise disjoint open subobjects vanishes.
theorem eq_zero_of_disjoint_cover {W : S.ProEt} {ι : Type u} [Finite ι]
    (O : ι → ((toScheme S).obj W).Opens) (hcov : ∀ w, ∃ i, w ∈ O i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (F : Sheaf (ProEt.topology S) Ab.{u + 1})
    {q : ℕ} (x : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q)
    (hx : ∀ i, res.{u + 1} _ F (restrictι W (O i)) x = 0) : x = 0 :=
  eq_zero_of_bijective_sections.{u + 1} _ F (fun i ↦ restrictι W (O i))
    (bijective_sections_of_disjoint O hcov hdisj) x hx

theorem res_eq_zero_of_range_subset' {Y V : S.ProEt} (P : ((toScheme S).obj Y).Opens)
    (F : Sheaf (ProEt.topology S) Ab.{u + 1}) {q : ℕ}
    {y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj Y) F q}
    (hy : res.{u + 1} _ F (restrictι Y P) y = 0) (f : V ⟶ Y)
    (hf : Set.range ((toScheme S).map f) ⊆ P) : res.{u + 1} _ F f y = 0 := by
  have hr : Set.range ((toScheme S).map f) ⊆ Set.range ((toScheme S).map (restrictι Y P)) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨_, hf ⟨v, rfl⟩⟩, rfl⟩
  rw [← liftOpen_fac (restrictι Y P) (inferInstanceAs (IsOpenImmersion P.ι)) f hr, res_comp]
  exact (congrArg _ hy).trans (map_zero _)

theorem res_eq_zero_of_isEmpty' {U V : S.ProEt} (f : U ⟶ V)
    (hU : IsEmpty ((toScheme S).obj U)) (F : Sheaf (ProEt.topology S) Ab.{u + 1}) {q : ℕ}
    (x : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj V) F q) :
    res.{u + 1} _ F f x = 0 := by
  have hU' : IsEmpty U.left := hU
  have h1 : 𝟙 ((freeSheaf.{u + 1} (ProEt.topology S)).obj U) = 0 := by
    apply (freeSheafHomEquiv.{u + 1} _ U _).injective
    rw [freeSheafHomEquiv_zero]
    exact section_eq_zero.{u + 1} _ _ ⊥ (ProEt.bot_mem_topology U) _ fun _ _ h ↦ h.elim
  have h2 : res.{u + 1} _ F f x = pull (𝟙 _) (res.{u + 1} _ F f x) := (pull_id _).symm
  rw [h2, h1, pull_zero_map]

end Clopen

section Idempotents

variable {S : Scheme.{u}} {V : S.ProEt} {A : Type u} [CommRing A]
  (iso : (toScheme S).obj V ≅ Spec (.of A)) {B : Type u} [CommRing B] [Algebra A B]
  (hB : Algebra.WeaklyEtale A B) (F : Sheaf (ProEt.topology S) Ab.{u + 1}) {q : ℕ}
  (x : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (algObj V iso B hB)) F q)

-- Vanishing on two complementary clopens.
theorem res_basicOpen_add_eq_zero {c₁ c₂ : B} (h12 : c₁ * c₂ = 0)
    (hx₁ : res.{u + 1} _ F (restrictι (algObj V iso B hB) (PrimeSpectrum.basicOpen (R := B) c₁))
      x = 0)
    (hx₂ : res.{u + 1} _ F (restrictι (algObj V iso B hB) (PrimeSpectrum.basicOpen (R := B) c₂))
      x = 0) :
    res.{u + 1} _ F (restrictι (algObj V iso B hB) (PrimeSpectrum.basicOpen (R := B) (c₁ + c₂)))
      x = 0 := by
  let W := algObj V iso B hB
  let D := PrimeSpectrum.basicOpen (R := B) (c₁ + c₂)
  let ι₀ := restrictι W D
  let O : ULift.{u} Bool → ((toScheme S).obj (restrictObj W D)).Opens := fun i ↦
    (toScheme S).map ι₀ ⁻¹ᵁ cond i.down (PrimeSpectrum.basicOpen (R := B) c₁)
      (PrimeSpectrum.basicOpen (R := B) c₂)
  have hcov : ∀ w, ∃ i, w ∈ O i := by
    intro w
    have hw : ((toScheme S).map ι₀ w : PrimeSpectrum B) ∈ D := w.2
    by_cases h1 : c₁ ∈ ((toScheme S).map ι₀ w : PrimeSpectrum B).asIdeal
    · refine ⟨⟨false⟩, fun h2 ↦ hw ?_⟩
      exact Ideal.add_mem _ h1 h2
    · exact ⟨⟨true⟩, h1⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
    rintro ⟨i⟩ ⟨j⟩ hij
    rw [disjoint_iff]
    refine eq_bot_iff.2 fun w ⟨hw₁, hw₂⟩ ↦ ?_
    have hij' : i ≠ j := fun h ↦ hij (by rw [h])
    have key : c₁ * c₂ ∉ ((toScheme S).map ι₀ w : PrimeSpectrum B).asIdeal := by
      cases i <;> cases j
      · exact absurd rfl hij'
      · exact Ideal.IsPrime.mul_notMem inferInstance hw₂ hw₁
      · exact Ideal.IsPrime.mul_notMem inferInstance hw₁ hw₂
      · exact absurd rfl hij'
    exact key (h12 ▸ Ideal.zero_mem _)
  refine eq_zero_of_disjoint_cover O hcov hdisj F _ ?_
  rintro ⟨i⟩
  rw [← res_comp]
  cases i
  · refine res_eq_zero_of_range_subset' _ F hx₂ _ ?_
    rintro _ ⟨w, rfl⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact w.2
  · refine res_eq_zero_of_range_subset' _ F hx₁ _ ?_
    rintro _ ⟨w, rfl⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact w.2

theorem idem_prod {ι : Type*} (T : Finset ι) (e : ι → B) (he : ∀ i, IsIdempotentElem (e i)) :
    IsIdempotentElem (∏ i ∈ T, (1 - e i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [IsIdempotentElem]
  | insert a T ha ih => rw [Finset.prod_insert ha]; exact (he a).one_sub.mul ih

-- **Clopen descent.** A class that vanishes on an idempotent neighbourhood of every closed point
-- vanishes.
theorem eq_zero_of_idempotent_cover
    (h : ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → ∃ e : B, IsIdempotentElem e ∧ e ∉ 𝔪 ∧
      res.{u + 1} _ F (restrictι (algObj V iso B hB) (PrimeSpectrum.basicOpen (R := B) e)) x = 0) :
    x = 0 := by
  classical
  let W := algObj V iso B hB
  choose e he using fun 𝔪 : {p : PrimeSpectrum B // p.asIdeal.IsMaximal} ↦ h 𝔪.1.asIdeal 𝔪.2
  have hcov : ∀ p : PrimeSpectrum B, ∃ 𝔪, p ∈ PrimeSpectrum.basicOpen (e 𝔪) := by
    intro p
    obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    exact ⟨⟨⟨M, hM.isPrime⟩, hM⟩, fun hp ↦ (he ⟨⟨M, hM.isPrime⟩, hM⟩).2.1 (hpM hp)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun 𝔪 ↦ (PrimeSpectrum.basicOpen (e 𝔪) : Set (PrimeSpectrum B)))
    (fun 𝔪 ↦ (PrimeSpectrum.basicOpen (e 𝔪)).isOpen) (fun p _ ↦ Set.mem_iUnion.2 (hcov p))
  have key : ∀ (T : Finset {p : PrimeSpectrum B // p.asIdeal.IsMaximal}) (c : B),
      IsIdempotentElem c → c * ∏ 𝔪 ∈ T, (1 - e 𝔪) = 0 →
        res.{u + 1} _ F (restrictι W (PrimeSpectrum.basicOpen (R := B) c)) x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro c hc h0
      rw [Finset.prod_empty, mul_one] at h0
      subst h0
      refine res_eq_zero_of_isEmpty' _ ?_ F x
      refine ⟨fun w ↦ ?_⟩
      exact w.2 (Ideal.zero_mem _)
    | insert 𝔪 T h𝔪 ih =>
      intro c hc h0
      have hsplit : c = c * e 𝔪 + c * (1 - e 𝔪) := by ring
      have horth : c * e 𝔪 * (c * (1 - e 𝔪)) = 0 := by
        have h1 : e 𝔪 * (1 - e 𝔪) = 0 := by
          rw [mul_sub, mul_one, (he 𝔪).1.eq, sub_self]
        calc c * e 𝔪 * (c * (1 - e 𝔪)) = c * c * (e 𝔪 * (1 - e 𝔪)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      have h1 : res.{u + 1} _ F
        (restrictι W (PrimeSpectrum.basicOpen (R := B) (c * e 𝔪))) x = 0 := by
        refine res_eq_zero_of_range_subset' _ F (he 𝔪).2.2 _ ?_
        rintro _ ⟨w, rfl⟩
        exact fun hw ↦ w.2 (Ideal.mul_mem_left _ _ hw)
      have h2 : res.{u + 1} _ F (restrictι W (PrimeSpectrum.basicOpen (R := B) (c * (1 - e 𝔪)))) x
          = 0 := by
        refine ih _ (hc.mul (he 𝔪).1.one_sub) ?_
        rw [Finset.prod_insert h𝔪] at h0
        rw [← h0]
        ring
      have h3 := res_basicOpen_add_eq_zero iso hB F x horth h1 h2
      rw [← hsplit] at h3
      exact h3
  have hP : ∏ 𝔪 ∈ t, (1 - e 𝔪) = 0 := by
    refine (idem_prod t e fun 𝔪 ↦ (he 𝔪).1).eq_zero_of_isNilpotent ?_
    refine (nilpotent_iff_mem_prime).2 fun J hJ ↦ ?_
    obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ ⟨J, hJ⟩))
    have h1 : e 𝔪 * (1 - e 𝔪) ∈ J := by
      rw [mul_sub, mul_one, (he 𝔪).1.eq, sub_self]
      exact J.zero_mem
    have h2 : 1 - e 𝔪 ∈ J := (hJ.mem_or_mem h1).resolve_left hJ𝔪
    rw [← Finset.mul_prod_erase t _ h𝔪]
    exact J.mul_mem_right _ h2
  have h1 := key t 1 IsIdempotentElem.one (by rw [one_mul, hP])
  have h2 := res_eq_zero_of_range_subset' _ F h1 (𝟙 W) fun w _ ↦ by
    change (1 : B) ∉ _
    exact (PrimeSpectrum.asIdeal _).ne_top_iff_one.1 (PrimeSpectrum.isPrime _).ne_top
  rwa [res_id] at h2

end Idempotents

-- `A ⊗_K K^sep`, as a commutative ring.
def TensorSep (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Type u :=
  A ⊗[K] SeparableClosure K

section TensorSepInst

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

noncomputable instance instCommRingTensorSep : CommRing (TensorSep K A) :=
  inferInstanceAs (CommRing (A ⊗[K] SeparableClosure K))

noncomputable instance instAlgebraTensorSep : Algebra A (TensorSep K A) :=
  inferInstanceAs (Algebra A (A ⊗[K] SeparableClosure K))

noncomputable instance instAlgebraSeparableClosureTensorSep :
    Algebra (SeparableClosure K) (TensorSep K A) :=
  (Algebra.TensorProduct.includeRight.toRingHom :
    SeparableClosure K →+* A ⊗[K] SeparableClosure K).toAlgebra

theorem weaklyEtale_tensorSep : Algebra.WeaklyEtale A (TensorSep K A) :=
  weaklyEtale_tensor_separableClosure K A

end TensorSepInst

-- The morphism of objects given by an algebra map.
noncomputable def algObjMap {S : Scheme.{u}} (V : S.ProEt) {A : Type u} [CommRing A]
    (iso : (toScheme S).obj V ≅ Spec (.of A)) {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (hB : Algebra.WeaklyEtale A B) (hC : Algebra.WeaklyEtale A C)
    (φ : B →ₐ[A] C) : algObj V iso C hC ⟶ algObj V iso B hB :=
  overMap V _ _ _ _ (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext b
    exact φ.commutes b)

theorem algObjMap_comp {S : Scheme.{u}} (V : S.ProEt) {A : Type u} [CommRing A]
    (iso : (toScheme S).obj V ≅ Spec (.of A)) {B C D : Type u} [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra A C] [Algebra A D] (hB : Algebra.WeaklyEtale A B)
    (hC : Algebra.WeaklyEtale A C) (hD : Algebra.WeaklyEtale A D) (φ : B →ₐ[A] C)
    (ψ : C →ₐ[A] D) :
    algObjMap V iso hC hD ψ ≫ algObjMap V iso hB hC φ = algObjMap V iso hB hD (ψ.comp φ) := by
  apply (toScheme S).map_injective
  rw [Functor.map_comp]
  exact (Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)).symm

theorem algObjMap_id {S : Scheme.{u}} (V : S.ProEt) {A : Type u} [CommRing A]
    (iso : (toScheme S).obj V ≅ Spec (.of A)) {B : Type u} [CommRing B] [Algebra A B]
    (hB : Algebra.WeaklyEtale A B) : algObjMap V iso hB hB (AlgHom.id A B) = 𝟙 _ := by
  apply (toScheme S).map_injective
  rw [CategoryTheory.Functor.map_id]
  exact Spec.map_id _

theorem weaklyEtale_away {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hB : Algebra.WeaklyEtale A B) (c : B) : Algebra.WeaklyEtale A (Localization.Away c) := by
  have : Algebra.WeaklyEtale B (Localization.Away c) :=
    weaklyEtale_of_isLocalization (Submonoid.powers c)
  exact Algebra.WeaklyEtale.trans A B _

section Generic

open scoped IdemNbhd

variable {S : Scheme.{u}} {V : S.ProEt} {A : Type u} [CommRing A]
  (iso : (toScheme S).obj V ≅ Spec (.of A)) {B : Type u} [CommRing B] [Algebra A B]
  (hB : Algebra.WeaklyEtale A B) {C : Type u} [CommRing C] [Algebra A C]
  (hC : Algebra.WeaklyEtale A C) (φ : B →ₐ[A] C)

-- The transition maps of the idempotent neighbourhoods, as algebra maps.
noncomputable def IdemNbhd.transₐ {c c' : IdemNbhd (φ : B →+* C)} (h : c ≤ c') :
    Localization.Away c.1 →ₐ[A] Localization.Away c'.1 :=
  { IdemNbhd.trans h with
    commutes' := fun a ↦ by
      change IdemNbhd.trans h (algebraMap A _ a) = _
      rw [IsScalarTower.algebraMap_apply A B, IdemNbhd.trans_algebraMap,
        ← IsScalarTower.algebraMap_apply] }

-- The maps to the local ring, as algebra maps.
noncomputable def IdemNbhd.toLocₐ (c : IdemNbhd (φ : B →+* C)) :
    Localization.Away c.1 →ₐ[A] C :=
  { IdemNbhd.toLoc c with
    commutes' := fun a ↦ by
      change IdemNbhd.toLoc c (algebraMap A _ a) = _
      rw [IsScalarTower.algebraMap_apply A B, IdemNbhd.toLoc_algebraMap]
      exact φ.commutes a }

theorem IdemNbhd.transₐ_refl (c : IdemNbhd (φ : B →+* C)) (h : c ≤ c) :
    IdemNbhd.transₐ (A := A) φ h = AlgHom.id A _ :=
  AlgHom.toRingHom_injective (IdemNbhd.ringHom_ext fun b ↦ IdemNbhd.trans_algebraMap h b)

theorem IdemNbhd.transₐ_comp {c c' c'' : IdemNbhd (φ : B →+* C)} (h : c ≤ c') (h' : c' ≤ c'') :
    (IdemNbhd.transₐ (A := A) φ h').comp (IdemNbhd.transₐ φ h) =
      IdemNbhd.transₐ φ (h.trans h') :=
  AlgHom.toRingHom_injective (IdemNbhd.ringHom_ext fun b ↦ by
    change IdemNbhd.trans h' (IdemNbhd.trans h (algebraMap B _ b)) =
      IdemNbhd.trans (h.trans h') (algebraMap B _ b)
    simp)

theorem IdemNbhd.toLocₐ_comp {c c' : IdemNbhd (φ : B →+* C)} (h : c ≤ c') :
    (IdemNbhd.toLocₐ (A := A) φ c').comp (IdemNbhd.transₐ φ h) = IdemNbhd.toLocₐ φ c :=
  AlgHom.toRingHom_injective (IdemNbhd.ringHom_ext fun b ↦ by
    change IdemNbhd.toLoc c' (IdemNbhd.trans h (algebraMap B _ b)) =
      IdemNbhd.toLoc c (algebraMap B _ b)
    simp)

-- The idempotent neighbourhoods, as a cofiltered diagram of affine objects.
noncomputable def idemDiagram : (IdemNbhd (φ : B →+* C))ᵒᵖ ⥤ S.ProEt where
  obj c := algObj V iso (Localization.Away c.unop.1) (weaklyEtale_away hB c.unop.1)
  map {c c'} f := algObjMap V iso (weaklyEtale_away hB c'.unop.1) (weaklyEtale_away hB c.unop.1)
    (IdemNbhd.transₐ φ (leOfHom f.unop))
  map_id c := by
    rw [IdemNbhd.transₐ_refl, algObjMap_id]
  map_comp f g := by
    rw [algObjMap_comp, IdemNbhd.transₐ_comp]

-- The local ring as a cone over the idempotent neighbourhoods.
noncomputable def idemCone : Cone (idemDiagram iso hB φ) where
  pt := algObj V iso C hC
  π :=
    { app := fun c ↦ algObjMap V iso (weaklyEtale_away hB c.unop.1) hC (IdemNbhd.toLocₐ φ c.unop)
      naturality := fun _ c' f ↦ (Category.id_comp _).trans
        ((congrArg (algObjMap V iso (weaklyEtale_away hB c'.unop.1) hC)
          (IdemNbhd.toLocₐ_comp φ (leOfHom f.unop))).symm.trans
            (algObjMap_comp V iso _ _ _ _ _).symm) }

theorem nonempty_isLimit_idemCone (hφ : Function.Surjective φ)
    (hker : ∀ b, φ b = 0 → ∃ c, IsIdempotentElem c ∧ φ c = 1 ∧ c * b = 0) :
    Nonempty (IsLimit (idemCone iso hB hC φ)) := by
  apply nonempty_isLimit_of_toScheme
  have h1 : IsLimit (IdemNbhd.cocone (φ : B →+* C)).op :=
    (IdemNbhd.nonempty_isColimit_cocone hφ hker).some.op
  have h2 : IsLimit (Scheme.Spec.mapCone (IdemNbhd.cocone (φ : B →+* C)).op) :=
    isLimitOfPreserves Scheme.Spec h1
  exact h2

-- **Vanishing near a closed subscheme.** A class on `Spec B` that vanishes on `Spec C`, for a
-- surjection `B → C` whose kernel is killed by idempotents sent to `1`, vanishes on an idempotent
-- neighbourhood of `Spec C`.
theorem exists_idempotent_res_eq_zero (hφ : Function.Surjective φ)
    (hker : ∀ b, φ b = 0 → ∃ c, IsIdempotentElem c ∧ φ c = 1 ∧ c * b = 0)
    (F : Sheaf (ProEt.topology S) Ab.{u + 1}) (hF : ∀ q, AffineInj F q) {q : ℕ}
    (z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (algObj V iso B hB)) F q)
    (hz : res.{u + 1} _ F (algObjMap V iso hB hC φ) z = 0) :
    ∃ c : B, IsIdempotentElem c ∧ φ c = 1 ∧
      res.{u + 1} _ F (restrictι (algObj V iso B hB) (PrimeSpectrum.basicOpen (R := B) c))
        z = 0 := by
  let D := idemDiagram iso hB φ
  let cone := idemCone iso hB hC φ
  have hD : ∀ i, IsAffine (D.obj i).left := fun i ↦
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Localization.Away i.unop.1))))
  have hinj := hF q D cone hD (nonempty_isLimit_idemCone iso hB hC φ hφ hker)
  -- the map from a neighbourhood to `B`
  let toB : ∀ c : IdemNbhd (φ : B →+* C), D.obj (Opposite.op c) ⟶ algObj V iso B hB := fun c ↦
    algObjMap V iso hB (weaklyEtale_away hB c.1)
      (IsScalarTower.toAlgHom A B (Localization.Away c.1))
  let y := res.{u + 1} _ F (toB IdemNbhd.one) z
  obtain ⟨⟨c⟩, f, hf⟩ := hinj (Opposite.op IdemNbhd.one) y (by
    change res.{u + 1} _ F (cone.π.app _) y = 0
    rw [← res_comp]
    refine Eq.trans ?_ hz
    congr 1
    refine (algObjMap_comp V iso _ _ _ _ _).trans (congrArg _ ?_)
    exact AlgHom.toRingHom_injective (IdemNbhd.toLoc_comp_algebraMap _))
  have hc : res.{u + 1} _ F (toB c) z = 0 := by
    have h1 : res.{u + 1} _ F (D.map f) y = 0 := hf
    rw [← res_comp] at h1
    refine Eq.trans ?_ h1
    congr 1
    refine ((algObjMap_comp V iso _ _ _ _ _).trans (congrArg _ ?_)).symm
    exact AlgHom.toRingHom_injective (IdemNbhd.trans_comp_algebraMap (leOfHom f.unop))
  refine ⟨c.1, c.2.1, c.2.2, ?_⟩
  have hopen : IsOpenImmersion ((toScheme S).map (toB c)) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away c.1)))))
  have hr : Set.range ((toScheme S).map (restrictι (algObj V iso B hB)
      (PrimeSpectrum.basicOpen (R := B) c.1))) ⊆ Set.range ((toScheme S).map (toB c)) := by
    rintro _ ⟨w, rfl⟩
    have h2 := Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) c.1
    have h3 : (toScheme S).map (restrictι (algObj V iso B hB)
        (PrimeSpectrum.basicOpen (R := B) c.1)) w ∈
          (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away c.1)))).opensRange := by
      rw [h2]
      exact w.2
    exact h3
  rw [← liftOpen_fac (toB c) hopen _ hr, res_comp, hc]
  exact map_zero _

end Generic

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
