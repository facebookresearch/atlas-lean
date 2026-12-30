/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Lifting along a functor of abelian categories under an Artin–Rees condition

Let `F : C ⥤ D` be an exact functor between abelian categories, `P` a property of objects of `C` and
`Q` a property of objects of `D`. The condition `IsArtinReesLocalization P Q F` says that

* `P` contains the zero objects and is stable under isomorphisms, kernels, cokernels and binary
  direct sums;
* every object in `Q` is isomorphic to the image of an object in `P`;
* for all objects `A` and `B` in `P`, every map `F A ⟶ F B` comes from a map to `B` defined on a
  subobject of `A` in `P` whose inclusion is inverted by `F`;
* for every object `N` in `P` and every subobject `K` of `N` in `P` such that `F K` is zero, some
  subobject of `N` in `P`, whose inclusion is inverted by `F`, meets `K` trivially, as in the
  Artin–Rees lemma.

Suppose that this condition holds, let `A₀` be an object in `P`, and call extensions of `A₀` the
monomorphisms from `A₀` to objects in `P`. Every monomorphism from `F A₀` to an object in `Q` is, up
to an isomorphism of its target, the image of an extension of `A₀`. Two extensions `A` and `A'` of
`A₀` with an isomorphism `F A ≅ F A'` compatible with the maps from `F A₀` contain a common
extension, whose inclusions in `A` and `A'` are sent by `F` to isomorphisms compatible with the
given one. Two maps from an extension `A` of `A₀` to an object in `P` which agree on `A₀` and have
the same image under `F` agree on an extension contained in `A` whose inclusion is inverted by `F`.
-/

@[expose] public noncomputable section

namespace MathlibExt.ArtinRees

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]

/-- The objects of `C` which are zero, or which satisfy `P` and are sent to zero objects by `F`. -/
def killed (P : ObjectProperty C) (F : C ⥤ D) : ObjectProperty C := fun A =>
  IsZero A ∨ (P A ∧ IsZero (F.obj A))

/-- An Artin–Rees condition on a functor `F : C ⥤ D` between abelian categories, a property `P` of
objects of `C` and a property `Q` of objects of `D`. The property `P` holds for the zero objects and
is stable under isomorphisms, kernels, cokernels and binary direct sums. Every object in `Q` is
isomorphic to the image of an object in `P`. For all objects `A` and `B` in `P`, every map
`F A ⟶ F B` comes from a map to `B` defined on a subobject of `A` in `P` whose inclusion is inverted
by `F`. For every object `N` in `P` and every subobject `K` of `N` in `P` such that `F K` is zero,
some subobject of `N` in `P`, whose inclusion is inverted by `F`, meets `K` trivially. -/
structure IsArtinReesLocalization (P : ObjectProperty C) (Q : ObjectProperty D)
    (F : C ⥤ D) : Prop where
  /-- The zero objects satisfy `P`. -/
  zero : ∀ A, IsZero A → P A
  /-- The property `P` is stable under isomorphisms. -/
  iso : ∀ {A B : C}, (A ≅ B) → P A → P B
  /-- The kernels of maps between objects of `P` satisfy `P`. -/
  kernel : ∀ {A B : C} (f : A ⟶ B), P A → P B → P (kernel f)
  /-- The cokernels of maps between objects of `P` satisfy `P`. -/
  cokernel : ∀ {A B : C} (f : A ⟶ B), P A → P B → P (cokernel f)
  /-- The direct sums of two objects of `P` satisfy `P`. -/
  biprod : ∀ {A B : C}, P A → P B → P (A ⊞ B)
  /-- Every object of `Q` is isomorphic to the image of an object of `P`. -/
  lift_obj : ∀ V : D, Q V → ∃ A : C, P A ∧ Nonempty (F.obj A ≅ V)
  /-- Every map between the images of two objects of `P` comes from a map defined on a subobject in
  `P` whose inclusion is inverted by `F`. -/
  lift_hom : ∀ {A B : C}, P A → P B → ∀ φ : F.obj A ⟶ F.obj B,
    ∃ (N : C) (s : N ⟶ A) (g : N ⟶ B), P N ∧ Mono s ∧ IsIso (F.map s) ∧
      F.map g = F.map s ≫ φ
  /-- Artin–Rees: for every subobject in `P`, killed by `F`, of an object of `P`, some subobject in
  `P` whose inclusion is inverted by `F` meets it trivially. -/
  avoid : ∀ {K N : C} (k : K ⟶ N) [Mono k], P K → P N → IsZero (F.obj K) →
    ∃ (N' : C) (j : N' ⟶ N), P N' ∧ Mono j ∧ IsIso (F.map j) ∧ IsZero (pullback j k)

namespace IsArtinReesLocalization

variable {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : IsArtinReesLocalization P Q F)

include h

/-- A map whose image under `F` is a monomorphism becomes a monomorphism on a subobject with killed
cokernel. -/
private lemma exists_mono_restriction {N B : C} (g : N ⟶ B) (hN : P N) (hB : P B) [Mono (F.map g)] :
    ∃ (N' : C) (j : N' ⟶ N), P N' ∧ Mono j ∧ IsIso (F.map j) ∧ Mono (j ≫ g) := by
  have hK : IsZero (F.obj (Limits.kernel g)) := by
    have : F.map (kernel.ι g) = 0 := by
      rw [← cancel_mono (F.map g), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]
    exact (IsZero.iff_id_eq_zero _).mpr (by
      rw [← cancel_mono (F.map (kernel.ι g)), this, comp_zero, comp_zero])
  obtain ⟨N', j, hN', hj, hFj, hz⟩ := h.avoid (kernel.ι g) (h.kernel g hN hB) hN hK
  refine ⟨N', j, hN', hj, hFj, Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_⟩
  have h1 : (t ≫ j) ≫ g = 0 := by rw [Category.assoc, ht]
  have h2 : t ≫ j = Limits.kernel.lift g (t ≫ j) h1 ≫ kernel.ι g := (kernel.lift_ι _ _ _).symm
  have h3 : pullback.lift t (Limits.kernel.lift g (t ≫ j) h1) h2 = 0 := hz.eq_of_tgt _ _
  rw [← pullback.lift_fst t _ h2, h3, zero_comp]

omit [Abelian D] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- Pushouts of objects of `P` are in `P`. -/
private lemma pushout_mem {N A B : C} (s : N ⟶ A) (t : N ⟶ B) (hN : P N) (hA : P A) (hB : P B) :
    P (Limits.pushout s t) := by
  have hc := h.cokernel (biprod.lift s (-t)) hN (h.biprod hA hB)
  refine h.iso ?_ hc
  exact (Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout s t
    |>.coconePointUniqueUpToIso (colimit.isColimit _)).symm

omit [Abelian D] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- Pullbacks of objects of `P` are in `P`. -/
private lemma pullback_mem {N A B : C} (s : A ⟶ N) (t : B ⟶ N) (hN : P N) (hA : P A) (hB : P B) :
    P (Limits.pullback s t) := by
  have hc := h.kernel (biprod.desc s (-t)) (h.biprod hA hB) hN
  refine h.iso ?_ hc
  exact (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct s t
    |>.conePointUniqueUpToIso (limit.isLimit _)).symm

/-- Let `F` be an exact functor satisfying `IsArtinReesLocalization P Q F`, let `A₀` be an object of
`P` and `v : F A₀ ⟶ V` a monomorphism to an object of `Q`. There are an object `A` of `P`, a
monomorphism `i : A₀ ⟶ A` and an isomorphism `e : F A ≅ V` with `F i ≫ e = v`. -/
theorem exists_extension {A₀ : C} (hA₀ : P A₀) {V : D} (hV : Q V) (v : F.obj A₀ ⟶ V) [Mono v] :
    ∃ (A : C) (i : A₀ ⟶ A) (e : F.obj A ≅ V), P A ∧ Mono i ∧ F.map i ≫ e.hom = v := by
  obtain ⟨A₁, hA₁, ⟨e₁⟩⟩ := h.lift_obj V hV
  obtain ⟨N, s, g, hN, hs, hFs, hFg⟩ := h.lift_hom hA₀ hA₁ (v ≫ e₁.inv)
  have : Mono (F.map g) := by rw [hFg]; infer_instance
  obtain ⟨N', j, hN', hj, hFj, hjg⟩ := h.exists_mono_restriction g hN hA₁
  let s' := j ≫ s
  let g' := j ≫ g
  have hs' : IsIso (F.map s') := by
    change IsIso (F.map (j ≫ s)); rw [F.map_comp]; infer_instance
  let A := Limits.pushout s' g'
  let i : A₀ ⟶ A := pushout.inl s' g'
  let k : A₁ ⟶ A := pushout.inr s' g'
  have hk : IsIso (F.map k) := ((IsPushout.of_hasPushout s' g').map F).isIso_inr_of_isIso
  have hi : Mono i := inferInstance
  refine ⟨A, i, (asIso (F.map k)).symm ≪≫ e₁, h.pushout_mem s' g' hN' hA₀ hA₁, hi, ?_⟩
  have hw : F.map s' ≫ F.map i = F.map g' ≫ F.map k := by
    rw [← F.map_comp, ← F.map_comp, pushout.condition]
  have hg' : F.map g' = F.map s' ≫ v ≫ e₁.inv := by
    change F.map (j ≫ g) = F.map (j ≫ s) ≫ _
    rw [F.map_comp, F.map_comp, hFg, Category.assoc]
  rw [← cancel_epi (F.map s'), reassoc_of% hw, hg']
  simp

/-- **Common refinement of two extensions.** Let `F` be an exact functor satisfying
`IsArtinReesLocalization P Q F`, let `i : A₀ ⟶ A` and `i' : A₀ ⟶ A'` be monomorphisms between
objects of `P`, and let `φ : F A ≅ F A'` satisfy `F i ≫ φ = F i'`. There are an object `W` of `P`, a
map `k : A₀ ⟶ W` and monomorphisms `a : W ⟶ A` and `a' : W ⟶ A'` with `k ≫ a = i` and `k ≫ a' = i'`,
such that `F a` is invertible and `F a' = F a ≫ φ`. -/
theorem exists_common_extension {A₀ A A' : C} (hA₀ : P A₀) (hA : P A) (hA' : P A')
    (i : A₀ ⟶ A) (i' : A₀ ⟶ A') [Mono i] [Mono i'] (φ : F.obj A ≅ F.obj A')
    (hφ : F.map i ≫ φ.hom = F.map i') :
    ∃ (W : C) (k : A₀ ⟶ W) (a : W ⟶ A) (a' : W ⟶ A'), P W ∧ Mono a ∧ Mono a' ∧
      k ≫ a = i ∧ k ≫ a' = i' ∧ IsIso (F.map a) ∧ F.map a' = F.map a ≫ φ.hom := by
  obtain ⟨N, s, g, hN, hs, hFs, hFg⟩ := h.lift_hom hA hA' φ.hom
  -- The subobject of `A ⊞ A'` spanned by the graph and `A₀`.
  let m : N ⊞ A₀ ⟶ A ⊞ A' := biprod.desc (biprod.lift s g) (biprod.lift i i')
  let I := Abelian.image m
  let ι : I ⟶ A ⊞ A' := Abelian.image.ι m
  let π : N ⊞ A₀ ⟶ I := Abelian.factorThruImage m
  have hπι : π ≫ ι = m := Abelian.image.fac m
  have hI : P I := h.kernel _ (h.biprod hA hA') (h.cokernel m (h.biprod hN hA₀) (h.biprod hA hA'))
  let p : I ⟶ A := ι ≫ biprod.fst
  let p' : I ⟶ A' := ι ≫ biprod.snd
  let k₀ : A₀ ⟶ I := biprod.inr ≫ π
  have hk : k₀ ≫ p = i := by simp [k₀, p, reassoc_of% hπι, m]
  have hk' : k₀ ≫ p' = i' := by simp [k₀, p', reassoc_of% hπι, m]
  have hgr : F.map p' = F.map p ≫ φ.hom := by
    have : Epi (F.map π) := inferInstance
    rw [← cancel_epi (F.map π), ← F.map_comp, ← F.map_comp_assoc]
    have e1 : π ≫ p = biprod.desc s i := by ext <;> simp [p, reassoc_of% hπι, m]
    have e2 : π ≫ p' = biprod.desc g i' := by ext <;> simp [p', reassoc_of% hπι, m]
    rw [e1, e2]
    have hi1 : F.map biprod.inl ≫ F.map (biprod.desc g i') =
        F.map biprod.inl ≫ F.map (biprod.desc s i) ≫ φ.hom := by
      rw [← F.map_comp, ← F.map_comp_assoc, biprod.inl_desc, biprod.inl_desc, hFg]
    have hi2 : F.map biprod.inr ≫ F.map (biprod.desc g i') =
        F.map biprod.inr ≫ F.map (biprod.desc s i) ≫ φ.hom := by
      rw [← F.map_comp, ← F.map_comp_assoc, biprod.inr_desc, biprod.inr_desc, hφ]
    have ht : 𝟙 (F.obj (N ⊞ A₀)) = F.map biprod.fst ≫ F.map biprod.inl +
        F.map biprod.snd ≫ F.map biprod.inr := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
    rw [← Category.id_comp (F.map (biprod.desc g i')), ht, Preadditive.add_comp,
      Category.assoc, Category.assoc, hi1, hi2, ← Category.assoc (F.map biprod.fst),
      ← Category.assoc (F.map biprod.snd), ← Preadditive.add_comp, ← ht, Category.id_comp]
  have hp : IsIso (F.map p) := by
    have hm : Mono (F.map p) := by
      refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_
      have hm' : Mono (F.map ι) := inferInstance
      have h1 : t ≫ F.map p' = 0 := by rw [hgr, reassoc_of% ht, zero_comp]
      rw [← cancel_mono (F.map ι), zero_comp]
      have ht2 : 𝟙 (F.obj (A ⊞ A')) = F.map biprod.fst ≫ F.map biprod.inl +
          F.map biprod.snd ≫ F.map biprod.inr := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      rw [← Category.comp_id (F.map ι), ht2, Preadditive.comp_add, Preadditive.comp_add,
        ← F.map_comp_assoc, ← F.map_comp_assoc]
      change t ≫ F.map p ≫ _ + t ≫ F.map p' ≫ _ = 0
      rw [reassoc_of% ht, reassoc_of% h1, zero_comp, zero_comp, add_zero]
    have he : Epi (F.map p) := by
      have : F.map (biprod.inl ≫ π) ≫ F.map p = F.map s := by
        rw [← F.map_comp]; congr 1; simp [p, reassoc_of% hπι, m]
      have h2 : Epi (F.map (biprod.inl ≫ π) ≫ F.map p) := by rw [this]; infer_instance
      exact epi_of_epi (F.map (biprod.inl ≫ π)) (F.map p)
    exact isIso_of_mono_of_epi _
  have hp' : IsIso (F.map p') := by rw [hgr]; infer_instance
  have hk₀ : Mono k₀ := by
    have : Mono (k₀ ≫ p) := by rw [hk]; infer_instance
    exact mono_of_mono k₀ p
  -- Avoid both kernels modulo `A₀`.
  have hkz {X : C} (q : I ⟶ X) (hq : IsIso (F.map q)) : IsZero (F.obj (Limits.kernel q)) := by
    have : F.map (Limits.kernel.ι q) = 0 := by
      rw [← cancel_mono (F.map q), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]
    exact (IsZero.iff_id_eq_zero _).mpr (by
      rw [← cancel_mono (F.map (Limits.kernel.ι q)), this, comp_zero, comp_zero])
  let c : I ⟶ Limits.cokernel k₀ := Limits.cokernel.π k₀
  let d : Limits.kernel p ⊞ Limits.kernel p' ⟶ I :=
    biprod.desc (Limits.kernel.ι p) (Limits.kernel.ι p')
  let J := Abelian.image (d ≫ c)
  let ιJ : J ⟶ Limits.cokernel k₀ := Abelian.image.ι (d ≫ c)
  let πJ : Limits.kernel p ⊞ Limits.kernel p' ⟶ J := Abelian.factorThruImage (d ≫ c)
  have hJ : πJ ≫ ιJ = d ≫ c := Abelian.image.fac _
  have hPK : P (Limits.kernel p ⊞ Limits.kernel p') :=
    h.biprod (h.kernel p hI hA) (h.kernel p' hI hA')
  have hPc : P (Limits.cokernel k₀) := h.cokernel k₀ hA₀ hI
  have hPJ : P J := h.kernel _ hPc (h.cokernel (d ≫ c) hPK hPc)
  have hzK : IsZero (F.obj (Limits.kernel p ⊞ Limits.kernel p')) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
      (hkz p hp).eq_of_src (F.map biprod.inl) 0, (hkz p' hp').eq_of_src (F.map biprod.inr) 0,
      comp_zero, comp_zero, add_zero]
  have hzJ : IsZero (F.obj J) := by
    have : Epi (F.map πJ) := inferInstance
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (F.map πJ)]
    exact hzK.eq_of_src _ _
  obtain ⟨M, j, hM, hj, hFj, hz⟩ := h.avoid ιJ hPJ hPc hzJ
  let W := Limits.pullback c j
  let w : W ⟶ I := Limits.pullback.fst c j
  have hFw : IsIso (F.map w) := ((IsPullback.of_hasPullback c j).map F).isIso_fst_of_isIso
  have hc0 : k₀ ≫ c = 0 ≫ j := by rw [zero_comp]; exact cokernel.condition k₀
  -- Each projection is a monomorphism on `W`.
  have key {X : C} (q : I ⟶ X) (r : Limits.kernel q ⟶ Limits.kernel p ⊞ Limits.kernel p')
      (hr : r ≫ d = Limits.kernel.ι q) (hq : Mono (k₀ ≫ q)) : Mono (w ≫ q) := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_
    have h1 : (t ≫ w) ≫ q = 0 := by rw [Category.assoc, ht]
    let l := Limits.kernel.lift q (t ≫ w) h1
    have hl : l ≫ Limits.kernel.ι q = t ≫ w := kernel.lift_ι _ _ _
    have h2 : (t ≫ Limits.pullback.snd c j) ≫ j = (l ≫ r ≫ πJ) ≫ ιJ := by
      rw [Category.assoc, ← pullback.condition, Category.assoc, Category.assoc, hJ,
        reassoc_of% hr, reassoc_of% hl]
    have h3 : pullback.lift _ _ h2 = 0 := hz.eq_of_tgt _ _
    have h4 : t ≫ Limits.pullback.snd c j = 0 := by
      rw [← pullback.lift_fst _ _ h2, h3, zero_comp]
    have h5 : (t ≫ w) ≫ c = 0 := by
      rw [Category.assoc, pullback.condition, reassoc_of% h4, zero_comp]
    let v := (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit (parallelPair k₀ 0))).lift
      (KernelFork.ofι (t ≫ w) h5)
    have hv : v ≫ k₀ = t ≫ w :=
      (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit (parallelPair k₀ 0))).fac
        (KernelFork.ofι (t ≫ w) h5) WalkingParallelPair.zero
    have hv0 : v = 0 := by
      rw [← cancel_mono (k₀ ≫ q), reassoc_of% hv, zero_comp, ht]
    have : Mono w := inferInstance
    rw [← cancel_mono w, ← hv, hv0, zero_comp, zero_comp]
  refine ⟨W, Limits.pullback.lift k₀ 0 hc0, w ≫ p, w ≫ p', h.pullback_mem c j hPc hI hM,
    key p biprod.inl (biprod.inl_desc _ _) (by rw [hk]; infer_instance),
    key p' biprod.inr (biprod.inr_desc _ _) (by rw [hk']; infer_instance), ?_, ?_, ?_, ?_⟩
  · rw [pullback.lift_fst_assoc, hk]
  · rw [pullback.lift_fst_assoc, hk']
  · rw [show F.map (w ≫ p) = F.map w ≫ F.map p from F.map_comp _ _]; infer_instance
  · rw [show F.map (w ≫ p') = F.map w ≫ F.map p' from F.map_comp _ _,
      show F.map (w ≫ p) = F.map w ≫ F.map p from F.map_comp _ _, hgr, Category.assoc]

omit [PreservesFiniteColimits F] in
/-- **Equalizing two maps of extensions.** Let `F` be a left exact functor satisfying
`IsArtinReesLocalization P Q F`, let `i : A₀ ⟶ A` be a map to an object of `P`, and let `f` and `g`
be maps from `A` to an object of `P` with `F f = F g` and `i ≫ f = i ≫ g`. There are an object `W`
of `P`, a map `k : A₀ ⟶ W` and a monomorphism `a : W ⟶ A` with `k ≫ a = i` and `a ≫ f = a ≫ g`, such
that `F a` is invertible. -/
theorem exists_equalizing_extension {A₀ A A' : C} (hA : P A) (hA' : P A') (i : A₀ ⟶ A)
    (f g : A ⟶ A') (hfg : F.map f = F.map g) (hi : i ≫ f = i ≫ g) :
    ∃ (W : C) (k : A₀ ⟶ W) (a : W ⟶ A), P W ∧ Mono a ∧ k ≫ a = i ∧ IsIso (F.map a) ∧
      a ≫ f = a ≫ g := by
  have h0 : i ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, hi, sub_self]
  refine ⟨Limits.kernel (f - g), Limits.kernel.lift _ i h0, Limits.kernel.ι _, h.kernel _ hA hA',
    inferInstance, kernel.lift_ι _ _ _, ?_, ?_⟩
  · rw [← kernelComparison_comp_ι (f - g) F]
    have h1 : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    have : IsIso (Limits.kernel.ι (F.map (f - g))) := by
      have key : ∀ {x : F.obj A ⟶ F.obj A'} [HasKernel x], x = 0 → IsIso (Limits.kernel.ι x) := by
        intro x _ hx; subst hx; infer_instance
      exact key h1
    infer_instance
  · rw [← sub_eq_zero, ← Preadditive.comp_sub, kernel.condition]

end IsArtinReesLocalization

end MathlibExt.ArtinRees
