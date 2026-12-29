/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import MathlibExt.AlgebraicGeometry.IntegralBirationalNormal
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Affine

/-!
# Extension of trivialisations of cocycles

Let `Z` be a normal integral scheme over a field containing a primitive `n`-th root of unity, with
`n` invertible. A cocycle on `Z` with values in `ℤ/n` that is a coboundary at the generic point is a
coboundary (`isCoboundary_of_trivialOn_genericPoint`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ContCocycle

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : K}

-- A primitive over `T'` extends to `T` when `T' → T` is scheme-theoretically dominant and the
-- functions on `T'` with `n`-th power in `T` come from `T`.
private theorem exists_hasPrimitive_of_isAffine {W T T' : Scheme.{u}} [IsAffine W] [IsAffine T]
    [IsAffine T'] {p : W ⟶ T} [Flat p] [Surjective p] (c : ContCocycle p (ZMod n))
    (t : T ⟶ Spec (.of K)) (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) (g : T' ⟶ T)
    [IsSchemeTheoreticallyDominant g]
    (hg : ∀ (x : Γ(T', ⊤)) (r : Γ(T, ⊤)), x ^ n = g.appTop.hom r → ∃ r', g.appTop.hom r' = x)
    {b' : C((pullback g p : Scheme.{u}), ZMod n)} (hb' : (c.pull g).HasPrimitive b') :
    ∃ b : C(W, ZMod n), c.HasPrimitive b ∧ b.comp (pullback.snd g p).base.hom = b' := by
  obtain ⟨s', hs'⟩ := exists_isRootFn hζ (pullback.fst g p ≫ g ≫ t) b'
  obtain ⟨m, f, f', hf, hf', hff⟩ := exists_isSection_family hn hζ c t
  have hp' := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine
    (f := pullback.fst g p)).1 ⟨inferInstance, inferInstance⟩
  have hw (r : Γ(T, ⊤)) : (pullback.fst g p).appTop.hom (g.appTop.hom r) =
      (pullback.snd g p).appTop.hom (p.appTop.hom r) := by
    have : (pullback.fst g p ≫ g).appTop.hom r = (pullback.snd g p ≫ p).appTop.hom r := by
      rw [pullback.condition]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    exact this
  have h1 (i : Fin m) : ∃ r, (pullback.fst g p).appTop.hom (g.appTop.hom r) =
      s' * (pullback.snd g p).appTop.hom (f' i) := by
    obtain ⟨φ, hφ⟩ := exists_appTop_eq (pullback.fst g p)
      (s' * (pullback.snd g p).appTop.hom (f' i))
      ((hb'.isSection hn hζ hs').mul_neg hn hζ
        ((hf' i).comap (pullback.snd g p) g pullback.condition))
    obtain ⟨r, hr⟩ := exists_appTop_eq p (f' i ^ n) ((hf' i).pow hζ)
    obtain ⟨r', rfl⟩ := hg φ r (hp'.injective (by
      rw [map_pow, hφ, mul_pow, hs'.1, one_mul, hw, hr, map_pow]))
    exact ⟨r', hφ⟩
  choose r hr using h1
  have h2 : (pullback.snd g p).appTop.hom (∑ i, p.appTop.hom (r i) * f i) = s' := by
    calc (pullback.snd g p).appTop.hom (∑ i, p.appTop.hom (r i) * f i)
        = ∑ i, s' * (pullback.snd g p).appTop.hom (f i * f' i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ← hw, hr, map_mul]
          ring
      _ = s' := by rw [← Finset.mul_sum, ← map_sum, hff, map_one, mul_one]
  have h3 : (∑ i, p.appTop.hom (r i) * f i) ^ n = 1 := by
    apply (pullback.snd g p).app_injective ⊤
    change (pullback.snd g p).appTop.hom _ = (pullback.snd g p).appTop.hom _
    rw [map_pow, h2, hs'.1, map_one]
  obtain ⟨b, hb⟩ := exists_isRootFn_of_pow_eq_one hζ (p ≫ t) h3
  refine ⟨b, IsSection.hasPrimitive hζ (IsSection.sum fun i _ ↦ (hf i).appTop_mul (r i)) hb, ?_⟩
  have h4 := hb.comp (pullback.snd g p)
  rw [h2, ← pullback.condition_assoc] at h4
  exact h4.injective hζ hs'

private lemma appTop_fromSpecStalkOfMem {Z : Scheme.{u}} (V : Z.Opens) {x : Z} (hx : x ∈ V)
    (r : Γ(Z, V)) : (V.fromSpecStalkOfMem x hx).appTop.hom (V.topIso.inv.hom r) =
      (Scheme.ΓSpecIso _).inv.hom ((Z.presheaf.germ V x hx).hom r) := by
  have h : V.topIso.inv ≫ (V.fromSpecStalkOfMem x hx).appTop =
      Z.presheaf.germ V x hx ≫ (Scheme.ΓSpecIso _).inv := by
    have h1 : (Z.fromSpecStalk x).appLE V ⊤ (by
        rw [← V.fromSpecStalkOfMem_ι x hx, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
        exact le_rfl) = Z.presheaf.germ V x hx ≫ (Scheme.ΓSpecIso _).inv := by
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc,
        ← Functor.map_comp]
      congr 1
    rw [← h1]
    simp only [← V.fromSpecStalkOfMem_ι x hx, Scheme.Hom.comp_appLE, Scheme.Opens.topIso_inv,
      Scheme.Opens.ι_app]
    have h3 (e) : (V.fromSpecStalkOfMem x hx).appTop =
        V.toScheme.presheaf.map (homOfLE le_top : V.ι ⁻¹ᵁ V ⟶ ⊤).op ≫
          (V.fromSpecStalkOfMem x hx).appLE (V.ι ⁻¹ᵁ V) ⊤ e := by
      rw [Scheme.Hom.map_appLE]
      exact (Scheme.Hom.appLE_eq_app (f := V.fromSpecStalkOfMem x hx) (U := ⊤)).symm
    rw [h3 (by rw [Scheme.Opens.ι_preimage_self]; exact le_rfl)]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (Z.presheaf.map_comp _ _).symm
  exact congrArg (fun φ ↦ φ.hom r) h

-- The generic point of a normal integral scheme satisfies the hypotheses of
-- `exists_hasPrimitive_of_isAffine`.
private lemma exists_appTop_fromSpecStalkOfMem_eq {n : ℕ} (hn : n ≠ 0) {Z : Scheme.{u}}
    [IsIntegral Z] [∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)] {V : Z.Opens}
    (hV : IsAffineOpen V)
    (hη : genericPoint Z ∈ V) (x : Γ(Spec (Z.presheaf.stalk (genericPoint Z)), ⊤)) (r : Γ(V, ⊤))
    (h : x ^ n = (V.fromSpecStalkOfMem _ hη).appTop.hom r) :
    ∃ r', (V.fromSpecStalkOfMem _ hη).appTop.hom r' = x := by
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := isIntegrallyClosed_of_isIntegrallyClosed_stalk V fun _ _ => inferInstance
  have := functionField_isFractionRing_of_isAffineOpen Z V hV
  have h1 (r : Γ(V, ⊤)) : V.topIso.inv.hom (V.topIso.hom.hom r) = r :=
    congrArg (fun φ ↦ φ.hom r) V.topIso.hom_inv_id
  have h2 (y) : (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).inv.hom
      ((Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).hom.hom y) = y :=
    congrArg (fun φ ↦ φ.hom y) (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).hom_inv_id
  have h3 (y) : (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).hom.hom
      ((Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).inv.hom y) = y :=
    congrArg (fun φ ↦ φ.hom y) (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).inv_hom_id
  have h4 := congrArg (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).hom.hom h
  rw [← h1 r, appTop_fromSpecStalkOfMem, h3, map_pow] at h4
  let φ : Z.functionField := (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))).hom.hom x
  have h5 : _root_.IsIntegral Γ(Z, V) φ := by
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
    have : φ ^ n = algebraMap Γ(Z, V) Z.functionField (V.topIso.hom.hom r) := h4
    rw [this]
    exact isIntegral_algebraMap
  obtain ⟨r', hr'⟩ := IsIntegrallyClosed.isIntegral_iff.1 h5
  refine ⟨V.topIso.inv.hom r', ?_⟩
  rw [appTop_fromSpecStalkOfMem]
  exact (congrArg _ hr').trans (h2 x)

private lemma isDominant_fromSpecStalkOfMem {Z : Scheme.{u}} [IsIntegral Z] {V : Z.Opens}
    (hη : genericPoint Z ∈ V) : IsDominant (V.fromSpecStalkOfMem _ hη) := by
  refine ⟨fun y ↦ ?_⟩
  have h1 : V.fromSpecStalkOfMem _ hη (IsLocalRing.closedPoint _) = ⟨genericPoint Z, hη⟩ := by
    apply Subtype.ext
    have : (V.fromSpecStalkOfMem _ hη ≫ V.ι) (IsLocalRing.closedPoint _) = genericPoint Z := by
      rw [V.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]
    exact this
  have h2 : (⟨genericPoint Z, hη⟩ : V) ⤳ y :=
    (subtype_specializes_iff _ _).2 ((genericPoint_spec Z).specializes trivial)
  refine closure_mono ?_ h2.mem_closure
  rintro _ rfl
  exact ⟨_, h1⟩

-- A continuous function with discrete values is constant along specialisations.
private lemma eq_of_specializes {W : Type*} [TopologicalSpace W] {M : Type*} [TopologicalSpace M]
    [T1Space M] (f : C(W, M)) {w w' : W} (h : w ⤳ w') : f w = f w' :=
  (h.map f.continuous).eq

-- Extension from the generic point. Let `Z` be a normal integral scheme over a field containing a
-- primitive `n`-th root of unity, with `n` invertible, and `p : W ⟶ Z` an affine, flat and
-- surjective morphism. A cocycle for `p` with values in `ℤ/n` that is a coboundary at the generic
-- point of `Z` is a coboundary.
theorem isCoboundary_of_trivialOn_genericPoint {W Z : Scheme.{u}} [IsIntegral Z]
    [∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)] {p : W ⟶ Z} [Flat p] [Surjective p]
    [IsAffineHom p] {c : ContCocycle p (ZMod n)} (z : Z ⟶ Spec (.of K)) (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (h : c.TrivialOn (Z.fromSpecStalk (genericPoint Z))) :
    c.IsCoboundary := by
  obtain ⟨b₀, hb₀⟩ := h
  -- the value at a point is that at a generization over the generic point
  have h1 (w : W) : ∃ w'' : (pullback (Z.fromSpecStalk (genericPoint Z)) p : Scheme.{u}),
      pullback.snd (Z.fromSpecStalk (genericPoint Z)) p w'' ⤳ w := by
    obtain ⟨w', hw', hw⟩ := Flat.generalizingMap p
      ((genericPoint_spec Z).specializes (Set.mem_univ (p w)))
    obtain ⟨x, hx⟩ : genericPoint Z ∈ Set.range (Z.fromSpecStalk (genericPoint Z)) := by
      rw [Scheme.range_fromSpecStalk]
      exact specializes_rfl
    obtain ⟨w'', -, hw''⟩ := Scheme.Pullback.exists_preimage_pullback x w' (hx.trans hw.symm)
    exact ⟨w'', hw'' ▸ hw'⟩
  choose γ hγ using h1
  -- the affine open subschemes
  let ι := {V : Z.affineOpens // genericPoint Z ∈ V.1}
  let T : ι → Scheme.{u} := fun V ↦ V.1.1
  let j : ∀ V : ι, T V ⟶ Z := fun V ↦ V.1.1.ι
  have hj (V : ι) : IsAffine (T V) := V.1.2
  have hj' (V : ι) : Nonempty (T V) := ⟨⟨_, V.2⟩⟩
  have hj'' (V : ι) : IsAffine (pullback (j V) p) := isAffine_of_isAffineHom (pullback.fst (j V) p)
  have key (V : ι) : ∃ b : C((pullback (j V) p : Scheme.{u}), ZMod n),
      (c.pull (j V)).HasPrimitive b ∧ ∀ y, b₀ (γ (pullback.snd (j V) p y)) = b y := by
    let g : Spec (Z.presheaf.stalk (genericPoint Z)) ⟶ T V := V.1.1.fromSpecStalkOfMem _ V.2
    have hg : g ≫ j V = Z.fromSpecStalk (genericPoint Z) := V.1.1.fromSpecStalkOfMem_ι _ V.2
    have : IsDominant g := isDominant_fromSpecStalkOfMem V.2
    have : IsIntegral (T V) := isIntegral_of_isOpenImmersion (j V)
    have : IsSchemeTheoreticallyDominant g := .of_isDominant g
    let θ : pullback g (pullback.fst (j V) p) ⟶ pullback (Z.fromSpecStalk (genericPoint Z)) p :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
        rw [← hg, Category.assoc, ← pullback.condition, pullback.condition_assoc])
    let μ : pullback (Z.fromSpecStalk (genericPoint Z)) p ⟶ pullback g (pullback.fst (j V) p) :=
      pullback.lift (pullback.fst _ _) (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by
        rw [Category.assoc, hg, pullback.condition])) (by rw [pullback.lift_fst])
    have hμ : μ ≫ pullback.snd _ _ ≫ pullback.snd (j V) p = pullback.snd _ _ := by
      rw [pullback.lift_snd_assoc, pullback.lift_snd]
    have hμθ : μ ≫ θ = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, hμ, Category.id_comp]
    have hb₁ : ((c.pull (j V)).pull g).HasPrimitive (b₀.comp θ.base.hom) :=
      HasPrimitive.comp (c := c) (w₂ := by
        rw [Category.assoc, ← pullback.condition, pullback.condition_assoc]) (f₂ := g ≫ j V) hb₀ θ
        (𝟙 _) (by rw [pullback.lift_fst, Category.comp_id]) (pullback.lift_snd _ _ _)
    obtain ⟨b, hb, hbb⟩ := exists_hasPrimitive_of_isAffine (c.pull (j V)) (j V ≫ z) hn hζ g
      (exists_appTop_fromSpecStalkOfMem_eq (NeZero.ne n) V.1.2 V.2) hb₁
    refine ⟨b, hb, fun y ↦ ?_⟩
    have h₁ : pullback.snd (j V) p (pullback.snd g (pullback.fst (j V) p)
        (μ (γ (pullback.snd (j V) p y)))) =
        pullback.snd (Z.fromSpecStalk (genericPoint Z)) p (γ (pullback.snd (j V) p y)) :=
      congrArg (fun φ : pullback (Z.fromSpecStalk (genericPoint Z)) p ⟶ W ↦
        φ (γ (pullback.snd (j V) p y))) hμ
    have h₂ : pullback.snd g (pullback.fst (j V) p) (μ (γ (pullback.snd (j V) p y))) ⤳ y := by
      rw [← (pullback.snd (j V) p).isOpenEmbedding.isInducing.specializes_iff, h₁]
      exact hγ _
    rw [← eq_of_specializes b h₂]
    have h₃ := congrArg (fun φ : C(_, ZMod n) ↦ φ (μ (γ (pullback.snd (j V) p y)))) hbb
    refine Eq.trans ?_ h₃.symm
    exact congrArg b₀ (congrArg (fun φ : pullback (Z.fromSpecStalk (genericPoint Z)) p ⟶ _ ↦
      φ (γ (pullback.snd (j V) p y))) hμθ).symm
  choose b hb hb' using key
  obtain ⟨b₁, hb₁, -⟩ := exists_hasPrimitive_of_cover j (fun x ↦ by
    obtain ⟨V, hV, hxV, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    obtain ⟨V, hV, rfl⟩ := hV
    refine ⟨⟨⟨V, hV⟩, ((genericPoint_spec Z).mem_open_set_iff V.isOpen).2 ⟨x, trivial, hxV⟩⟩,
      ⟨x, hxV⟩, rfl⟩) (b₀ ∘ γ) b hb hb'
  exact ⟨b₁, hb₁⟩

end AlgebraicGeometry.ContCocycle
