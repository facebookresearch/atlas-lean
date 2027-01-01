/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CellularResolution
public import MathlibExt.Algebra.Homology.BifunctorColimits
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import MathlibExt.Algebra.Homology.ShortComplex.KernelSequence
public import Mathlib.Algebra.Homology.BifunctorFlip

/-!
# Cellular complexes are flat for the total complex of a bifunctor

Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive functor of Grothendieck abelian categories. The terms of a
complex of `𝒜` that is cellular for a family of objects at which `F` is exact are again such objects
(`flat_of_cell`), and the total complex of `F` at a cellular complex preserves acyclic complexes
(`acyclic_of_cell`) and quasi-isomorphisms (`quasiIso_of_cell`, `quasiIso_of_cell_left`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex MorphismProperty CochainComplex
open scoped ZeroObject

namespace MathlibExt.CellularFlat

open CellularResolution BifunctorColimits TrivialCofibration CellularClass

universe w u₁ u₂ u₃

noncomputable section

variable {𝒜 : Type u₁} [Category.{w} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{w} 𝒜]
  {ℬ : Type u₂} [Category.{w} ℬ] [Abelian ℬ] [IsGrothendieckAbelian.{w} ℬ]
  {𝒟 : Type u₃} [Category.{w} 𝒟] [Abelian 𝒟] [IsGrothendieckAbelian.{w} 𝒟]
  (F : 𝒜 ⥤ ℬ ⥤ 𝒟) [F.Additive] [∀ A, (F.obj A).Additive]
  {ι : Type w} (G : ι → 𝒜)

-- Morphisms that are surjective on morphisms from the generators.
def surjG : MorphismProperty 𝒜 := fun _ N q => ∀ i (x : G i ⟶ N), ∃ y, y ≫ q = x

omit [IsGrothendieckAbelian.{w} 𝒜] in
lemma cof_le (p : ℤ) : gens G ≤ (surjG G).llp.inverseImage
    (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) p) := by
  rintro _ _ _ ⟨⟨i, m⟩⟩
  intro M N q hq
  refine ⟨fun {u v} sq => ?_⟩
  let S := sph G (i, m)
  change S.X p ⟶ M at u
  change (mappingCone (𝟙 S)).X p ⟶ N at v
  have hw : u ≫ q = (mappingCone.inr (𝟙 S)).f p ≫ v := sq.w
  obtain ⟨t, ht⟩ : ∃ t : S.X (p + 1) ⟶ M,
      t ≫ q = (mappingCone.inl (𝟙 S)).v (p + 1) p (by omega) ≫ v := by
    by_cases h : p + 1 = m
    · let e : S.X (p + 1) ≅ G i :=
        HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) m (G i) (p + 1) h
      obtain ⟨y, hy⟩ := hq i (e.inv ≫ (mappingCone.inl (𝟙 S)).v (p + 1) p (by omega) ≫ v)
      exact ⟨e.hom ≫ y, by rw [Category.assoc, hy, Iso.hom_inv_id_assoc]⟩
    · have h0 : IsZero (S.X (p + 1)) := HomologicalComplex.isZero_single_obj_X _ _ _ _ h
      exact ⟨0, h0.eq_of_src _ _⟩
  refine ⟨⟨⟨(mappingCone.fst (𝟙 S)).1.v p (p + 1) rfl ≫ t +
    (mappingCone.snd (𝟙 S)).v p p (add_zero p) ≫ u, ?_, ?_⟩⟩⟩
  · change (mappingCone.inr (𝟙 S)).f p ≫ _ = u
    simp
  · refine mappingCone.ext_from _ (p + 1) p rfl ?_ ?_
    · rw [Preadditive.add_comp, Preadditive.comp_add]
      simp [ht]
    · rw [Preadditive.add_comp, Preadditive.comp_add]
      simp [hw]

omit [IsGrothendieckAbelian.{w} 𝒜] in
instance preserves_eval [HasColimitsOfSize.{w, w} 𝒜] (p : ℤ) : PreservesColimitsOfSize.{w, w}
    (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) p) := ⟨fun {_} _ => inferInstance⟩

variable {G}

-- The terms of a cellular complex are retracts of sums of generators.
lemma exists_section {A : CochainComplex 𝒜 ℤ} (hA : Cell G A) (p : ℤ) :
    ∃ s : A.X p ⟶ ∐ (fun x : Σ i, (G i ⟶ A.X p) => G x.1),
      s ≫ Sigma.desc (fun x : Σ i, (G i ⟶ A.X p) => x.2) = 𝟙 _ := by
  have h1 : (surjG G).llp ((0 : (0 : CochainComplex 𝒜 ℤ) ⟶ A).f p) :=
    llp_rlp_le_inverseImage (gens G) (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) p)
      (surjG G).llp (cof_le G p) _ hA
  have h2 : surjG G (Sigma.desc (fun x : Σ i, (G i ⟶ A.X p) => x.2)) := fun i x =>
    ⟨Sigma.ι (fun x : Σ i, (G i ⟶ A.X p) => G x.1) ⟨i, x⟩, Sigma.ι_comp_desc _ _⟩
  have := h1 _ h2
  have sq : CommSq (0 : (0 : CochainComplex 𝒜 ℤ).X p ⟶ ∐ (fun x : Σ i, (G i ⟶ A.X p) => G x.1))
      ((0 : (0 : CochainComplex 𝒜 ℤ) ⟶ A).f p)
      (Sigma.desc (fun x : Σ i, (G i ⟶ A.X p) => x.2)) (𝟙 _) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_right⟩

variable [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] [hG₁ : ∀ i, PreservesFiniteLimits (F.obj (G i))]

omit [IsGrothendieckAbelian.{w} ℬ] [F.Additive] in
/-- **Terms of a cellular complex are flat.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a bifunctor of abelian
categories, additive in the second variable, where `𝒜` and `𝒟` are Grothendieck abelian categories.
Assume that `A ↦ F A B` preserves small colimits for every `B`, that `F A` is right exact for every
`A`, and that `F (G i)` is left exact for every member of a small family `G` of objects of `𝒜`. If a
cochain complex `A` of `𝒜` is cellular for `G`, then `F Aᵖ` is left exact for every `p`. -/
lemma flat_of_cell {A : CochainComplex 𝒜 ℤ} (hA : Cell G A) (p : ℤ) :
    PreservesFiniteLimits (F.obj (A.X p)) := by
  obtain ⟨s, hs⟩ := exists_section hA p
  let g : (Σ i, (G i ⟶ A.X p)) → 𝒜 := fun x => G x.1
  let K : ℬ ⥤ (Discrete (Σ i, (G i ⟶ A.X p)) ⥤ 𝒟) :=
    { obj := fun B => Discrete.functor fun x => (F.obj (g x)).obj B
      map := fun f => Discrete.natTrans fun x => (F.obj (g x.as)).map f }
  have h1 : PreservesFiniteLimits K := by
    refine ⟨fun J _ _ => ⟨fun {K'} => ?_⟩⟩
    apply preservesLimit_of_evaluation
    intro x
    exact ((hG₁ x.as.1).preservesFiniteLimits J).preservesLimit
  have h2 : HasExactColimitsOfShape (Discrete (Σ i, (G i ⟶ A.X p))) 𝒟 := inferInstance
  have h3 := h2.preservesFiniteLimits
  have h4 : PreservesFiniteLimits (K ⋙ colim) := comp_preservesFiniteLimits _ _
  let e : K ⋙ colim ≅ F.obj (∐ g) :=
    NatIso.ofComponents (fun B => (PreservesCoproduct.iso (F.flip.obj B) g).symm) fun {B B'} f => by
      apply colimit.hom_ext
      intro x
      have h7 : ∀ B, colimit.ι (K.obj B) x ≫ (PreservesCoproduct.iso (F.flip.obj B) g).inv =
          (F.map (Sigma.ι g x.as)).app B := fun B => by
        obtain ⟨x⟩ := x
        exact ι_comp_sigmaComparison (F.flip.obj B) g x
      have h8 : colimit.ι (K.obj B) x ≫ (K ⋙ colim).map f =
          (K.map f).app x ≫ colimit.ι (K.obj B') x := ι_colimMap _ _
      change _ ≫ _ ≫ (PreservesCoproduct.iso (F.flip.obj B') g).inv =
        _ ≫ (PreservesCoproduct.iso (F.flip.obj B) g).inv ≫ _
      rw [← Category.assoc, h8, Category.assoc, h7, reassoc_of% (h7 B)]
      exact (F.map (Sigma.ι g x.as)).naturality f
  have h5 : PreservesFiniteLimits (F.obj (∐ g)) := preservesFiniteLimits_of_natIso e
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS => ?_
  refine ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance
    S hS).1, ?_⟩
  have h6 := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 h5 S hS).2
  have h7 : ∀ M, IsSplitMono ((F.map s).app M) := fun M => IsSplitMono.mk'
    ⟨(F.map (Sigma.desc (fun x : Σ i, (G i ⟶ A.X p) => x.2))).app M, by
      rw [← NatTrans.comp_app, ← F.map_comp, hs, F.map_id]
      rfl⟩
  have h8 : Mono ((F.obj (A.X p)).map S.f ≫ (F.map s).app S.X₂) := by
    rw [(F.map s).naturality]
    infer_instance
  exact mono_of_mono _ ((F.map s).app S.X₂)

omit [IsGrothendieckAbelian.{w} 𝒜] [IsGrothendieckAbelian.{w} ℬ]
  [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] hG₁ in
lemma acyclic_cone (S : CochainComplex 𝒜 ℤ) (Z : CochainComplex ℬ ℤ) :
    (T F (mappingCone (𝟙 S)) Z).Acyclic := by
  have h1 : Homotopy (𝟙 (T F (mappingCone (𝟙 S)) Z)) 0 := by
    have h2 := mapBifunctorMapHomotopy₁ (mappingCone.homotopyToZeroOfId S) (𝟙 Z) F
      (ComplexShape.up ℤ)
    refine (Homotopy.ofEq ?_).trans (h2.trans (Homotopy.ofEq ?_))
    · exact (((F.map₂CochainComplex.obj _).map_id Z)).symm
    · ext n i₁ i₂ h
      rw [ι_mapBifunctorMap]
      simp
  intro n
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero, ← homologyMap_id, h1.homologyMap_eq,
    homologyMap_zero]

omit [IsGrothendieckAbelian.{w} 𝒟] in
lemma acyclic_of_iso' {K L : CochainComplex 𝒟 ℤ} (e : K ≅ L) (h : K.Acyclic) : L.Acyclic :=
  fun n => (h n).of_iso e

omit [IsGrothendieckAbelian.{w} 𝒟] in
lemma acyclic_shift {K : CochainComplex 𝒟 ℤ} (h : K.Acyclic) (m : ℤ) :
    HomologicalComplex.Acyclic (K⟦m⟧) := by
  let _ := HasDerivedCategory.standard 𝒟
  rw [← RightDerivedKInjective.isZero_Q_obj_iff] at h ⊢
  exact ((CategoryTheory.shiftFunctor (DerivedCategory 𝒟) m).map_isZero h).of_iso
    ((DerivedCategory.Q.commShiftIso m).app K)

omit [IsGrothendieckAbelian.{w} 𝒜] [IsGrothendieckAbelian.{w} ℬ]
  [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)] in
lemma acyclic_sph {Z : CochainComplex ℬ ℤ} (hZ : Z.Acyclic) (i : ι) (m : ℤ) :
    (T F (sph G (i, m)) Z).Acyclic := by
  let K := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj (G i)
  have h1 : (((F.obj (G i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z).Acyclic := by
    intro n
    exact ShortComplex.Exact.map (hZ n) (F.obj (G i))
  have h2 : (T F K Z).Acyclic := by
    have h3 : ∀ n, IsIso ((γ F (G i) Z).f n) := isIso_γ F (G i) Z
    have h4 : IsIso (γ F (G i) Z) := HomologicalComplex.Hom.isIso_of_components _
    exact acyclic_of_iso' (asIso (γ F (G i) Z)) h1
  have e₁ : K⟦-m⟧ ≅ sph G (i, m) :=
    ((CochainComplex.singleFunctors 𝒜).shiftIso (-m) m 0 (by omega)).app (G i)
  have e₂ := mapBifunctorShift₁Iso K Z F (-m)
  exact acyclic_of_iso' (e₂.symm ≪≫ (T₁ F Z).mapIso e₁) (acyclic_shift h2 (-m))

omit [IsGrothendieckAbelian.{w} 𝒜] [IsGrothendieckAbelian.{w} ℬ]
  [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] hG₁ in
lemma mono_T_cof (Z : CochainComplex ℬ ℤ) (x : ι × ℤ) : Mono ((T₁ F Z).map (cof G x)) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  have h1 : Mono ((H₁ F Z n).map (cof G x)) := by
    have h2 : ∀ i, Mono (((H₁ F Z n).map (cof G x)).app i) := by
      intro i
      have h3 : IsSplitMono ((cof G x).f i.as.1.1) := IsSplitMono.mk' ⟨
        (mappingCone.snd (𝟙 (sph G x))).v i.as.1.1 i.as.1.1 (add_zero _), by simp [cof]⟩
      have h4 : IsSplitMono (((F.flip.obj (Z.X i.as.1.2))).map ((cof G x).f i.as.1.1)) :=
        inferInstance
      exact inferInstanceAs (Mono ((F.flip.obj (Z.X i.as.1.2)).map ((cof G x).f i.as.1.1)))
    exact NatTrans.mono_of_mono_app _
  have h5 : Mono ((H₁ F Z n ⋙ colim).map (cof G x)) :=
    inferInstanceAs (Mono (colim.map ((H₁ F Z n).map (cof G x))))
  have h6 := (iso₁ F Z n).hom.naturality (cof G x)
  have h7 : Mono ((T₁ F Z ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n).map (cof G x) ≫
      (iso₁ F Z n).hom.app _) := by
    rw [h6]
    have h8 : Mono ((iso₁ F Z n).hom.app (sph G x)) := inferInstance
    exact mono_comp _ _
  exact @mono_of_mono _ _ _ _ _ _ _ h7

omit [IsGrothendieckAbelian.{w} ℬ] in
/-- **Cellular complexes preserve acyclic complexes.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive
functor of abelian categories, where `𝒜` and `𝒟` are Grothendieck abelian categories, such that
`A ↦ F A B` preserves small colimits for every `B`, `F A` is right exact for every `A`, and
`F (G i)` is left exact for every member of a small family `G` of objects of `𝒜`. If `A` is
cellular for `G` and `Z` is an acyclic cochain complex of `ℬ`, then the total complex of the
bicomplex `F Aᵖ Z^q` is acyclic. -/
lemma acyclic_of_cell {A : CochainComplex 𝒜 ℤ} (hA : Cell G A) {Z : CochainComplex ℬ ℤ}
    (hZ : Z.Acyclic) : (T F A Z).Acyclic := by
  have h1 : gens G ≤ (trivCof 𝒟).inverseImage (T₁ F Z) := by
    rintro _ _ _ ⟨x⟩
    refine ⟨mono_T_cof F Z x, ?_⟩
    refine ⟨fun n => ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ((exactAt_iff_isZero_homology _ _).1 (acyclic_sph F hZ x.1 x.2 n)).isIso
      ((exactAt_iff_isZero_homology _ _).1 (acyclic_cone F _ Z n)) _
  have h2 := (llp_rlp_le_inverseImage (gens G) (T₁ F Z) (trivCof 𝒟) h1 _ hA).2
  have h3 : QuasiIso ((T₁ F Z).map (0 : (0 : CochainComplex 𝒜 ℤ) ⟶ A)) := h2
  intro n
  rw [exactAt_iff_isZero_homology]
  have h5 : IsZero ((T₁ F Z).obj (0 : CochainComplex 𝒜 ℤ)) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro n
    refine mapBifunctor.hom_ext (K₁ := (0 : CochainComplex 𝒜 ℤ)) (K₂ := Z) (F := F)
      (c := ComplexShape.up ℤ) fun i₁ i₂ h => ?_
    have h6 : IsZero ((F.obj ((0 : CochainComplex 𝒜 ℤ).X i₁)).obj (Z.X i₂)) :=
      ((evaluation ℬ 𝒟).obj (Z.X i₂)).map_isZero (F.map_isZero
        ((HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) i₁).map_isZero (isZero_zero _)))
    exact h6.eq_of_src _ _
  have h4 : IsZero (((T₁ F Z).obj (0 : CochainComplex 𝒜 ℤ)).homology n) :=
    (HomologicalComplex.homologyFunctor 𝒟 (ComplexShape.up ℤ) n).map_isZero h5
  exact h4.of_iso (asIso (homologyMap ((T₁ F Z).map (0 : (0 : CochainComplex 𝒜 ℤ) ⟶ A)) n)).symm

instance instPreservesZeroMorphismsT₂ (A : CochainComplex 𝒜 ℤ) :
    (T₂ F A).PreservesZeroMorphisms := ⟨fun B B' => by
  apply HomologicalComplex.hom_ext
  intro n
  refine mapBifunctor.hom_ext (K₁ := A) (K₂ := B) (F := F)
    (c := ComplexShape.up ℤ) fun i₁ i₂ h => ?_
  refine (ι_mapBifunctorMap (𝟙 A) (0 : B ⟶ B') F (ComplexShape.up ℤ) i₁ i₂ n h).trans ?_
  rw [HomologicalComplex.zero_f, HomologicalComplex.zero_f, CategoryTheory.Functor.map_zero,
    zero_comp, comp_zero]
  exact comp_zero.symm⟩

omit [IsGrothendieckAbelian.{w} ℬ] in
-- Tensoring with a cellular complex preserves short exact sequences of complexes.
lemma shortExact_T₂ {A : CochainComplex 𝒜 ℤ} (hA : Cell G A)
    {S : ShortComplex (CochainComplex ℬ ℤ)} (hS : S.ShortExact) :
    (S.map (T₂ F A)).ShortExact := by
  have := flat_of_cell F hA
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact hS.map_of_exact (T₂ F A ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n)

/-- **Cellular complexes preserve quasi-isomorphisms.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive functor
of Grothendieck abelian categories such that `A ↦ F A B` preserves small colimits for every `B`,
`F A` is right exact for every `A`, and `F (G i)` is left exact for every member of a small family
`G` of objects of `𝒜`. If `A` is cellular for `G`, then every quasi-isomorphism `B ⟶ B'` of cochain
complexes of `ℬ` induces a quasi-isomorphism from the total complex of `F Aᵖ B^q` to that of
`F Aᵖ B'^q`. -/
theorem quasiIso_of_cell {A : CochainComplex 𝒜 ℤ} (hA : Cell G A) {B B' : CochainComplex ℬ ℤ}
    (f : B ⟶ B') [QuasiIso f] : QuasiIso (Tmap F (𝟙 A) f) := by
  let C := mappingCone (𝟙 B)
  have hC : C.Acyclic :=
    (RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone (𝟙 B)).1 inferInstance
  let j : B ⟶ B' ⊞ C := biprod.lift f (mappingCone.inr (𝟙 B))
  have hj : Mono j := by
    have h1 : Mono (j ≫ biprod.snd) := by
      rw [biprod.lift_snd]
      apply HomologicalComplex.mono_of_mono_f
      intro n
      have hs : IsSplitMono ((mappingCone.inr (𝟙 B)).f n) := IsSplitMono.mk' ⟨
        (mappingCone.snd (𝟙 B)).v n n (add_zero n), by simp⟩
      infer_instance
    exact mono_of_mono _ biprod.snd
  let S : ShortComplex (CochainComplex ℬ ℤ) :=
    ShortComplex.mk (biprod.inr : C ⟶ B' ⊞ C) (biprod.fst : B' ⊞ C ⟶ B') (by simp)
  have hS : S.ShortExact := ShortComplex.Splitting.shortExact
    { r := biprod.snd
      s := biprod.inl
      f_r := by simp [S]
      s_g := by simp [S]
      id := by
        change biprod.snd ≫ biprod.inr + biprod.fst ≫ biprod.inl = _
        rw [add_comm]
        exact biprod.total }
  let S' : ShortComplex (CochainComplex ℬ ℤ) :=
    ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hS' : S'.ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := hj
      epi_g := inferInstanceAs (Epi (cokernel.π j)) }
  have h1 : QuasiIso (biprod.fst : B' ⊞ C ⟶ B') := hS.quasiIso_g_iff.2 hC
  have h2 : QuasiIso j := by
    have h3 : QuasiIso (j ≫ (biprod.fst : B' ⊞ C ⟶ B')) := by
      rw [biprod.lift_fst]
      infer_instance
    exact quasiIso_of_comp_right j (biprod.fst : B' ⊞ C ⟶ B')
  have h3 : QuasiIso ((T₂ F A).map (biprod.fst : B' ⊞ C ⟶ B')) :=
    (shortExact_T₂ F hA hS).quasiIso_g_iff.2 (acyclic_of_cell F hA hC)
  have h4 : QuasiIso ((T₂ F A).map j) :=
    (shortExact_T₂ F hA hS').quasiIso_f_iff.2
      (acyclic_of_cell F hA (hS'.quasiIso_f_iff.1 h2))
  have h5 : (T₂ F A).map f = (T₂ F A).map j ≫ (T₂ F A).map (biprod.fst : B' ⊞ C ⟶ B') := by
    rw [← Functor.map_comp, biprod.lift_fst]
  change QuasiIso ((T₂ F A).map f)
  rw [h5]
  infer_instance

section Symmetric

omit [Abelian 𝒜] [IsGrothendieckAbelian.{w} 𝒜] [IsGrothendieckAbelian.{w} ℬ]
  [IsGrothendieckAbelian.{w} 𝒟] [F.Additive] [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] hG₁ in
lemma flip_additive : F.flip.Additive := ⟨fun {M N f g} => by
  ext A
  exact (F.obj A).map_add⟩

omit [IsGrothendieckAbelian.{w} 𝒜] [Abelian ℬ] [IsGrothendieckAbelian.{w} ℬ]
  [IsGrothendieckAbelian.{w} 𝒟] [∀ A, (F.obj A).Additive]
  [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] hG₁ in
lemma flip_obj_additive (B : ℬ) : (F.flip.obj B).Additive := ⟨fun {M N f g} => by
  change (F.map (f + g)).app B = _
  rw [F.map_add]
  rfl⟩

variable {κ : Type w} {G' : κ → ℬ} [∀ A, PreservesColimitsOfSize.{w, w} (F.flip.flip.obj A)]
  [∀ B, PreservesFiniteColimits (F.flip.obj B)]
  [∀ i, PreservesFiniteLimits (F.flip.obj (G' i))]

omit [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]
  [∀ A, PreservesFiniteColimits (F.obj A)] hG₁ in
-- Cellular complexes in the second variable preserve quasi-isomorphisms.
theorem quasiIso_of_cell_right {B : CochainComplex ℬ ℤ} (hB : Cell G' B)
    {A A' : CochainComplex 𝒜 ℤ} (f : A ⟶ A') [QuasiIso f] : QuasiIso (Tmap F f (𝟙 B)) := by
  have h3 := flip_additive F
  have h4 := flip_obj_additive F
  have h1 : QuasiIso (Tmap F.flip (𝟙 B) f) := quasiIso_of_cell F.flip hB f
  have h2 := mapBifunctorFlipIso_hom_naturality f (𝟙 B) F (ComplexShape.up ℤ)
  have h5 : QuasiIso ((mapBifunctorFlipIso A B F (ComplexShape.up ℤ)).hom ≫ Tmap F f (𝟙 B)) := by
    rw [← h2]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left (mapBifunctorFlipIso A B F (ComplexShape.up ℤ)).hom _

/-- **Quasi-isomorphisms between cellular complexes.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive functor
of Grothendieck abelian categories that preserves small colimits in each variable, and `G` and `G'`
small families of objects of `𝒜` and `ℬ` such that `F (G i)` and `A ↦ F A (G' j)` are left exact for
all `i` and `j`. Assume that a morphism `M ⟶ N` of `ℬ` is an epimorphism as soon as every morphism
`G' j ⟶ N` factors through it. Then a quasi-isomorphism `A ⟶ A'` between complexes that are cellular
for `G` induces, for every cochain complex `B` of `ℬ`, a quasi-isomorphism from the total complex of
`F Aᵖ B^q` to that of `F A'ᵖ B^q`. -/
theorem quasiIso_of_cell_left (hG' : ∀ {M N : ℬ} (q : M ⟶ N),
      (∀ i (x : G' i ⟶ N), ∃ y, y ≫ q = x) → Epi q) {A A' : CochainComplex 𝒜 ℤ}
    (hA : Cell G A) (hA' : Cell G A') (f : A ⟶ A') [QuasiIso f] (B : CochainComplex ℬ ℤ) :
    QuasiIso (Tmap F f (𝟙 B)) := by
  let P := (res G').obj B
  let r : P ⟶ B := (ρ G').app B
  have hr : QuasiIso r := quasiIso_ρ G' hG' B
  have h1 : QuasiIso (Tmap F (𝟙 A) r) := quasiIso_of_cell F hA r
  have h2 : QuasiIso (Tmap F (𝟙 A') r) := quasiIso_of_cell F hA' r
  have h3 : QuasiIso (Tmap F f (𝟙 P)) := quasiIso_of_cell_right F (cell_res G' B) f
  have h4 : Tmap F (𝟙 A) r ≫ Tmap F f (𝟙 B) = Tmap F f (𝟙 P) ≫ Tmap F (𝟙 A') r :=
    (F.map₂CochainComplex.map f).naturality r
  have h5 : QuasiIso (Tmap F (𝟙 A) r ≫ Tmap F f (𝟙 B)) := by
    rw [h4]
    infer_instance
  exact quasiIso_of_comp_left (Tmap F (𝟙 A) r) (Tmap F f (𝟙 B))

end Symmetric

end

end MathlibExt.CellularFlat
