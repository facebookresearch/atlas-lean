/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerEvaluation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Category.Grp.AB

/-!
# Exactness of the represented free Čech complex

At each test scheme choose one vertex per nonempty fiber. Prepending it
contracts the augmented chains in all nonnegative degrees. The choices
need not be natural, since presheaf exactness is detected objectwise.
Only surjectivity onto the augmentation target requires the étale topology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace AlgebraicGeometry.BrauerEvaluation

set_option backward.isDefEq.respectTransparency false

private abbrev presheaves := Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}

private abbrev freeP : Scheme.{0} ⥤ presheaves :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{1} ⋙ AddCommGrpCat.free)

private abbrev gen {T X : Scheme.{0}} (x : T ⟶ X) :=
  FreeAbelianGroup.of (ULift.up.{1} x)

private def evalHom {X Y : presheaves} (T : Scheme.{0}) (x : X.obj (op T)) :
    (X ⟶ Y) →+ Y.obj (op T) where
  toFun f := (f.app (op T)).hom x
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev alternating {X Y : Scheme.{0}} {m : ℕ} (f : Fin m → (X ⟶ Y)) :
    freeP.obj X ⟶ freeP.obj Y :=
  ∑ i, (-1 : ℤ) ^ i.val • freeP.map (f i)

private lemma alternating_gen {T X Y : Scheme.{0}} {m : ℕ} (f : Fin m → (X ⟶ Y))
    (x : T ⟶ X) :
    ((alternating f).app (op T)).hom (gen x) =
      ∑ i, (-1 : ℤ) ^ i.val • gen (x ≫ f i) := by
  change evalHom T (gen x) (alternating f) = _
  rw [alternating, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1

private lemma exact_of_insertion {X Y Z : Scheme.{0}} {n : ℕ}
    (f : Fin (n + 2) → (X ⟶ Y)) (g : Fin (n + 1) → (Y ⟶ Z))
    (w : alternating f ≫ alternating g = 0)
    (h : ∀ {T : Scheme.{0}}, (T ⟶ Y) → (T ⟶ X))
    (k : ∀ {T : Scheme.{0}}, (T ⟶ Z) → (freeP.obj Y).obj (op T))
    (hz : ∀ {T : Scheme.{0}} (y : T ⟶ Y), h y ≫ f 0 = y)
    (hs : ∀ {T : Scheme.{0}} (y : T ⟶ Y) (i : Fin (n + 1)),
      gen (h y ≫ f i.succ) = k (y ≫ g i)) :
    (ShortComplex.mk _ _ w).Exact := by
  let S := ShortComplex.mk _ _ w
  have he (T : Scheme.{0}) : (S.map ((evaluation _ _).obj (op T))).Exact := by
    apply ShortComplex.ab_exact_iff_ker_le_range.mpr
    let H : (freeP.obj Y).obj (op T) →+ (freeP.obj X).obj (op T) :=
      FreeAbelianGroup.lift fun y : ULift.{1} (T ⟶ Y) => gen (h y.down)
    let L : (freeP.obj Z).obj (op T) →+ (freeP.obj Y).obj (op T) :=
      FreeAbelianGroup.lift fun z : ULift.{1} (T ⟶ Z) => k z.down
    let F := ((alternating f).app (op T)).hom
    let G := ((alternating g).app (op T)).hom
    have homotopy : F.comp H + L.comp G = AddMonoidHom.id _ := by
      apply FreeAbelianGroup.lift_ext
      rintro ⟨y⟩
      change F (H (gen y)) + L (G (gen y)) = gen y
      have hh : H (gen y) = gen (h y) := FreeAbelianGroup.lift_apply_of _ _
      rw [hh, show F (gen (h y)) = _ from alternating_gen f (h y),
        show G (gen y) = _ from alternating_gen g y, map_sum, Fin.sum_univ_succ]
      have hl (z : T ⟶ Z) : L (gen z) = k z := FreeAbelianGroup.lift_apply_of _ _
      have hl' : (∑ i : Fin (n + 1), L ((-1 : ℤ) ^ i.val • gen (y ≫ g i))) =
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • k (y ≫ g i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, hl]
      rw [hl']
      simp [hz, hs, pow_succ, Finset.sum_neg_distrib, add_assoc]
    intro y hy
    change G y = 0 at hy
    refine ⟨H y, ?_⟩
    have eq := DFunLike.congr_fun homotopy y
    change F (H y) + L (G y) = y at eq
    rwa [hy, map_zero, add_zero] at eq
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext T
  exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (he T.unop))
    (S.mapHomologyIso ((evaluation _ _).obj T)).symm).eq_of_src _ _

variable (f : Arrow Scheme.{0})

private abbrev term (n : ℕ) := f.cechNerve.obj (op ⦋n⦌)
private abbrev diagram (n : ℕ) (_ : Fin (n + 1)) := f.hom
private abbrev aug (n : ℕ) : term f n ⟶ f.right := WidePullback.base (diagram f n)
private abbrev face (n : ℕ) (i : Fin (n + 2)) : term f (n + 1) ⟶ term f n :=
  f.cechNerve.δ i

variable {T : Scheme.{0}}

private lemma lifts {n : ℕ} (y : T ⟶ term f n) :
    ∃ a : T ⟶ f.left, a ≫ f.hom = y ≫ aug f n :=
  ⟨y ≫ WidePullback.π (diagram f n) 0, by rw [Category.assoc, WidePullback.π_arrow]⟩

private def insertVertex {n : ℕ} (y : T ⟶ term f n) : T ⟶ term f (n + 1) :=
  WidePullback.lift (y ≫ aug f n)
    (Fin.cons (α := fun _ => T ⟶ f.left) (lifts f y).choose
      (fun i => y ≫ WidePullback.π (diagram f n) i)) (by
        intro i
        cases i using Fin.cases with
        | zero => exact (lifts f y).choose_spec
        | succ i => simp [aug])

private lemma deleteFirst {n : ℕ} (y : T ⟶ term f n) :
    insertVertex f y ≫ face f n 0 = y := by
  apply WidePullback.hom_ext
  · intro i
    simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, SimplexCategory.δ,
        SimplexCategory.mkHom]
  · simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, aug]

private lemma deleteLater {n : ℕ} (y : T ⟶ term f (n + 1)) (j : Fin (n + 2)) :
    insertVertex f y ≫ face f (n + 1) j.succ = insertVertex f (y ≫ face f n j) := by
  have hb : (y ≫ face f n j) ≫ aug f n = y ≫ aug f (n + 1) := by
    simp [face, SimplicialObject.δ, Arrow.cechNerve, aug]
  have eq : (lifts f (y ≫ face f n j)).choose = (lifts f y).choose := by
    unfold Exists.choose
    congr 1
    simp only [hb]
  apply WidePullback.hom_ext
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Category.assoc, show face f (n + 1) j.succ ≫ WidePullback.π _ 0 =
        WidePullback.π (diagram f (n + 2)) 0 by
          simp [face, SimplicialObject.δ, Arrow.cechNerve, SimplexCategory.δ,
        SimplexCategory.mkHom]]
      simp [insertVertex, eq]
    | succ i =>
      simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, SimplexCategory.δ,
        SimplexCategory.mkHom,
        Fin.succ_succAbove_succ]
  · simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, aug]

private lemma presheaf_exact (n : ℕ) :
    ∃ w : alternating (face f (n + 1)) ≫ alternating (face f n) = 0,
      (ShortComplex.mk _ _ w).Exact := by
  refine ⟨AlternatingFaceMapComplex.d_squared (f.cechNerve ⋙ freeP) n, ?_⟩
  exact exact_of_insertion _ _ _ (insertVertex f) (fun z => gen (insertVertex f z))
    (deleteFirst f) (fun y j => congrArg gen (deleteLater f y j))

private lemma presheaf_exact_zero :
    ∃ w : alternating (face f 0) ≫ freeP.map (aug f 0) = 0,
      (ShortComplex.mk _ _ w).Exact := by
  classical
  have w : alternating (face f 0) ≫ freeP.map (aug f 0) = 0 := by
    let A := (SimplicialObject.Augmented.whiskeringObj _ _ freeP).obj f.augmentedCechNerve
    have e := (AlternatingFaceMapComplex.ε.app A).comm 1 0
    rw [AlternatingFaceMapComplex.ε_app_f_zero, AlternatingFaceMapComplex.ε_app_f_succ,
      zero_comp] at e
    exact e.symm
  let g : Fin 1 → (term f 0 ⟶ f.right) := fun _ => aug f 0
  have hg : freeP.map (aug f 0) = alternating g := by simp [alternating, g]
  refine ⟨w, ?_⟩
  rw [hg] at w
  let k {T : Scheme.{0}} (b : T ⟶ f.right) : (freeP.obj (term f 0)).obj (op T) :=
    if h : ∃ a : T ⟶ f.left, a ≫ f.hom = b then
      gen (WidePullback.lift (arrows := diagram f 0) b (fun _ => h.choose)
        (fun _ => h.choose_spec))
    else 0
  have h := exact_of_insertion (face f 0) g w (insertVertex f) k (deleteFirst f)
  have eq : ∀ {T : Scheme.{0}} (y : T ⟶ term f 0) (i : Fin 1),
      gen (insertVertex f y ≫ face f 0 i.succ) = k (y ≫ g i) := by
    intro T y i
    fin_cases i
    dsimp only [k, g]
    rw [dite_eq_left (lifts f y)]
    apply congrArg gen
    apply WidePullback.hom_ext
    · intro j
      fin_cases j
      simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, SimplexCategory.δ,
        SimplexCategory.mkHom]
    · simp [insertVertex, face, SimplicialObject.δ, Arrow.cechNerve, aug]
  simpa only [← hg] using h eq

/-- For a small scheme `X` and a big étale sheaf of abelian groups in universe one,
evaluation on the lifted identity gives the additive equivalence from maps out of
the represented free sheaf to sections over `X`, by `uliftYonedaEquiv` and the two
adjunctions. -/
public def representedFreeEquiv (X : Scheme.{0}) (F : EtaleAb) :
    (representedFreeSheaf.obj X ⟶ F) ≃+ F.obj.obj (op X) :=
  let e := ((sheafificationAdjunction _ _).homEquiv (freeRepresentablePresheaf X) F).trans
    (((AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ).homEquiv
      (liftedRepresentable X) F.obj).trans uliftYonedaEquiv.{1})
  { e with
    map_add' := by
      intro a b
      let d := (sheafificationAdjunction _ _).homAddEquiv (freeRepresentablePresheaf X) F
      change ((d (a + b)).app (op X)).hom (gen (𝟙 X)) = _
      rw [map_add]
      rfl }

/-- Under `representedFreeEquiv`, precomposition by the free sheaf map of a morphism
of small schemes is restriction of sections of the big étale sheaf `F`, by
`uliftYonedaEquiv_naturality` and naturality of the adjunctions. -/
public lemma representedFreeEquiv_map {X Y : Scheme.{0}} {F : EtaleAb} (p : X ⟶ Y)
    (a : representedFreeSheaf.obj Y ⟶ F) :
    representedFreeEquiv X F (representedFreeSheaf.map p ≫ a) =
      F.obj.map p.op (representedFreeEquiv Y F a) := by
  let d := (sheafificationAdjunction Scheme.etaleTopology AddCommGrpCat.{1})
  let e := (AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ)
  change uliftYonedaEquiv.{1} (e.homEquiv _ F.obj
    (d.homEquiv _ F ((presheafToSheaf _ _).map
      (((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map
        (uliftYoneda.{1}.map p)) ≫ a))) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality _ p.op).symm

/-- The image under `representedFreeEquiv` of the map defined by a unit on a small
scheme is its section of the associated big étale multiplicative sheaf, by
`AddEquiv.eq_symm_apply` for the evaluation equivalence. -/
public lemma representedFreeEquiv_unitSectionMap (X : Scheme.{0})
    (s : unitsPresheaf.obj (op X)) :
    representedFreeEquiv X gmSheaf (unitSectionMap X s) = unitSection X s := by
  exact (AddEquiv.eq_symm_apply (representedFreeEquiv X gmSheaf)).mp rfl

private lemma epi_cover (hf : Presieve.singleton f.hom ∈ Scheme.etalePrecoverage f.right) :
    Epi (representedFreeSheaf.map f.hom) where
  left_cancellation {F} a b h := by
    have hs := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{1})).mp F.property
    have hsep := (Presieve.isSheafFor_iff_generate _).mpr
      (hs.isSheafFor _ (Precoverage.generate_mem_toGrothendieck hf))
    apply (representedFreeEquiv _ F).injective
    apply Presieve.isSeparatedFor_singleton.mp hsep.isSeparatedFor
    exact (representedFreeEquiv_map f.hom a).symm.trans
      ((congrArg (representedFreeEquiv _ F) h).trans (representedFreeEquiv_map f.hom b))

private lemma epi_aug (hf : Presieve.singleton f.hom ∈ Scheme.etalePrecoverage f.right) :
    Epi (representedFreeSheaf.map (aug f 0)) := by
  have := epi_cover f hf
  let j : f.left ⟶ term f 0 :=
    WidePullback.lift f.hom (fun _ => 𝟙 _) (by intro i; exact Category.id_comp _)
  apply epi_of_epi_fac (f := representedFreeSheaf.map j) (h := representedFreeSheaf.map f.hom)
  rw [← Functor.map_comp, show j ≫ aug f 0 = f.hom from WidePullback.lift_base _ _ _ _]

private abbrev sheaves := presheafToSheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1}

variable {K : Type} [Field K]

private abbrev complex (P : GaloisCechChart K) :=
  (alternatingFaceMapComplex EtaleAb).obj (augmentedFreeCech P).left

variable (P : GaloisCechChart K)

private lemma boundary (n : ℕ) :
    sheaves.map (alternating (face (galoisCover P) n)) =
      (complex P).d (n + 1) n := by
  rw [alternating, Functor.map_sum, alternatingFaceMapComplex_obj_d,
    AlternatingFaceMapComplex.objD]
  apply Finset.sum_congr rfl
  intro i _
  rw [Functor.map_zsmul]
  rfl

private lemma cover_mem :
    Presieve.singleton (galoisCover P).hom ∈ Scheme.etalePrecoverage (galoisCover P).right := by
  apply (Scheme.singleton_mem_precoverage_iff _ _).mpr
  refine ⟨?_, P.etale⟩
  intro y
  exact ⟨(default : PrimeSpectrum P.E), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩

private lemma quasiIso_augmentation :
    QuasiIso (AlternatingFaceMapComplex.ε.app (augmentedFreeCech P)) := by
  let e := AlternatingFaceMapComplex.ε.app (augmentedFreeCech P)
  refine ⟨fun i => ?_⟩
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp)
      (by simp) (by simp)]
    obtain ⟨w, he⟩ := presheaf_exact_zero (galoisCover P)
    have hm := he.map sheaves
    change (ShortComplex.mk (sheaves.map _) (sheaves.map _) _).Exact at hm
    have heq : e.f 0 = representedFreeSheaf.map (aug (galoisCover P) 0) :=
      AlternatingFaceMapComplex.ε_app_f_zero _
    constructor
    · change (ShortComplex.mk ((complex P).d 1 0) (e.f 0) _).Exact
      convert! hm using 2
      · exact (boundary P 0).symm
    · change Epi (e.f 0)
      rw [heq]
      exact epi_aug _ (cover_mem P)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ (n + 2) _ n (by simp) (by simp)]
    obtain ⟨w, he⟩ := presheaf_exact (galoisCover P) n
    have hm := he.map sheaves
    change (ShortComplex.mk (sheaves.map _) (sheaves.map _) _).Exact at hm
    change (ShortComplex.mk ((complex P).d (n + 2) (n + 1)) ((complex P).d (n + 1) n) _).Exact
    convert! hm using 2
    · exact (boundary P (n + 1)).symm
    · exact (boundary P n).symm

/-- For every finite Galois chart of a field the canonical augmentation from the
represented free Čech complex on the big étale site, extended by `n ↦ -n`, is a
quasi-isomorphism. -/
public theorem geometricCechAugmentation_quasiIso :
    QuasiIso (geometricCechAugmentation P) := by
  have := quasiIso_augmentation P
  unfold geometricCechAugmentation
  infer_instance

end AlgebraicGeometry.BrauerEvaluation
