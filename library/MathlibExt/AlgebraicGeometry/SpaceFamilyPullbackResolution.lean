/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Computing the counit on complexes with projective stalks up to homotopy

A functorial resolution by good objects suffices when the functor sends
quasi-isomorphisms between good objects to isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

noncomputable section
universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {Q : C ⥤ D} (W : MorphismProperty C) [Q.IsLocalization W]
  {T : C ⥤ E} {U : D ⥤ E} (β : Q ⋙ U ⟶ T) [U.IsLeftDerivedFunctor β W]

/-- For a localization `Q` at `W`, a left derived comparison is invertible at an object
where `T` inverts its resolution map. The resolution is functorial, consists of `W`-maps,
and turns `W` into isomorphisms after applying `T`. -/
public theorem counit_of_resolution (P : C ⥤ C) (ε : P ⟶ 𝟭 C) (e : ∀ X, W (ε.app X))
    (h : W.IsInvertedBy (P ⋙ T)) (X : C) (hx : IsIso (T.map (ε.app X))) : IsIso (β.app X) := by
  let F := Localization.lift (P ⋙ T) h Q
  let d : Q ⋙ F ≅ P ⋙ T := Localization.fac (P ⋙ T) h Q
  let α : Q ⋙ F ⟶ T := d.hom ≫ whiskerRight ε T
  let l := U.leftDerivedLift β W F α
  let η : P ⋙ (Q ⋙ U) ⟶ Q ⋙ U := whiskerRight ε (Q ⋙ U)
  have : ∀ A, IsIso (η.app A) := fun A => by
    have := Localization.inverts Q W _ (e A)
    exact U.map_isIso (Q.map (ε.app A))
  have : IsIso η := NatIso.isIso_of_isIso_app η
  let I := Localization.whiskeringLeftFunctor' Q W E
  let b : Q ⋙ U ⟶ Q ⋙ F := inv η ≫ whiskerLeft P β ≫ d.inv
  let r : U ⟶ F := I.preimage b
  have hr : whiskerLeft Q r ≫ α = β := by
    rw [show whiskerLeft Q r = b from I.map_preimage b]
    dsimp only [b, α]
    rw [Category.assoc, Category.assoc, d.inv_hom_id_assoc, IsIso.inv_comp_eq]
    ext A
    exact (β.naturality (ε.app A)).symm
  have hrl : r ≫ l = 𝟙 U := by
    apply U.leftDerived_ext β W
    rw [whiskerLeft_comp, Category.assoc, show whiskerLeft Q l ≫ β = α from
      U.leftDerived_fac β W F α, hr]
    exact (Category.id_comp β).symm
  have i : IsIso (α.app X) := by
    change IsIso (d.hom.app X ≫ T.map (ε.app X))
    infer_instance
  refine ⟨⟨inv (α.app X) ≫ l.app (Q.obj X), ?_, ?_⟩⟩
  · have H : r.app (Q.obj X) ≫ α.app X = β.app X := congr_app hr X
    rw [← H, Category.assoc, IsIso.hom_inv_id_assoc]
    exact congr_app hrl (Q.obj X)
  · rw [Category.assoc, show l.app (Q.obj X) ≫ β.app X = α.app X from
      U.leftDerived_fac_app β W F α X, IsIso.inv_hom_id]

end

variable {A : Type*} [Category* A] [Abelian A]

/-- In an abelian category, a jointly conservative family of additive functors to module
categories preserving finite limits and `u`-small colimits. Every object has a functorial
epimorphism onto it whose source becomes projective under every test. -/
public structure Tests (A : Type*) [Category* A] [Abelian A] where
  index : Type (u + 1)
  ring : index → CommRingCat.{u}
  fiber : ∀ i, A ⥤ ModuleCat.{u} (ring i)
  [additive : ∀ i, (fiber i).Additive]
  [limits : ∀ i, PreservesFiniteLimits (fiber i)]
  [colimits : ∀ i, PreservesColimitsOfSize.{u,u} (fiber i)]
  detect : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), (∀ i, IsIso ((fiber i).map f)) → IsIso f
  cover : A ⥤ A
  counit : cover ⟶ 𝟭 A
  [epi : ∀ X, Epi (counit.app X)]
  projective : ∀ X i, Projective ((fiber i).obj (cover.obj X))

attribute [instance] Tests.additive Tests.limits Tests.colimits Tests.epi

/-- K-projectivity after each of the specified module tests. -/
@[expose] public def Tests.Good (S : Tests.{u} A) (K : CochainComplex A ℤ) : Prop :=
  ∀ i, CochainComplex.IsKProjective (((S.fiber i).mapHomologicalComplex (.up ℤ)).obj K)

/-- Quasi-isomorphisms are detected by the given conservative exact family of tests. -/
public theorem Tests.detect_quasi (S : Tests.{u} A) {K M : CochainComplex A ℤ} (a : K ⟶ M)
    (h : ∀ i, QuasiIso (((S.fiber i).mapHomologicalComplex (.up ℤ)).map a)) : QuasiIso a := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply S.detect
  intro i
  let T := S.fiber i
  let b := (HomologicalComplex.shortComplexFunctor A (.up ℤ) n).map a
  have := h i
  have hi : IsIso (ShortComplex.homologyMap (T.mapShortComplex.map b)) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap
      (((S.fiber i).mapHomologicalComplex (.up ℤ)).map a) n))
  change IsIso (T.map (ShortComplex.homologyMap b))
  rw [← isIso_comp_left_iff (ShortComplex.mapHomologyIso (K.sc n) T).hom,
    ← ShortComplex.mapHomologyIso_hom_naturality b T]
  infer_instance

namespace Cell

open ZeroObject

set_option backward.isDefEq.respectTransparency false

/-- A finite stage, functorial in the complex to be resolved. -/
private structure Stage (A : Type*) [Category* A] [Abelian A] where
  P : CochainComplex A ℤ ⥤ CochainComplex A ℤ
  π : P ⟶ 𝟭 _

variable (S : Tests.{u} A) (D : Stage A) (K : CochainComplex A ℤ) (n : ℤ)

private abbrev δ := (D.P.obj K).d (n + 1) (n + 1 + 1)
private abbrev right := kernel.ι (δ D K n) ≫ (D.π.app K).f (n + 1)
private abbrev pairs := pullback (K.d n (n + 1)) (right D K n)
private abbrev k : pairs D K n ⟶ K.X n := pullback.fst _ _
private abbrev z : pairs D K n ⟶ (D.P.obj K).X (n + 1) :=
  pullback.snd _ _ ≫ kernel.ι (δ D K n)

@[reassoc (attr := simp)]
private theorem z_d : z D K n ≫ δ D K n = 0 := by
  simp [z]

@[reassoc]
private theorem pair_eq : k D K n ≫ K.d n (n + 1) = z D K n ≫ (D.π.app K).f (n + 1) := by
  rw [z, Category.assoc]
  exact pullback.condition

private theorem pair_ext {B : A} {f g : B ⟶ pairs D K n} (hk : f ≫ k D K n = g ≫ k D K n)
    (hz : f ≫ z D K n = g ≫ z D K n) : f = g := by
  apply pullback.hom_ext hk
  apply (cancel_mono (kernel.ι (δ D K n))).mp
  simpa only [Category.assoc, z] using hz

section
variable {K} {L : CochainComplex A ℤ} (a : K ⟶ L)

private def pairMap : pairs D K n ⟶ pairs D L n := by
  let y := z D K n ≫ (D.P.map a).f (n + 1)
  have h : y ≫ δ D L n = 0 := by
    unfold y δ
    rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, z_d, zero_comp]
  refine pullback.lift (k D K n ≫ a.f n) (kernel.lift _ y h) ?_
  have w : (D.P.map a).f (n + 1) ≫ (D.π.app L).f (n + 1) =
      (D.π.app K).f (n + 1) ≫ a.f (n + 1) :=
    congrArg (fun b => b.f (n + 1)) (D.π.naturality a)
  unfold right y
  rw [← Category.assoc, kernel.lift_ι, Category.assoc, Category.assoc, w,
    HomologicalComplex.Hom.comm, ← Category.assoc, pair_eq, Category.assoc]

@[reassoc (attr := simp)]
private theorem pairMap_k : pairMap D n a ≫ k D L n = k D K n ≫ a.f n :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem pairMap_z : pairMap D n a ≫ z D L n = z D K n ≫ (D.P.map a).f (n + 1) := by
  unfold pairMap z
  rw [← Category.assoc, pullback.lift_snd, kernel.lift_ι]

end

private def generators (n : ℤ) : CochainComplex A ℤ ⥤ A where
  obj K := pairs D K n
  map a := pairMap D n a
  map_id K := by apply pair_ext <;> simp
  map_comp a b := by apply pair_ext <;> simp

private abbrev layer (n : ℤ) := generators D n ⋙ S.cover
private abbrev gen : (layer S D n).obj K ⟶ pairs D K n := S.counit.app _
private abbrev term := (D.P.obj K).X n ⊞ (layer S D n).obj K
private abbrev boundary : (layer S D n).obj K ⟶ (D.P.obj K).X (n + 1) := gen S D K n ≫ z D K n
private abbrev differential : term S D K n ⟶ term S D K (n + 1) :=
  biprod.desc ((D.P.obj K).d n (n + 1)) (boundary S D K n) ≫ biprod.inl

private def nextObj : CochainComplex A ℤ :=
  CochainComplex.of (term S D K) (differential S D K) (by
    intro n
    apply biprod.hom_ext' <;> simp [differential, boundary, z])

@[simp]
private theorem next_d : (nextObj S D K).d n (n + 1) = differential S D K n :=
  CochainComplex.of_d ..

private def enlarge : CochainComplex A ℤ ⥤ CochainComplex A ℤ where
  obj K := nextObj S D K
  map {K L} a := {
    f := fun n => biprod.map ((D.P.map a).f n) ((layer S D n).map a)
    comm' := by
      intro i j h
      change i + 1 = j at h
      subst j
      rw [next_d, next_d]
      apply biprod.hom_ext'
      · simp [differential]
      · have h : (layer S D i).map a ≫ gen S D L i = gen S D K i ≫ pairMap D i a :=
          S.counit.naturality (pairMap D i a)
        simp only [differential, boundary, Category.assoc, biprod.inr_map_assoc,
          biprod.inr_desc_assoc, biprod.inl_map]
        rw [← Category.assoc, h, Category.assoc, pairMap_z_assoc] }
  map_id K := by
    ext n
    apply biprod.hom_ext' <;>
      simp only [comp_obj, map_id, HomologicalComplex.id_f, Functor.comp_map, biprod.inl_map,
        biprod.inr_map, Category.id_comp] <;> exact (Category.comp_id _).symm
  map_comp a b := by ext n; apply biprod.hom_ext' <;> simp

private def nextStage : Stage A where
  P := enlarge S D
  π := {
    app := fun K => {
      f := fun n => biprod.desc ((D.π.app K).f n) (gen S D K n ≫ k D K n)
      comm' := by
        intro i j h
        change i + 1 = j at h
        subst j
        change _ ≫ K.d i (i + 1) = (nextObj S D K).d i (i + 1) ≫ _
        rw [next_d]
        apply biprod.hom_ext' <;> simp [differential, boundary, pair_eq] }
    naturality := by
      intro K L a
      ext n
      have w : (D.P.map a).f n ≫ (D.π.app L).f n = (D.π.app K).f n ≫ a.f n :=
        congrArg (fun b => b.f n) (D.π.naturality a)
      have h : (layer S D n).map a ≫ gen S D L n = gen S D K n ≫ pairMap D n a :=
        S.counit.naturality (pairMap D n a)
      apply biprod.hom_ext'
      · simp [enlarge, w]
      · simp only [HomologicalComplex.comp_f, enlarge, biprod.inr_map_assoc, biprod.inr_desc,
          biprod.inr_desc_assoc, Functor.id_map]
        rw [← Category.assoc, h, Category.assoc, pairMap_k, Category.assoc] }

private def inclusion : D.P ⟶ (nextStage S D).P where
  app K := {
    f := fun _ => biprod.inl
    comm' := by
      intro i j h
      change i + 1 = j at h
      subst j
      change _ ≫ (nextObj S D K).d i (i + 1) = _
      rw [next_d]
      simp [differential] }
  naturality _ _ _ := by ext n; simp [nextStage, enlarge]

private def stage : ℕ → Stage A
  | 0 => ⟨(Functor.const _).obj (0 : CochainComplex A ℤ), 0⟩
  | m + 1 => nextStage S (stage m)

private def tower : ℕ ⥤ (CochainComplex A ℤ ⥤ CochainComplex A ℤ) :=
  Functor.ofSequence (X := fun m => (stage S m).P) (fun m => inclusion S (stage S m))

private def towerCocone : Cocone (tower S) where
  pt := 𝟭 _
  ι := NatTrans.ofSequence (F := tower S) (G := (Functor.const ℕ).obj (𝟭 _))
    (fun m => (stage S m).π) (by
    intro m
    have h : (tower S).map (homOfLE (m.le_add_right 1)) = inclusion S (stage S m) :=
      Functor.ofSequence_map_homOfLE_succ (X := fun m => (stage S m).P)
        (fun k => inclusion S (stage S k)) m
    erw [h]
    change inclusion S (stage S m) ≫ (nextStage S (stage S m)).π = (stage S m).π ≫ 𝟙 _
    ext K n
    simp [inclusion, nextStage])

variable [HasColimitsOfShape ℕ A]

private abbrev total : CochainComplex A ℤ ⥤ CochainComplex A ℤ := colimit (tower S)
private abbrev augmentation : total S ⟶ 𝟭 _ := colimit.desc _ (towerCocone S)
private abbrev ι (m : ℕ) : (stage S m).P.obj K ⟶ (total S).obj K := (colimit.ι (tower S) m).app K

@[reassoc]
private theorem ι_augmentation (m : ℕ) : ι S K m ≫ (augmentation S).app K = (stage S m).π.app K :=
  congr_app (colimit.ι_desc (towerCocone S) m) K

@[reassoc]
private theorem inc_ι (m : ℕ) :
    (inclusion S (stage S m)).app K ≫ ι S K (m + 1) = ι S K m := by
  have h := colimit.w (tower S) (homOfLE (Nat.le_add_right m 1))
  rw [tower, Functor.ofSequence_map_homOfLE_succ] at h
  exact congr_app h K

private abbrev evalAt (t : S.index) (n : ℤ) :=
  (evaluation _ _).obj K ⋙ HomologicalComplex.eval A (.up ℤ) n ⋙ S.fiber t

private def limitAt (t : S.index) (n : ℤ) :
    IsColimit ((evalAt S K t n).mapCocone (colimit.cocone (tower S))) := by
  have h : PreservesColimitsOfShape ℕ (S.fiber t) := by
    have := S.colimits t
    have h' : PreservesColimitsOfSize.{0, 0} (S.fiber t) :=
      preservesColimitsOfSize_shrink.{0, u, 0, u} _
    infer_instance
  exact isColimitOfPreserves _ (colimit.isColimit _)

section Extension

variable {B : Type*} [Category* B] [Abelian B]
  {P Q L : CochainComplex B ℤ}

private theorem homotopy_eq {b : P ⟶ L} (H : Homotopy b 0) (n : ℤ) :
    b.f n = P.d n (n + 1) ≫ H.hom (n + 1) n + H.hom n (n - 1) ≫ L.d (n - 1) n := by
  have h := H.comm n
  rw [dNext_eq H.hom (ComplexShape.up_mk n (n + 1) rfl), prevD_eq H.hom (sub_add_cancel n 1),
    HomologicalComplex.zero_f, add_zero] at h
  exact h

private theorem extend (a : P ⟶ Q) (b : Q ⟶ L) (c : P ⟶ L) (h : a ≫ b = c)
    (H : Homotopy c 0) (hL : L.Acyclic) (N : ℤ → B) (hN : ∀ i, Projective (N i))
    (u : ∀ i, N i ⟶ Q.X i) (d : ∀ i, N i ⟶ P.X (i + 1))
    (hd : ∀ i, u i ≫ Q.d i (i + 1) = d i ≫ a.f (i + 1))
    (hs : ∀ i, d i ≫ P.d (i + 1) (i + 1 + 1) = 0)
    (split : ∀ i, ∃ (r : Q.X i ⟶ P.X i) (s : Q.X i ⟶ N i),
      a.f i ≫ r = 𝟙 _ ∧ a.f i ≫ s = 0 ∧ u i ≫ r = 0 ∧ u i ≫ s = 𝟙 _ ∧
      r ≫ a.f i + s ≫ u i = 𝟙 _) :
    ∃ H' : Homotopy b 0, ∀ i j, a.f i ≫ H'.hom i j = H.hom i j := by
  choose r s ar ass ur us tot using split
  let w (i : ℤ) := u i ≫ b.f i - d i ≫ H.hom (i + 1) i
  have cycle (i) : w i ≫ L.d i (i + 1) = 0 := by
    have h₁ : a.f (i + 1) ≫ b.f (i + 1) = c.f (i + 1) := congrArg (fun g => g.f (i + 1)) h
    have hc := homotopy_eq H (i + 1)
    rw [add_sub_cancel_right] at hc
    unfold w
    rw [Preadditive.sub_comp, Category.assoc, b.comm, ← Category.assoc, hd, Category.assoc,
      h₁, hc, Preadditive.comp_add, ← Category.assoc, hs, zero_comp, zero_add,
      Category.assoc, sub_self]
  have lift (i j : ℤ) (h : (ComplexShape.up ℤ).Rel j i) :
      ∃ l : N i ⟶ L.X j, l ≫ L.d j i = w i := by
    have ex := (L.exactAt_iff' j i (i + 1) ((ComplexShape.up ℤ).prev_eq' h)
      ((ComplexShape.up ℤ).next_eq' rfl)).mp (hL i)
    exact ⟨ex.liftFromProjective (w i) (cycle i), ex.liftFromProjective_comp (w i) (cycle i)⟩
  let t (i j : ℤ) : Q.X i ⟶ L.X j := if h : (ComplexShape.up ℤ).Rel j i then
    r i ≫ H.hom i j + s i ≫ (lift i j h).choose else 0
  have eq (i j) : a.f i ≫ t i j = H.hom i j := by
    unfold t
    split
    · rw [Preadditive.comp_add, ← Category.assoc, ar, Category.id_comp, ← Category.assoc,
        ass, zero_comp, add_zero]
    · rw [comp_zero, H.zero _ _ (by assumption)]
  refine ⟨⟨t, fun i j h => dite_eq_right h, ?_⟩, eq⟩
  intro i
  have prev : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
  rw [dNext_eq t (ComplexShape.up_mk i (i + 1) rfl), prevD_eq t prev,
    HomologicalComplex.zero_f, add_zero]
  have ext {Z : B} (m n : Q.X i ⟶ Z) (l : a.f i ≫ m = a.f i ≫ n)
      (k : u i ≫ m = u i ≫ n) : m = n := by
    rw [← Category.id_comp m, ← Category.id_comp n, ← tot, Preadditive.add_comp,
      Preadditive.add_comp, Category.assoc, Category.assoc, l, k, Category.assoc, Category.assoc]
  apply ext
  · rw [Preadditive.comp_add, ← Category.assoc, a.comm, Category.assoc, eq,
      ← Category.assoc (a.f i) (t _ _), eq, ← homotopy_eq H]
    exact congrArg (fun g => g.f i) h
  · have ht : u i ≫ t i (i - 1) = (lift i (i - 1) prev).choose := by
      unfold t
      rw [dite_eq_left prev, Preadditive.comp_add, ← Category.assoc, ur, zero_comp,
        zero_add, ← Category.assoc, us, Category.id_comp]
    rw [Preadditive.comp_add, ← Category.assoc, hd, Category.assoc, eq, ← Category.assoc (u i),
      ht, (lift i (i - 1) prev).choose_spec]
    exact (add_sub_cancel _ _).symm

end Extension

variable (t : S.index)

private abbrev test := (S.fiber t).mapHomologicalComplex (.up ℤ)
private abbrev I (m : ℕ) := (test S t).map (ι S K m)
private abbrev J (m : ℕ) : (test S t).obj ((stage S m).P.obj K) ⟶
    (test S t).obj ((stage S (m + 1)).P.obj K) :=
  (test S t).map ((inclusion S (stage S m)).app K)
private abbrev N (m : ℕ) (i : ℤ) := (S.fiber t).obj ((layer S (stage S m) i).obj K)
private abbrev j (m : ℕ) (i : ℤ) : N S K t m i ⟶
    ((test S t).obj ((stage S (m + 1)).P.obj K)).X i :=
  (S.fiber t).map (biprod.inr : (layer S (stage S m) i).obj K ⟶ term S (stage S m) K i)
private abbrev bd (m : ℕ) (i : ℤ) := (S.fiber t).map (boundary S (stage S m) K i)

omit [HasColimitsOfShape ℕ A] in
private theorem j_d (m : ℕ) (i : ℤ) :
    j S K t m i ≫ ((test S t).obj ((stage S (m + 1)).P.obj K)).d i (i + 1) =
      bd S K t m i ≫ (J S K t m).f (i + 1) := by
  change (S.fiber t).map biprod.inr ≫ (S.fiber t).map ((nextObj S (stage S m) K).d i (i + 1)) =
    (S.fiber t).map (boundary S (stage S m) K i) ≫ (S.fiber t).map biprod.inl
  rw [next_d, ← Functor.map_comp, differential, biprod.inr_desc_assoc, Functor.map_comp]

omit [HasColimitsOfShape ℕ A] in
private theorem j_split (m : ℕ) (i : ℤ) :
    ∃ (r : _ ⟶ _) (s : _ ⟶ N S K t m i), (J S K t m).f i ≫ r = 𝟙 _ ∧
      (J S K t m).f i ≫ s = 0 ∧ j S K t m i ≫ r = 0 ∧ j S K t m i ≫ s = 𝟙 _ ∧
      r ≫ (J S K t m).f i + s ≫ j S K t m i = 𝟙 _ := by
  let X := ((stage S m).P.obj K).X i
  let Y := (layer S (stage S m) i).obj K
  let F := S.fiber t
  refine ⟨F.map (biprod.fst : X ⊞ Y ⟶ X), F.map (biprod.snd : X ⊞ Y ⟶ Y), ?_, ?_, ?_, ?_, ?_⟩
  · exact (F.map_comp biprod.inl biprod.fst).symm.trans (by rw [biprod.inl_fst, F.map_id]; rfl)
  · exact (F.map_comp biprod.inl biprod.snd).symm.trans (by rw [biprod.inl_snd, F.map_zero])
  · exact (F.map_comp biprod.inr biprod.fst).symm.trans (by rw [biprod.inr_fst, F.map_zero])
  · exact (F.map_comp biprod.inr biprod.snd).symm.trans (by rw [biprod.inr_snd, F.map_id])
  · change F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr =
      𝟙 (F.obj (X ⊞ Y))
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]

private theorem good : CochainComplex.IsKProjective ((test S t).obj ((total S).obj K)) := by
  constructor
  intro L b hb
  let H (m : ℕ) := Homotopy (I S K t m ≫ b) 0
  have first : Nonempty (H 0) := by
    refine ⟨Homotopy.ofEq ?_⟩
    ext1 n
    have : IsZero (((test S t).obj ((stage S 0).P.obj K)).X n) := by
      change IsZero ((S.fiber t).obj ((0 : CochainComplex A ℤ).X n))
      exact Functor.map_isZero _ (Functor.map_isZero (HomologicalComplex.eval A (.up ℤ) n)
        (isZero_zero _))
    exact this.eq_of_src _ _
  have step (m) (h : H m) : ∃ k : H (m + 1),
      ∀ i l, (J S K t m).f i ≫ k.hom i l = h.hom i l := by
    refine extend (J S K t m) (I S K t (m + 1) ≫ b) (I S K t m ≫ b) ?_ h hb (N S K t m)
      (fun i => S.projective _ _) (j S K t m) (bd S K t m) (j_d S K t m) ?_ (j_split S K t m)
    · unfold J I
      rw [← Category.assoc, ← Functor.map_comp, inc_ι]
    · intro i
      change (S.fiber t).map (boundary S (stage S m) K i) ≫ (S.fiber t).map (δ (stage S m) K i) = 0
      rw [← Functor.map_comp, boundary, Category.assoc, z_d, comp_zero, Functor.map_zero]
  let h : ∀ m, H m := Nat.rec first.some (fun m a => (step m a).choose)
  let C (i l : ℤ) : Cocone (tower S ⋙ evalAt S K t i) := {
    pt := L.X l
    ι := NatTrans.ofSequence (F := tower S ⋙ evalAt S K t i)
      (G := (Functor.const ℕ).obj (L.X l)) (fun m => (h m).hom i l) (by
      intro m
      have h' : (tower S).map (homOfLE (m.le_add_right 1)) = inclusion S (stage S m) :=
        Functor.ofSequence_map_homOfLE_succ (X := fun m => (stage S m).P)
          (fun k => inclusion S (stage S k)) m
      rw [Functor.comp_map]
      erw [h']
      exact ((step m (h m)).choose_spec i l).trans (Category.comp_id _).symm) }
  let f (i l : ℤ) : ((test S t).obj ((total S).obj K)).X i ⟶ L.X l :=
    (limitAt S K t i).desc (C i l)
  have hf (m : ℕ) (i l : ℤ) : (I S K t m).f i ≫ f i l = (h m).hom i l :=
    (limitAt S K t i).fac (C i l) m
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro i l hn
    apply (limitAt S K t i).hom_ext
    intro m
    exact (hf m i l).trans (((h m).zero i l hn).trans (comp_zero).symm)
  · intro i
    rw [dNext_eq f (ComplexShape.up_mk i (i + 1) rfl), prevD_eq f (sub_add_cancel i 1),
      HomologicalComplex.zero_f, add_zero]
    apply (limitAt S K t i).hom_ext
    intro m
    change (I S K t m).f i ≫ b.f i = (I S K t m).f i ≫ _
    rw [Preadditive.comp_add, ← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc,
      hf, ← Category.assoc (I S K t m |>.f i) (f _ _), hf]
    exact homotopy_eq (h m) i

section Quasi

/-- Lift cycles and recognize boundaries to test a map of short complexes on homology.
The lifting criterion `quasiIso_of_lifts` in `DGModuleStablePart` is private to that module. -/
private theorem short_quasi {R : Type u} [CommRing R] {B C : ShortComplex (ModuleCat.{u} R)}
    (a : B ⟶ C)
    (onto : ∀ x : C.X₂, C.g x = 0 → ∃ y : B.X₂, B.g y = 0 ∧ a.τ₂ y = x)
    (ker : ∀ y : B.X₂, B.g y = 0 → ∀ x : C.X₁, C.f x = a.τ₂ y → ∃ t, B.f t = y) :
    ShortComplex.QuasiIso a := by
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  have eq (u : B.cycles) : C.homologyι (ShortComplex.homologyMap a (B.homologyπ u)) =
      C.pOpcycles (a.τ₂ (B.iCycles u)) := congr($(ShortComplex.π_homologyMap_ι a) u)
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap a).hom).mpr
    intro u hu
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective B.homologyπ).mp inferInstance u
    have hz : C.pOpcycles (a.τ₂ (B.iCycles v)) = 0 := (eq v).symm.trans
      ((congrArg C.homologyι.hom hu).trans (map_zero _))
    obtain ⟨x, hx⟩ := (C.moduleCat_pOpcycles_eq_zero_iff _).mp hz
    obtain ⟨t, ht⟩ := ker _ (congr($(B.iCycles_g) v)) x hx
    apply (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance
    exact congr($(B.homology_π_ι) v) |>.trans
      (((B.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨t, ht⟩).trans (map_zero _).symm)
  · intro x
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective C.homologyπ).mp inferInstance x
    obtain ⟨y, hy, ha⟩ := onto _ (congr($(C.iCycles_g) v))
    let w := B.cyclesMk y hy
    refine ⟨B.homologyπ w, (ModuleCat.mono_iff_injective C.homologyι).mp inferInstance ?_⟩
    have hw : B.iCycles w = y := B.i_cyclesMk y hy
    exact (eq w).trans ((congrArg C.pOpcycles.hom ((congrArg a.τ₂.hom hw).trans ha)).trans
      (congr($(C.homology_π_ι) v)).symm)

omit [HasColimitsOfShape ℕ A] in
private theorem lift_stage (x : (S.fiber t).obj (K.X n))
    (s : (S.fiber t).obj ((D.P.obj K).X (n + 1)))
    (hs : (S.fiber t).map (δ D K n) s = 0)
    (hx : (S.fiber t).map (K.d n (n + 1)) x = (S.fiber t).map ((D.π.app K).f (n + 1)) s) :
    ∃ y : (S.fiber t).obj ((layer S D n).obj K),
      (S.fiber t).map (gen S D K n ≫ k D K n) y = x ∧ (S.fiber t).map (boundary S D K n) y = s := by
  let F := S.fiber t
  let f := F.map (δ D K n)
  let i := kernelComparison (δ D K n) F
  let v := (ModuleCat.kernelIsoKer f).inv ⟨s, hs⟩
  let u := inv i v
  have hu : F.map (kernel.ι (δ D K n)) u = s := by
    have w : inv i ≫ F.map (kernel.ι (δ D K n)) = kernel.ι f :=
      (IsIso.inv_comp_eq i).mpr (kernelComparison_comp_ι _ _).symm
    exact (congr($w v)).trans (congr($(ModuleCat.kernelIsoKer_inv_kernel_ι f) ⟨s, hs⟩))
  have h : F.map (K.d n (n + 1)) x = F.map (right D K n) u := by
    rw [right, F.map_comp_apply, hu]
    exact hx
  have sq := ((IsPullback.of_hasPullback (K.d n (n + 1)) (right D K n)).map F).map
    (forget (ModuleCat.{u} (S.ring t)))
  obtain ⟨m, hm, hm'⟩ := Types.exists_of_isPullback sq x u h
  have he : Epi (gen S D K n) := S.epi _
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (F.map (gen S D K n))).mp inferInstance m
  refine ⟨y, ?_, ?_⟩
  · rw [Functor.map_comp_apply, hy]
    exact hm
  · unfold boundary z
    rw [Functor.map_comp_apply, hy, Functor.map_comp_apply]
    exact (congrArg (F.map (kernel.ι (δ D K n))).hom hm').trans hu

private abbrev partialObj (m : ℕ) := (test S t).obj ((stage S m).P.obj K)
private abbrev result := (test S t).obj ((total S).obj K)
private abbrev aug := (test S t).map ((augmentation S).app K)

private theorem cycle_stage (s : (result S K t).X n)
    (hs : (result S K t).d n (n + 1) s = 0) :
    ∃ (m : ℕ) (x : (partialObj S K t m).X n), (I S K t m).f n x = s ∧
      (partialObj S K t m).d n (n + 1) x = 0 := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{u} (S.ring t))) :=
    preservesFilteredColimitsOfSize_shrink.{0,u,0,u} _
  have col := limitAt S K t n
  obtain ⟨m, x, hx⟩ := Concrete.isColimit_exists_rep _ col s
  change (I S K t m).f n x = s at hx
  let y := (partialObj S K t m).d n (n + 1) x
  have hy : (I S K t m).f (n + 1) y = (I S K t m).f (n + 1) 0 := by
    exact (congr($((I S K t m).comm n (n + 1)) x)).symm.trans
      (((congrArg ((result S K t).d n (n + 1)).hom hx).trans hs).trans (map_zero _).symm)
  obtain ⟨k, f, g, he⟩ := (Concrete.isColimit_rep_eq_iff_exists _ (i := m) (j := m)
    (limitAt S K t (n + 1)) y 0).mp hy
  let a : partialObj S K t m ⟶ partialObj S K t k := (test S t).map (((tower S).map f).app K)
  have w : a ≫ I S K t k = I S K t m := by
    unfold a I
    rw [← Functor.map_comp, show ((tower S).map f).app K ≫ ι S K k = ι S K m from
      congr_app (colimit.w (tower S) f) K]
  have hw : a.f n ≫ (I S K t k).f n = (I S K t m).f n := congrArg (fun q => q.f n) w
  refine ⟨k, a.f n x, (congr($hw x)).trans hx, ?_⟩
  exact (congr($(a.comm n (n + 1)) x)).trans (he.trans (map_zero _))

private theorem lift_total (x : ((test S t).obj K).X n) (s : (result S K t).X (n + 1))
    (hs : (result S K t).d (n + 1) (n + 1 + 1) s = 0)
    (hx : ((test S t).obj K).d n (n + 1) x = (aug S K t).f (n + 1) s) :
    ∃ y : (result S K t).X n, (aug S K t).f n y = x ∧ (result S K t).d n (n + 1) y = s := by
  obtain ⟨m, u, rfl, hu⟩ := cycle_stage S K (n + 1) t s hs
  have hπ (r : ℕ) : I S K t r ≫ aug S K t = (test S t).map ((stage S r).π.app K) := by
    unfold I aug
    rw [← Functor.map_comp, ι_augmentation]
  have hπ' : (I S K t m).f (n + 1) ≫ (aug S K t).f (n + 1) =
      (S.fiber t).map (((stage S m).π.app K).f (n + 1)) :=
    congrArg (fun a => a.f (n + 1)) (hπ m)
  obtain ⟨v, hv, hv'⟩ := lift_stage S (stage S m) K n t x u hu (hx.trans (congr($hπ' u)))
  refine ⟨(I S K t (m + 1)).f n (j S K t m n v), ?_, ?_⟩
  · have w : j S K t m n ≫ (I S K t (m + 1)).f n ≫ (aug S K t).f n =
        (S.fiber t).map (gen S (stage S m) K n ≫ k (stage S m) K n) := by
      rw [← HomologicalComplex.comp_f, hπ]
      change (S.fiber t).map biprod.inr ≫ (S.fiber t).map
        (biprod.desc (((stage S m).π.app K).f n) (gen S (stage S m) K n ≫ k (stage S m) K n)) = _
      rw [← Functor.map_comp, biprod.inr_desc]
    exact (congr($w v)).trans hv
  · have hJ : J S K t m ≫ I S K t (m + 1) = I S K t m := by
      unfold J I
      rw [← Functor.map_comp, inc_ι]
    have w : j S K t m n ≫ (I S K t (m + 1)).f n ≫ (result S K t).d n (n + 1) =
        bd S K t m n ≫ (I S K t m).f (n + 1) := by
      rw [HomologicalComplex.Hom.comm, ← Category.assoc, j_d, Category.assoc,
        ← HomologicalComplex.comp_f, hJ]
    exact (congr($w v)).trans (congrArg ((I S K t m).f (n + 1)).hom hv')

private theorem quasi : QuasiIso ((augmentation S).app K) := by
  apply S.detect_quasi
  intro t
  constructor
  intro n
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1))
    ((ComplexShape.up ℤ).next_eq' rfl)]
  apply short_quasi
  · intro x hx
    obtain ⟨y, h₁, h₂⟩ := lift_total S K n t x 0 (map_zero _)
      (hx.trans (map_zero _).symm)
    exact ⟨y, h₂, h₁⟩
  · intro y hy x hx
    have lift (i l : ℤ) (e : i + 1 = l) (x : ((test S t).obj K).X i)
        (y : (result S K t).X l) (hy : (result S K t).d l (l + 1) y = 0)
        (hx : ((test S t).obj K).d i l x = (aug S K t).f l y) :
        ∃ u, (result S K t).d i l u = y := by
      subst l
      obtain ⟨u, _, hu⟩ := lift_total S K i t x y hy hx
      exact ⟨u, hu⟩
    exact lift (n - 1) n (sub_add_cancel _ _) x y hy hx

end Quasi

end Cell

/-- If the abelian category admits sequential colimits, the given tests yield a functorial
quasi-isomorphism from a good complex to each integer-indexed cochain complex. The construction
adjoins generators for cone cycles and only requires projectivity after each test. -/
public theorem Tests.resolution [HasColimitsOfShape ℕ A] (S : Tests.{u} A) :
    ∃ (P : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (ε : P ⟶ 𝟭 _),
      ∀ X, QuasiIso (ε.app X) ∧ S.Good (P.obj X) := by
  exact ⟨Cell.total S, Cell.augmentation S, fun K => ⟨Cell.quasi S K, Cell.good S K⟩⟩

section
variable [HasColimitsOfShape ℕ A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

/-- For abelian categories with derived categories and sequential colimits in the source,
the left derived comparison on a good complex is invertible if the functor on cochain
complexes preserves quasi-isomorphisms between good complexes. This applies
`counit_of_resolution` to `Tests.resolution`. -/
public theorem Tests.counit_iso (S : Tests.{u} A)
    (F : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (hF : ∀ K K' (a : K ⟶ K'), S.Good K → S.Good K' → QuasiIso a → QuasiIso (F.map a))
    {U : DerivedCategory A ⥤ DerivedCategory B}
    (β : DerivedCategory.Q ⋙ U ⟶ F ⋙ DerivedCategory.Q)
    [inst : U.IsLeftDerivedFunctor β (HomologicalComplex.quasiIso A (.up ℤ))]
    (K : CochainComplex A ℤ) (hK : S.Good K) : IsIso (β.app K) := by
  obtain ⟨P, ε, h⟩ := S.resolution
  refine counit_of_resolution (HomologicalComplex.quasiIso A (.up ℤ)) β P ε
    (fun X => (h X).1) ?_ K ?_
  · intro X Y a ha
    have hX := (h X).1
    have hY := (h Y).1
    have h₁ : QuasiIso a := ha
    have h₂ : QuasiIso (P.map a) := by
      rw [← quasiIso_iff_comp_right _ (ε.app Y), ε.naturality]
      exact inferInstanceAs (QuasiIso (ε.app X ≫ a))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso B _).mpr (hF _ _ _ (h X).2 (h Y).2 h₂)
  · exact (DerivedCategory.isIso_Q_map_iff_quasiIso B _).mpr (hF _ _ _ (h K).2 hK (h K).1)

end

end MathlibExt.AlgebraicGeometry.SpaceFamily
