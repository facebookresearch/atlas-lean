/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.CechComplex
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.ExtContinuity
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Descent of cohomology classes along a cofiltered limit

Let `c` be a limit cone over a cofiltered diagram `D` of a site and `t : T ⟶ D i` a covering
morphism. If the cohomology of the fibre powers of `T` over `D i` is continuous along the diagram
in degrees `< q`, a class of degree `q` on `D i` that dies on `T` and in the limit dies at a finite
stage, and a class of degree `q` on the limit that dies on the base change of `T` comes from a
finite stage.
-/

@[expose] public noncomputable section

universe w w' v u v₁ u₁

open CategoryTheory Limits Opposite Simplicial Abelian

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

-- The `n`-th term of the Čech nerve of an arrow, as a functor.
def cechEval (n : ℕ) : Arrow C ⥤ C :=
  SimplicialObject.cechNerve ⋙ (evaluation _ _).obj (op ⦋n⦌)

-- The map on the `n`-th terms of the Čech nerves induced by a morphism of arrows.
abbrev cechMap (n : ℕ) {f g : Arrow C} (φ : f ⟶ g) : cech f.hom _⦋n⦌ ⟶ cech g.hom _⦋n⦌ :=
  (cechEval n).map φ

theorem cechMap_π (n : ℕ) {f g : Arrow C} (φ : f ⟶ g) (k : Fin (n + 1)) :
    cechMap n φ ≫ cechπ g.hom n k = cechπ f.hom n k ≫ φ.left :=
  WidePullback.lift_π _ _ _ _ _

-- The morphism to a Čech term with given components.
def cechLift {W T V : C} (f : T ⟶ V) (n : ℕ) (a : Fin (n + 1) → (W ⟶ T))
    (ha : ∀ k, a k ≫ f = a 0 ≫ f) : W ⟶ cech f _⦋n⦌ :=
  WidePullback.lift (a 0 ≫ f) a ha

theorem cechLift_π {W T V : C} (f : T ⟶ V) (n : ℕ) (a : Fin (n + 1) → (W ⟶ T))
    (ha : ∀ k, a k ≫ f = a 0 ≫ f) (k : Fin (n + 1)) : cechLift f n a ha ≫ cechπ f n k = a k :=
  WidePullback.lift_π _ _ _ _ _

section Limit

variable {I : Type u₁} [Category.{v₁} I]

-- The components of a cone over the Čech terms of a diagram of arrows.
def cechCompCone (n : ℕ) {D : I ⥤ Arrow C} (s : Cone (D ⋙ cechEval n)) (k : Fin (n + 1)) :
    Cone (D ⋙ Arrow.leftFunc) :=
  let x : ∀ i, s.pt ⟶ cech (D.obj i).hom _⦋n⦌ := fun i ↦ s.π.app i
  { pt := s.pt
    π :=
      { app := fun i ↦ x i ≫ cechπ (D.obj i).hom n k
        naturality := by
          intro i j f
          have h1 : x i ≫ cechMap n (D.map f) = x j := s.w f
          have h2 : x j ≫ cechπ (D.obj j).hom n k =
              (x i ≫ cechπ (D.obj i).hom n k) ≫ (D.map f).left := by
            rw [← h1, Category.assoc, cechMap_π, Category.assoc]
          exact (Category.id_comp _).trans h2 } }

-- The Čech terms of a limit of arrows are the limits of the Čech terms.
def isLimitCechEval (n : ℕ) {D : I ⥤ Arrow C} (c : Cone D)
    (hl : IsLimit (Arrow.leftFunc.mapCone c)) (hr : IsLimit (Arrow.rightFunc.mapCone c)) :
    IsLimit ((cechEval n).mapCone c) := by
  let L : ∀ (s : Cone (D ⋙ cechEval n)) (_ : Fin (n + 1)), s.pt ⟶ c.pt.left := fun s k ↦
    hl.lift (cechCompCone n s k)
  let x : ∀ (s : Cone (D ⋙ cechEval n)) i, s.pt ⟶ cech (D.obj i).hom _⦋n⦌ := fun s i ↦ s.π.app i
  have hcomp : ∀ s k (i : I), L s k ≫ (c.π.app i).left = x s i ≫ cechπ (D.obj i).hom n k :=
    fun s k i ↦ hl.fac (cechCompCone n s k) i
  have hw : ∀ i, c.pt.hom ≫ (c.π.app i).right = (c.π.app i).left ≫ (D.obj i).hom := fun i ↦
    (c.π.app i).w.symm
  have hrext : ∀ {W : C} (a b : W ⟶ c.pt.right),
      (∀ i, a ≫ (c.π.app i).right = b ≫ (c.π.app i).right) → a = b := fun a b h ↦ hr.hom_ext h
  have hlext : ∀ {W : C} (a b : W ⟶ c.pt.left),
      (∀ i, a ≫ (c.π.app i).left = b ≫ (c.π.app i).left) → a = b := fun a b h ↦ hl.hom_ext h
  have hbase : ∀ s k, L s k ≫ c.pt.hom = L s 0 ≫ c.pt.hom := by
    intro s k
    refine hrext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, hw, ← Category.assoc, ← Category.assoc, hcomp, hcomp,
      Category.assoc, Category.assoc, cechπ_comp, cechπ_comp]
  have hfac : ∀ s i, cechLift c.pt.hom n (L s) (hbase s) ≫ cechMap n (c.π.app i) = x s i := by
    intro s i
    refine cech_hom_ext _ fun k ↦ ?_
    rw [Category.assoc, cechMap_π, ← Category.assoc, cechLift_π, hcomp]
  have huniq : ∀ (s : Cone (D ⋙ cechEval n)) (m : s.pt ⟶ cech c.pt.hom _⦋n⦌),
      (∀ i, m ≫ cechMap n (c.π.app i) = x s i) → m = cechLift c.pt.hom n (L s) (hbase s) := by
    intro s m hm
    refine cech_hom_ext _ fun k ↦ ?_
    rw [cechLift_π]
    refine hlext _ _ fun i ↦ ?_
    rw [hcomp, Category.assoc, ← cechMap_π, ← Category.assoc, hm]
  exact
    { lift := fun s ↦ cechLift c.pt.hom n (L s) (hbase s)
      fac := hfac
      uniq := huniq }

variable {D : I ⥤ C} {i : I} {T : C} (t : T ⟶ D.obj i)

-- The base changes of `t : T ⟶ D i` to the objects `D j` over `D i`.
def coverSystem : Over i ⥤ Arrow C where
  obj j := Arrow.mk (pullback.snd t (D.map j.hom))
  map {j k} f := Arrow.homMk
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map f.left) (by
      rw [Category.assoc, ← D.map_comp, Over.w, pullback.condition]))
    (D.map f.left) (by simp)
  map_id j := by
    apply Arrow.hom_ext
    · refine pullback.hom_ext ?_ ?_ <;> simp
    · simp
  map_comp f g := by
    apply Arrow.hom_ext
    · refine pullback.hom_ext ?_ ?_ <;> simp
    · simp

-- The base change of `t : T ⟶ D i` to the cone point, as a cone over `coverSystem t`.
def coverCone (c : Cone D) : Cone (coverSystem t) where
  pt := Arrow.mk (pullback.snd t (leg c i))
  π :=
    { app := fun j ↦ Arrow.homMk
        (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ leg c j.left) (by
          rw [Category.assoc, leg_w, pullback.condition]))
        (leg c j.left) (pullback.lift_snd _ _ _)
      naturality := fun j k f ↦ by
        refine (Category.id_comp _).trans ?_
        apply Arrow.hom_ext
        · change pullback.lift _ _ _ = pullback.lift _ _ _ ≫ pullback.lift _ _ _
          refine pullback.hom_ext ?_ ?_
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
              Category.assoc, leg_w]
        · exact (leg_w c f.left).symm }

variable [IsCofiltered I]

-- The bases of `coverCone` form a limit cone.
def isLimitCoverRight {c : Cone D} (hc : IsLimit c) :
    IsLimit (Arrow.rightFunc.mapCone (coverCone t c)) :=
  (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc

-- The tops of `coverCone` form a limit cone.
def isLimitCoverLeft {c : Cone D} (hc : IsLimit c) :
    IsLimit (Arrow.leftFunc.mapCone (coverCone t c)) := by
  have hr := isLimitCoverRight t hc
  let x : ∀ (s : Cone (coverSystem t ⋙ Arrow.leftFunc)) (j : Over i),
    s.pt ⟶ pullback t (D.map j.hom) := fun s j ↦ s.π.app j
  let m : ∀ {j k : Over i} (_ : j ⟶ k), pullback t (D.map j.hom) ⟶ pullback t (D.map k.hom) :=
    fun f ↦ ((coverSystem t).map f).left
  have hm₁ : ∀ {j k : Over i} (f : j ⟶ k), m f ≫ pullback.fst _ _ = pullback.fst _ _ := fun f ↦
    pullback.lift_fst _ _ _
  have hm₂ : ∀ {j k : Over i} (f : j ⟶ k), m f ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ D.map f.left := fun f ↦ pullback.lift_snd _ _ _
  have hx : ∀ s {j k : Over i} (f : j ⟶ k), x s j ≫ m f = x s k := fun s j k f ↦ s.w f
  let toRight : ∀ s : Cone (coverSystem t ⋙ Arrow.leftFunc),
      Cone (coverSystem t ⋙ Arrow.rightFunc) := fun s ↦
    { pt := s.pt
      π :=
        { app := fun j ↦ x s j ≫ pullback.snd t (D.map j.hom)
          naturality := by
            intro j k f
            have h1 : x s k ≫ pullback.snd t (D.map k.hom) =
                (x s j ≫ pullback.snd t (D.map j.hom)) ≫ D.map f.left := by
              rw [← hx s f, Category.assoc, hm₂, Category.assoc]
            exact (Category.id_comp _).trans h1 } }
  let R : ∀ s : Cone (coverSystem t ⋙ Arrow.leftFunc), s.pt ⟶ c.pt := fun s ↦ hr.lift (toRight s)
  have hR : ∀ s (j : Over i), R s ≫ leg c j.left = x s j ≫ pullback.snd t (D.map j.hom) :=
    fun s j ↦ hr.fac (toRight s) j
  have hrext : ∀ {W : C} (a b : W ⟶ c.pt),
      (∀ j : Over i, a ≫ leg c j.left = b ≫ leg c j.left) → a = b := fun a b h ↦ hr.hom_ext h
  let o : Over i := Over.mk (𝟙 i)
  have hT : ∀ s (j : Over i), x s j ≫ pullback.fst t (D.map j.hom) =
      x s o ≫ pullback.fst t (D.map o.hom) := fun s j ↦ by
    rw [← hx s (Over.homMk j.hom : j ⟶ o), Category.assoc, hm₁]
  have hcond : ∀ s, (x s o ≫ pullback.fst t (D.map o.hom)) ≫ t = R s ≫ leg c i := fun s ↦ by
    have h1 : ∀ z : s.pt ⟶ D.obj i, z ≫ D.map o.hom = z := fun z ↦
      (congrArg (z ≫ ·) (D.map_id i)).trans (Category.comp_id z)
    refine Eq.trans ?_ (hR s o).symm
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact h1 _
  let q : ∀ j : Over i, pullback t (leg c i) ⟶ pullback t (D.map j.hom) := fun j ↦
    ((coverCone t c).π.app j).left
  have hq₁ : ∀ j, q j ≫ pullback.fst _ _ = pullback.fst _ _ := fun j ↦ pullback.lift_fst _ _ _
  have hq₂ : ∀ j, q j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ leg c j.left := fun j ↦
    pullback.lift_snd _ _ _
  have hfac : ∀ s j, pullback.lift (x s o ≫ pullback.fst t (D.map o.hom)) (R s) (hcond s) ≫ q j =
      x s j := by
    intro s j
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hq₁, pullback.lift_fst, hT s j]
    · rw [Category.assoc, hq₂, ← Category.assoc, pullback.lift_snd, hR]
  have huniq : ∀ (s : Cone (coverSystem t ⋙ Arrow.leftFunc)) (a : s.pt ⟶ pullback t (leg c i)),
      (∀ j, a ≫ q j = x s j) →
        a = pullback.lift (x s o ≫ pullback.fst t (D.map o.hom)) (R s) (hcond s) := by
    intro s a ha
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← ha o, Category.assoc, hq₁]
    · rw [pullback.lift_snd]
      refine hrext _ _ fun j ↦ ?_
      rw [hR, ← ha j, Category.assoc, Category.assoc, hq₂]
  exact
    { lift := fun s ↦ pullback.lift (x s o ≫ pullback.fst t (D.map o.hom)) (R s) (hcond s)
      fac := hfac
      uniq := huniq }

end Limit

section Descent

variable {I : Type u₁} [Category.{v₁} I] [IsCofiltered I] {D : I ⥤ C} (c : Cone D)
  (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{max w v}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max w v})] (F : Sheaf J AddCommGrpCat.{max w v})

-- Restriction of cohomology classes along a morphism of the site.
abbrev res {U V : C} (f : U ⟶ V) {q : ℕ} (y : Ext ((freeSheaf.{w} J).obj V) F q) :
    Ext ((freeSheaf.{w} J).obj U) F q :=
  pull ((freeSheaf.{w} J).map f) y

omit [HasFiniteLimits C] in
theorem res_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) {q : ℕ}
    (y : Ext ((freeSheaf.{w} J).obj W) F q) : res J F (f ≫ g) y = res J F f (res J F g y) := by
  rw [res, Functor.map_comp, pull_comp]

omit [HasFiniteLimits C] in
theorem res_id {U : C} {q : ℕ} (y : Ext ((freeSheaf.{w} J).obj U) F q) : res J F (𝟙 U) y = y := by
  rw [res, CategoryTheory.Functor.map_id, pull_id]

omit [HasFiniteLimits C] in
theorem res_eq_zero_of_comp {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {h : U ⟶ W} (e : f ≫ g = h)
    {q : ℕ} {y : Ext ((freeSheaf.{w} J).obj W) F q} (hy : res J F g y = 0) : res J F h y = 0 := by
  rw [← e, res_comp, hy]
  exact map_zero _

omit [HasFiniteLimits C] in
-- If sections of every abelian sheaf over `T` are families of sections over the `T' i`, a class on
-- `T` that vanishes on every `T' i` vanishes.
theorem eq_zero_of_bijective_sections {ι : Type*} [Finite ι] {T : C} {T' : ι → C}
    (j : ∀ i, T' i ⟶ T) (h : ∀ G : Sheaf J AddCommGrpCat.{max w v},
      Function.Bijective fun (s : G.obj.obj (op T)) (i : ι) ↦ G.obj.map (j i).op s) {q : ℕ}
    (y : Ext ((freeSheaf.{w} J).obj T) F q) (hy : ∀ i, res J F (j i) y = 0) : y = 0 := by
  classical
  have := Fintype.ofFinite ι
  have := Abelian.hasFiniteBiproducts (C := Sheaf J AddCommGrpCat.{max w v})
  let P := ⨁ fun i ↦ (freeSheaf.{w} J).obj (T' i)
  let φ : P ⟶ (freeSheaf.{w} J).obj T := biproduct.desc fun i ↦ (freeSheaf.{w} J).map (j i)
  have hφι : ∀ i, biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i ≫ φ =
      (freeSheaf.{w} J).map (j i) := fun i ↦ biproduct.ι_desc _ _
  have hφ : IsIso φ := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro G
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · apply (freeSheafHomEquiv.{w} J T G).injective
      refine (h G).1 (funext fun i ↦ ?_)
      have h2 : (freeSheaf.{w} J).map (j i) ≫ a = (freeSheaf.{w} J).map (j i) ≫ b := by
        rw [← hφι, Category.assoc, Category.assoc]
        exact congrArg _ hab
      have h3 := congrArg (freeSheafHomEquiv.{w} J (T' i) G) h2
      rw [freeSheafHomEquiv_naturality, freeSheafHomEquiv_naturality] at h3
      exact h3
    · obtain ⟨s, hs⟩ := (h G).2 fun i ↦ freeSheafHomEquiv.{w} J (T' i) G
        (biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i ≫ b)
      refine ⟨(freeSheafHomEquiv.{w} J T G).symm s, ?_⟩
      refine biproduct.hom_ext' _ _ fun i ↦ ?_
      apply (freeSheafHomEquiv.{w} J (T' i) G).injective
      refine Eq.trans ?_ (congrFun hs i)
      have h2 : biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i ≫ φ ≫
          (freeSheafHomEquiv.{w} J T G).symm s =
            (freeSheaf.{w} J).map (j i) ≫ (freeSheafHomEquiv.{w} J T G).symm s := by
        rw [← Category.assoc, hφι]
      refine (congrArg (freeSheafHomEquiv.{w} J (T' i) G) h2).trans ?_
      rw [freeSheafHomEquiv_naturality, Equiv.apply_symm_apply]
  refine pull_injective_of_isIso φ y ?_
  have h1 : pull φ y = ∑ i, pull (biproduct.π (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i)
      (pull (biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i) (pull φ y)) := by
    simp only [← pull_comp]
    refine Eq.trans ?_ (Ext.sum_comp (fun i ↦ Ext.mk₀ (biproduct.π _ i ≫ biproduct.ι _ i ≫ φ)) y
      (zero_add q))
    rw [← Ext.mk₀_sum]
    have h3 : ∑ i, biproduct.π (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i ≫
        biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i ≫ φ = φ := by
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    rw [h3]
    rfl
  rw [h1]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2 : pull (biproduct.ι (fun i ↦ (freeSheaf.{w} J).obj (T' i)) i) (pull φ y) = 0 := by
    rw [← pull_comp, hφι]
    exact hy i
  rw [h2, map_zero]

-- The cohomology of `F` in degree `m` commutes with the limit `c`.
def ContinuousAt (m : ℕ) (c : Cone D) : Prop :=
  InjAt F m ((freeSheaf.{w} J).mapCone c) ∧ SurjAt F m ((freeSheaf.{w} J).mapCone c)

omit [IsCofiltered I] [HasExt.{w'} (Sheaf J AddCommGrpCat.{max w v})]
  [HasSheafify J AddCommGrpCat.{max w v}] in
theorem cover_pullback_snd {T U V : C} (t : T ⟶ V) (g : U ⟶ V)
    (ht : Sieve.generate (Presieve.singleton t) ∈ J V) :
    Sieve.generate (Presieve.singleton (pullback.snd t g)) ∈ J U := by
  refine J.superset_covering ?_ (J.pullback_stable g ht)
  rintro W f ⟨T', a, b, ⟨⟩, hab⟩
  exact ⟨_, pullback.lift a f hab, _, ⟨⟩, pullback.lift_snd _ _ _⟩

variable {i : I} {T : C} (t : T ⟶ D.obj i)
    (ht : Sieve.generate (Presieve.singleton t) ∈ J (D.obj i))
  (q : ℕ) (hS : ∀ m < q, ∀ n, ContinuousAt.{w} J F m ((cechEval n).mapCone (coverCone t c)))

include ht hS

-- **Descent of vanishing.** A class on `D i` that dies on the cover `T` and on the limit dies at a
-- finite stage.
theorem exists_res_eq_zero (y : Ext ((freeSheaf.{w} J).obj (D.obj i)) F q)
    (hyT : res J F t y = 0) (hy : res J F (leg c i) y = 0) :
    ∃ (j : I) (f : j ⟶ i), res J F (D.map f) y = 0 := by
  have hK : ∀ (j : Over i) n, ((coverSystem t ⋙ cechAug.{w} J).obj j).ExactAt n := fun j n ↦
    cechAug_exactAt.{w} J _ (cover_pullback_snd J t _ ht) n
  have hc' : ∀ n, ((cechAug.{w} J).mapCone (coverCone t c)).pt.ExactAt n := fun n ↦
    cechAug_exactAt.{w} J _ (cover_pullback_snd J t _ ht) n
  have hD : D.map (Over.mk (𝟙 i)).hom = 𝟙 _ := D.map_id i
  have h0 : pullback.fst t (D.map (Over.mk (𝟙 i)).hom) ≫ t =
      pullback.snd t (D.map (Over.mk (𝟙 i)).hom) := by
    refine pullback.condition.trans ?_
    exact (congrArg (pullback.snd t (D.map (Over.mk (𝟙 i)).hom) ≫ ·) hD).trans (Category.comp_id _)
  have h1 : pull (((coverSystem t ⋙ cechAug.{w} J).obj (Over.mk (𝟙 i))).d 1 0)
      (show Ext (((coverSystem t ⋙ cechAug.{w} J).obj (Over.mk (𝟙 i))).X 0) F q from y) = 0 := by
    have h2 : res J F (cechBase (pullback.snd t (D.map (Over.mk (𝟙 i)).hom)) 0) y = 0 := by
      refine res_eq_zero_of_comp J F (f := cechπ _ 0 0 ≫ pullback.fst t _) (g := t) ?_ hyT
      rw [Category.assoc, h0, cechπ_comp]
    exact h2
  obtain ⟨j, f, hj⟩ := exists_pull_eq_zero_of_complex hK hc' q (fun m hm n ↦ hS m hm n)
    (Over.mk (𝟙 i)) y h1 hy
  exact ⟨j.left, f.left, hj⟩

-- **Descent of classes.** A class on the limit that dies on the base change of the cover `T` comes
-- from a finite stage.
theorem exists_res_eq (y : Ext ((freeSheaf.{w} J).obj c.pt) F q)
    (hyT : res J F (pullback.snd t (leg c i)) y = 0) :
    ∃ (j : I) (y' : Ext ((freeSheaf.{w} J).obj (D.obj j)) F q), res J F (leg c j) y' = y := by
  have hK : ∀ (j : Over i) n, ((coverSystem t ⋙ cechAug.{w} J).obj j).ExactAt n := fun j n ↦
    cechAug_exactAt.{w} J _ (cover_pullback_snd J t _ ht) n
  have hc' : ∀ n, ((cechAug.{w} J).mapCone (coverCone t c)).pt.ExactAt n := fun n ↦
    cechAug_exactAt.{w} J _ (cover_pullback_snd J t _ ht) n
  have h1 : pull (((cechAug.{w} J).mapCone (coverCone t c)).pt.d 1 0)
      (show Ext (((cechAug.{w} J).mapCone (coverCone t c)).pt.X 0) F q from y) = 0 := by
    have h2 : res J F (cechBase (pullback.snd t (leg c i)) 0) y = 0 :=
      res_eq_zero_of_comp J F (f := cechπ _ 0 0) (g := pullback.snd t (leg c i))
        (cechπ_comp _ _ _) hyT
    exact h2
  have : Nonempty (Over i) := ⟨Over.mk (𝟙 i)⟩
  obtain ⟨j, y', hy'⟩ := exists_pull_eq_of_complex hK hc' q (fun m hm n ↦ hS m hm n) y h1
  exact ⟨j.left, y', hy'⟩

end Descent

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
