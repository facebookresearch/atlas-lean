/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.AnodyneFixedBottom
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Pulling back anodyne extensions of the base

Let `p : X ⟶ Y` and `b : B ⟶ Y` be maps of simplicial sets. A left lifting property of the maps
between pullbacks of `p` induced by the horn inclusions over the simplices of `B` holds for the maps
between pullbacks of `p` induced by all anodyne extensions with target `B`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite
open scoped Simplicial

namespace SSet.BasePullback

variable {X Y B S T : SSet.{u}} (p : X ⟶ Y) (b : B ⟶ Y) (r : S ⟶ T) (v : pullback p b ⟶ T)

/-- The map from the pullback of `p : X ⟶ Y` along `i ≫ b` to its pullback along `b : B ⟶ Y`, for a
map `i : A ⟶ B`. -/
abbrev over {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) :
    pullback p (i ≫ b) ⟶ pullback p b :=
  pullback.map p (i ≫ b) p b (𝟙 X) i (𝟙 Y) (by simp) (by simp)

/-- The map between pullbacks of `p : X ⟶ Y` given by a composite of maps of the base is the
composite of the maps given by its factors. This is a corollary of
`CategoryTheory.Limits.pullback.map_comp`. -/
lemma over_comp {A A' B : SSet.{u}} (j : A' ⟶ A) (i : A ⟶ B) (b : B ⟶ Y) :
    pullback.map p ((j ≫ i) ≫ b) p b (𝟙 X) (j ≫ i) (𝟙 Y) (by simp) (by simp) =
      pullback.map p ((j ≫ i) ≫ b) p (i ≫ b) (𝟙 X) j (𝟙 Y) (by simp) (by simp) ≫ over p i b := by
  simp only [over, pullback.map_comp, Category.comp_id]

/-- The simplex of the pullback of `p : X ⟶ Y` and `a : A ⟶ Y` given by simplices of `X` and of `A`
with the same image in `Y`. -/
def pt {A : SSet.{u}} (a : A ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (z : A _⦋n⦌)
    (h : p.app _ x = a.app _ z) : (pullback p a : SSet.{u}) _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm z) (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]; simpa using h))

/-- The projection to `X` sends the simplex `pt p a x z h` of the pullback to `x`. -/
@[simp] lemma fst_pt {A : SSet.{u}} (a : A ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (z : A _⦋n⦌) (h) :
    (pullback.fst p a).app _ (pt p a x z h) = x := by
  rw [pt, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The projection to `A` sends the simplex `pt p a x z h` of the pullback to `z`. -/
@[simp] lemma snd_pt {A : SSet.{u}} (a : A ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (z : A _⦋n⦌) (h) :
    (pullback.snd p a).app _ (pt p a x z h) = z := by
  rw [pt, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Two simplices of the pullback of `p : X ⟶ Y` and `a : A ⟶ Y` are equal if they have the same
image in `X` and the same image in `A`. This is a corollary of
`CategoryTheory.Limits.Types.ext_of_isPullback`. -/
lemma pt_ext {A : SSet.{u}} (a : A ⟶ Y) {n : ℕ} {w w' : (pullback p a : SSet.{u}) _⦋n⦌}
    (h₁ : (pullback.fst p a).app _ w = (pullback.fst p a).app _ w')
    (h₂ : (pullback.snd p a).app _ w = (pullback.snd p a).app _ w') : w = w' :=
  Types.ext_of_isPullback ((IsPullback.of_hasPullback p a).map ((evaluation _ _).obj (op ⦋n⦌)))
    h₁ h₂

/-- Close a compatibility between coordinates using functoriality and naturality. -/
local macro "coords" : tactic => `(tactic|
  (simp only [NatTrans.comp_app_apply, Functor.map_comp_apply, NatTrans.naturality_apply] at *
   first | assumption | rfl))

private lemma map_pt {A : SSet.{u}} (a : A ⟶ Y) {n m : ℕ} (γ : op ⦋n⦌ ⟶ op ⦋m⦌) (x : X _⦋n⦌)
    (z : A _⦋n⦌)
    (h : p.app _ x = a.app _ z) (h' : p.app _ (X.map γ x) = a.app _ (A.map γ z)) :
    (pullback p a : SSet.{u}).map γ (pt p a x z h) = pt p a (X.map γ x) (A.map γ z) h' := by
  apply pt_ext
  · rw [NatTrans.naturality_apply, fst_pt, fst_pt]
  · rw [NatTrans.naturality_apply, snd_pt, snd_pt]

private lemma app_pt_map {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (z : A _⦋n⦌)
    (h : p.app _ x = (i ≫ b).app _ z) (h' : p.app _ x = b.app _ (i.app _ z)) :
    (over p i b).app _ (pt p (i ≫ b) x z h) = pt p b x (i.app _ z) h' := by
  apply pt_ext
  · rw [← NatTrans.comp_app_apply, pullback.lift_fst, Category.comp_id, fst_pt, fst_pt]
  · rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply, snd_pt, snd_pt]

/-- A lift of `v` against `r` over the simplex `τ` of `B`. -/
private structure Lift {k : SimplexCategoryᵒᵖ} (τ : B.obj k) where
  /-- The value on a point of the pullback over a face or degeneracy of `τ`. -/
  toFun : ∀ {n : ℕ} (α : k ⟶ op ⦋n⦌) (x : X _⦋n⦌), p.app _ x = b.app _ (B.map α τ) → S _⦋n⦌
  natural : ∀ {n m : ℕ} (α : k ⟶ op ⦋n⦌) (γ : op ⦋n⦌ ⟶ op ⦋m⦌) (x : X _⦋n⦌) (h) (h'),
    S.map γ (toFun α x h) = toFun (α ≫ γ) (X.map γ x) h'
  over : ∀ {n : ℕ} (α : k ⟶ op ⦋n⦌) (x : X _⦋n⦌) (h),
    r.app _ (toFun α x h) = v.app _ (pt p b x (B.map α τ) h)

variable {p b r v}

private lemma sigma_ext {k : SimplexCategoryᵒᵖ} {e e' : Σ τ : B.obj k, Lift p b r v τ}
    (h : e.1 = e'.1)
    (h' : ∀ {n : ℕ} (α : k ⟶ op ⦋n⦌) (x : X _⦋n⦌) (h₁) (h₂),
      e.2.toFun α x h₁ = e'.2.toFun α x h₂) : e = e' := by
  obtain ⟨τ, ⟨F, hF, hF'⟩⟩ := e
  obtain ⟨τ', ⟨G, hG, hG'⟩⟩ := e'
  obtain rfl : τ = τ' := h
  have : @F = @G := by
    funext n α x h₁
    exact h' α x h₁ h₁
  subst this
  rfl

private lemma Lift.toFun_congr {k : SimplexCategoryᵒᵖ} {τ : B.obj k} (s : Lift p b r v τ) {n : ℕ}
    {α α' : k ⟶ op ⦋n⦌} (hα : α = α') {x x' : X _⦋n⦌} (hx : x = x') (h) (h') :
    s.toFun α x h = s.toFun α' x' h' := by
  subst hα hx; rfl

/-- Restriction of a lift along a simplicial operator. -/
private def Lift.res {k l : SimplexCategoryᵒᵖ} {τ : B.obj k} (s : Lift p b r v τ) (γ : k ⟶ l) :
    Lift p b r v (B.map γ τ) where
  toFun α x h := s.toFun (γ ≫ α) x (by coords)
  natural α δ x h h' :=
    (s.natural (γ ≫ α) δ x (by coords) (by coords)).trans
        (s.toFun_congr (Category.assoc ..) rfl _ _)
  over α x h := by
    rw [s.over]
    congr 1
    apply pt_ext
    · rw [fst_pt, fst_pt]
    · rw [snd_pt, snd_pt, Functor.map_comp_apply]

variable (p b r v)

/-- The simplicial set over `B` whose sections over `A` are the lifts of `v` over the pullback to
`A`. -/
private def lifts : SSet.{u} where
  obj k := Σ τ : B.obj k, Lift p b r v τ
  map γ := ↾fun e => ⟨B.map γ e.1, e.2.res γ⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact sigma_ext (e := ⟨B.map (𝟙 k) e.1, e.2.res (𝟙 k)⟩) (e' := e)
      (B.map_id_apply _ e.1)
      (fun α x h₁ h₂ => e.2.toFun_congr (Category.id_comp α) rfl _ _)
  map_comp γ δ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact sigma_ext (e := ⟨B.map (γ ≫ δ) e.1, e.2.res (γ ≫ δ)⟩)
      (e' := ⟨B.map δ (B.map γ e.1), (e.2.res γ).res δ⟩) (Functor.map_comp_apply B γ δ e.1)
      (fun α x h₁ h₂ => e.2.toFun_congr (Category.assoc ..) rfl _ _)

/-- The projection of `lifts` to the base. -/
private def liftsProj : lifts p b r v ⟶ B where
  app k := ↾fun (e : Σ τ : B.obj k, Lift p b r v τ) => e.1
  naturality _ _ _ := rfl

variable {p b r v}

/-- The element of `lifts` over `i z` given by a lift over the pullback to `A`. -/
private def toLift {A : SSet.{u}} (i : A ⟶ B) (u : pullback p (i ≫ b) ⟶ S)
    (hu : u ≫ r = over p i b ≫ v) {k : SimplexCategoryᵒᵖ} (z : A.obj k) :
    Lift p b r v (i.app k z) where
  toFun α x h := u.app _ (pt p (i ≫ b) x (A.map α z) (by coords))
  natural α γ x h h' := by
    rw [← NatTrans.naturality_apply, map_pt (h' := by coords)]
    congr 1
    apply pt_ext
    · rw [fst_pt, fst_pt]
    · rw [snd_pt, snd_pt, Functor.map_comp_apply]
  over α x h := by
    rw [← NatTrans.comp_app_apply, hu, NatTrans.comp_app_apply, app_pt_map (h' := by coords)]
    congr 1
    apply pt_ext
    · rw [fst_pt, fst_pt]
    · rw [snd_pt, snd_pt, NatTrans.naturality_apply]

/-- A lift over the pullback to `A` gives a map from `A` to `lifts`. -/
private def toLifts {A : SSet.{u}} (i : A ⟶ B) (u : pullback p (i ≫ b) ⟶ S)
    (hu : u ≫ r = over p i b ≫ v) : A ⟶ lifts p b r v where
  app k := ↾fun z => ⟨i.app k z, toLift i u hu z⟩
  naturality k l γ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine sigma_ext (e := ⟨i.app l (A.map γ z), toLift i u hu (A.map γ z)⟩)
      (e' := ⟨B.map γ (i.app k z), (toLift i u hu z).res γ⟩)
      (NatTrans.naturality_apply i γ z) (fun α x h₁ h₂ => ?_)
    change u.app _ _ = u.app _ _
    congr 1
    apply pt_ext
    · rw [fst_pt, fst_pt]
    · rw [snd_pt, snd_pt, Functor.map_comp_apply]

private lemma toLifts_proj {A : SSet.{u}} (i : A ⟶ B) (u : pullback p (i ≫ b) ⟶ S)
    (hu : u ≫ r = over p i b ≫ v) : toLifts i u hu ≫ liftsProj p b r v = i := rfl

private lemma snd_toFun_congr {k : SimplexCategoryᵒᵖ} {e e' : Σ τ : B.obj k, Lift p b r v τ}
    (h : e = e')
    {n : ℕ} (α : k ⟶ op ⦋n⦌) (x : X _⦋n⦌) (h₁) (h₂) :
    e.2.toFun α x h₁ = e'.2.toFun α x h₂ := by
  subst h; rfl

private lemma fromLifts_aux {A : SSet.{u}} (g : A ⟶ lifts p b r v) (a : A ⟶ Y)
    (ha : a = (g ≫ liftsProj p b r v) ≫ b) (n : ℕ) (w : (pullback p a : SSet.{u}) _⦋n⦌) :
    p.app _ ((pullback.fst p a).app _ w) =
      b.app _ (B.map (𝟙 (op ⦋n⦌)) (g.app _ ((pullback.snd p a).app _ w)).1) := by
  have h1 : p.app _ ((pullback.fst p a).app _ w) = a.app _ ((pullback.snd p a).app _ w) := by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
  refine h1.trans (.trans ?_ (congrArg (b.app (op ⦋n⦌)) (B.map_id_apply _ _)).symm)
  subst ha
  rfl

/-- A map to `lifts` gives a lift over the pullback. -/
private def fromLifts {A : SSet.{u}} (g : A ⟶ lifts p b r v) (a : A ⟶ Y)
    (ha : a = (g ≫ liftsProj p b r v) ≫ b) : pullback p a ⟶ S where
  app k := ↾fun w => (g.app k ((pullback.snd p a).app k w)).2.toFun (n := k.unop.len) (𝟙 k)
    ((pullback.fst p a).app k w) (fromLifts_aux g a ha k.unop.len w)
  naturality k l γ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    obtain ⟨⟨n⟩⟩ := k
    obtain ⟨⟨m⟩⟩ := l
    let s := (g.app (op ⦋n⦌) ((pullback.snd p a).app _ w)).2
    have hw := fromLifts_aux g a ha n w
    have hw' := fromLifts_aux g a ha m ((pullback p a : SSet.{u}).map γ w)
    have e1 : g.app (op ⦋m⦌) ((pullback.snd p a).app _ ((pullback p a : SSet.{u}).map γ w)) =
        (lifts p b r v).map γ (g.app (op ⦋n⦌) ((pullback.snd p a).app _ w)) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    have e2 : (pullback.fst p a).app (op ⦋m⦌) ((pullback p a : SSet.{u}).map γ w) =
        X.map γ ((pullback.fst p a).app _ w) := NatTrans.naturality_apply _ _ _
    have h3 : p.app (op ⦋m⦌) (X.map γ ((pullback.fst p a).app _ w)) =
        b.app _ (B.map (𝟙 (op ⦋n⦌) ≫ γ) (g.app _ ((pullback.snd p a).app _ w)).1) := by
      exact (NatTrans.naturality_apply p γ _).trans ((congrArg (Y.map γ) hw).trans
        ((NatTrans.naturality_apply b γ _).symm.trans
          (congrArg (b.app (op ⦋m⦌)) (Functor.map_comp_apply B (𝟙 _) γ _).symm)))
    refine ((snd_toFun_congr (p := p) e1 (𝟙 _) _ hw' ?_).trans ?_).trans
      (s.natural (𝟙 _) γ ((pullback.fst p a).app _ w) hw h3).symm
    · rw [← e1]; exact hw'
    · exact s.toFun_congr ((Category.comp_id γ).trans (Category.id_comp γ).symm) e2 _ _

/-- The map `over p i b` does not change the image of a simplex in `X`. -/
lemma fst_over {A : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) {n : ℕ}
    (w : (pullback p (i ≫ b) : SSet.{u}) _⦋n⦌) :
    (pullback.fst p b).app _ ((over p i b).app _ w) = (pullback.fst p (i ≫ b)).app _ w := by
  rw [← NatTrans.comp_app_apply, pullback.lift_fst, Category.comp_id]

private lemma snd_over {A : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) {n : ℕ}
    (w : (pullback p (i ≫ b) : SSet.{u}) _⦋n⦌) :
    (pullback.snd p b).app _ ((over p i b).app _ w) =
      i.app _ ((pullback.snd p (i ≫ b)).app _ w) := by
  rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply]

/-- Two maps of simplicial sets are equal if they agree on all simplices. -/
lemma hom_ext_deg {A C : SSet.{u}} {f g : A ⟶ C}
    (h : ∀ (n : ℕ) (w : A _⦋n⦌), f.app _ w = g.app _ w) : f = g := by
  apply NatTrans.ext
  funext k
  obtain ⟨⟨n⟩⟩ := k
  exact ConcreteCategory.hom_ext _ _ (h n)

private lemma fromLifts_over {A : SSet.{u}} (g : A ⟶ lifts p b r v) (a : A ⟶ Y)
    (ha : a = (g ≫ liftsProj p b r v) ≫ b) {n : ℕ} (w : (pullback p a : SSet.{u}) _⦋n⦌)
    (w' : (pullback p b : SSet.{u}) _⦋n⦌)
    (h₁ : (pullback.fst p b).app _ w' = (pullback.fst p a).app _ w)
    (h₂ : (pullback.snd p b).app _ w' = (g.app _ ((pullback.snd p a).app _ w)).1) :
    r.app _ ((fromLifts g a ha).app _ w) = v.app _ w' := by
  refine ((g.app _ ((pullback.snd p a).app _ w)).2.over (𝟙 _) _
    (fromLifts_aux g a ha n w)).trans ?_
  congr 1
  apply pt_ext
  · rw [fst_pt, h₁]
  · rw [snd_pt, Functor.map_id_apply, h₂]

private lemma over_comp_fromLifts {A : SSet.{u}} (i : A ⟶ B) (u : pullback p (i ≫ b) ⟶ S)
    (hu : u ≫ r = over p i b ≫ v) (ℓ : B ⟶ lifts p b r v) (h : i ≫ ℓ = toLifts i u hu)
    (hb : b = (ℓ ≫ liftsProj p b r v) ≫ b) : over p i b ≫ fromLifts ℓ b hb = u := by
  apply hom_ext_deg
  intro n w
  have e1 : ℓ.app _ ((pullback.snd p b).app _ ((over p i b).app _ w)) =
      (toLifts i u hu).app _ ((pullback.snd p (i ≫ b)).app _ w) := by
    rw [snd_over, ← h, NatTrans.comp_app_apply]
  have hw := fromLifts_aux ℓ b hb n ((over p i b).app _ w)
  refine (snd_toFun_congr (p := p) e1 (𝟙 _) _ hw (by rw [← e1]; exact hw)).trans ?_
  change u.app _ _ = u.app _ w
  congr 1
  apply pt_ext
  · rw [fst_pt, fst_over]
  · rw [snd_pt, Functor.map_id_apply]

private lemma comp_toLifts_fromLifts {A : SSet.{u}} (j : A ⟶ B) {A' : SSet.{u}} (i : A' ⟶ A)
    (g : A' ⟶ lifts p b r v) (hg : g ≫ liftsProj p b r v = i ≫ j)
    (u : pullback p (j ≫ b) ⟶ S) (hu : u ≫ r = over p j b ≫ v)
    (h : over p i (j ≫ b) ≫ u = fromLifts g (i ≫ j ≫ b) (by rw [hg, Category.assoc])) :
    i ≫ toLifts j u hu = g := by
  apply NatTrans.ext
  funext k
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  have hz : (g.app k z).1 = j.app k (i.app k z) := congr($hg |>.app k z)
  refine sigma_ext (e := ⟨j.app k (i.app k z), toLift j u hu (i.app k z)⟩) (e' := g.app k z)
    hz.symm (fun {n} α x h₁ h₂ => ?_)
  have h₃ : p.app _ x = (i ≫ j ≫ b).app _ (A'.map α z) := by
    refine h₂.trans ((congrArg (fun t => b.app _ (B.map α t)) hz).trans ?_)
    simp only [NatTrans.comp_app_apply, NatTrans.naturality_apply]
  let w := pt p (i ≫ j ≫ b) x (A'.map α z) h₃
  have e1 : g.app _ ((pullback.snd p (i ≫ j ≫ b)).app _ w) =
      (lifts p b r v).map α (g.app k z) := by
    rw [snd_pt, NatTrans.naturality_apply]
  have hw := fromLifts_aux g (i ≫ j ≫ b) (by rw [hg, Category.assoc]) n w
  have h₄ : (over p i (j ≫ b) ≫ u).app _ w = _ := congr($h |>.app _ w)
  refine Eq.trans ?_ (h₄.trans ?_)
  · change u.app _ _ = u.app _ _
    congr 1
    apply pt_ext
    · exact (fst_pt ..).trans ((fst_over i (j ≫ b) w).trans (fst_pt ..)).symm
    · exact (snd_pt ..).trans ((snd_over i (j ≫ b) w).trans
        ((congrArg (i.app _) (snd_pt ..)).trans (NatTrans.naturality_apply i α z))).symm
  · refine (snd_toFun_congr (p := p) e1 (𝟙 _) _ hw (by rw [← e1]; exact hw)).trans ?_
    exact (g.app k z).2.toFun_congr (Category.comp_id α) (fst_pt ..) _ _

/-- **Pulling back an anodyne extension of the base.** Let `p : X ⟶ Y` and `b : B ⟶ Y` be maps of
simplicial sets and `R` a class of maps. Suppose that, for every simplex of `B` and every horn of
this simplex, the map from the pullback of `p` to the horn to its pullback to the simplex has the
left lifting property against `R`. Then, for every anodyne extension `i : A ⟶ B`, the map from the
pullback of `p` to `A` to its pullback to `B` has the left lifting property against `R`. -/
theorem llp_over_of_anodyneExtensions {A : SSet.{u}} {i : A ⟶ B} (hi : anodyneExtensions i)
    (R : MorphismProperty SSet.{u})
    (H : ∀ {n : ℕ} (σ : Δ[n + 1] ⟶ B) (j : Fin (n + 2)), R.llp (over p Λ[n + 1, j].ι (σ ≫ b))) :
    R.llp (over p i b) := by
  intro S T r hr
  constructor
  intro u v sq
  have key : HasLiftingPropertyFixedBot i (liftsProj p b r v) (𝟙 B) := by
    refine hi.hasLiftingPropertyFixedBot_of_simplices _ _ fun {n} σ j => ?_
    intro g sq'
    have hg : g ≫ liftsProj p b r v = Λ[n + 1, j].ι ≫ σ := by simpa using sq'.w
    have := H σ j _ hr
    have sq₂ : CommSq (fromLifts g (Λ[n + 1, j].ι ≫ σ ≫ b) (by rw [hg, Category.assoc]))
        (over p Λ[n + 1, j].ι (σ ≫ b)) r (over p σ b ≫ v) := by
      constructor
      apply hom_ext_deg
      intro m w
      refine fromLifts_over g _ _ w ((over p σ b).app _ ((over p _ (σ ≫ b)).app _ w)) ?_ ?_
      · rw [fst_over, fst_over]
      · rw [snd_over, snd_over]
        exact (congr($hg |>.app _ ((pullback.snd p _).app _ w))).symm
    refine ⟨⟨⟨toLifts σ sq₂.lift sq₂.fac_right, ?_, ?_⟩⟩⟩
    · exact comp_toLifts_fromLifts σ _ g hg _ _ sq₂.fac_left
    · rw [toLifts_proj, Category.comp_id]
  obtain ⟨⟨ℓ, h1, h2⟩⟩ := (key (toLifts i u sq.w) ⟨by simp [toLifts_proj]⟩).exists_lift
  refine ⟨⟨⟨fromLifts ℓ b (by rw [h2, Category.id_comp]), ?_, ?_⟩⟩⟩
  · exact over_comp_fromLifts i u sq.w ℓ h1 _
  · apply hom_ext_deg
    intro n w
    exact fromLifts_over ℓ b _ w w rfl (congr($h2 |>.app _ ((pullback.snd p b).app _ w))).symm

end SSet.BasePullback
