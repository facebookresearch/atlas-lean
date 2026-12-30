/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Levelled
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.HomotopyFiber

/-!
# Homotopy fibres and the levelled replacement of the base

The comparison of a fibre of a Kan fibration with the homotopy fibre of its realization follows from
the same comparison for the pullback of the fibration to the levelled replacement of the base.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MorphismProperty Opposite MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

namespace SSet

open BasePullback modelCategoryQuillen

/-- The simplicial set whose `k`-simplices are the monotone sequences of `k + 1` elements, each of
them a natural number or infinity. -/
def topLevels : SSet.{u} where
  obj k := ULift.{u} (Fin (k.unop.len + 1) →o WithTop ℕ)
  map θ := ↾fun f => ⟨f.down.comp θ.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The level of a vertex of a simplex of `topLevels`: the corresponding term of the sequence. -/
def tlev {k : ℕ} (f : topLevels.{u} _⦋k⦌) (j : Fin (k + 1)) : WithTop ℕ := f.down j

/-- The levels of the vertices of a simplex of `topLevels` form a monotone sequence. This is a
corollary of `OrderHom.monotone`. -/
lemma tlev_mono {k : ℕ} (f : topLevels.{u} _⦋k⦌) : Monotone (tlev f) := f.down.monotone

/-- Two simplices of `topLevels` are equal if their vertices have the same levels. -/
lemma tlev_ext {k : ℕ} {f g : topLevels.{u} _⦋k⦌} (h : ∀ j, tlev f j = tlev g j) : f = g :=
  ULift.down_injective (OrderHom.ext _ _ (funext h))

/-- The map to `topLevels` given by monotone sequences of levels, one for every simplex, compatible
with the simplicial operators. -/
def toTopLevels {X : SSet.{u}} (φ : ∀ {k : ℕ}, X _⦋k⦌ → Fin (k + 1) → WithTop ℕ)
    (hφ : ∀ {k : ℕ} (x : X _⦋k⦌), Monotone (φ x))
    (nat : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : X _⦋k⦌) (j), φ (X.map θ.op x) j = φ x (θ j)) :
    X ⟶ topLevels where
  app k := ↾fun x => ⟨⟨φ (k := k.unop.len) x, hφ (k := k.unop.len) x⟩⟩
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact tlev_ext fun j => nat θ.unop x j

/-- The cylinder between the levelled replacement (finite levels) and the simplicial set (top
level). -/
private def cylinder (Y : SSet.{u}) : (Y ⊗ topLevels).Subcomplex where
  obj k := {z | ∀ a b : Fin (k.unop.len + 1), tlev (k := k.unop.len) z.2 a = tlev z.2 b →
    tlev (k := k.unop.len) z.2 a ≠ ⊤ → ConstOn (k := k.unop.len) z.1 a b}
  map {k l} θ := by
    rintro ⟨y, f⟩ hz a b hab ha
    exact ConstOn.map (k := k.unop.len) (l := l.unop.len) θ.unop
      (hz (θ.unop a) (θ.unop b) hab ha)

variable (Y : SSet.{u})

/-- The projection of the cylinder. -/
private def cylinderProj : (cylinder Y : SSet.{u}) ⟶ Y := (cylinder Y).ι ≫ fst Y topLevels

/-- The inclusion at the top level. -/
private def cylinderTop : Y ⟶ cylinder Y := Subcomplex.lift
  (lift (𝟙 Y) (toTopLevels (fun _ _ => ⊤) (fun _ _ _ _ => le_rfl) (fun _ _ _ => rfl))) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ a b _ h
    exact absurd rfl h)

private lemma cylinderTop_proj : cylinderTop Y ≫ cylinderProj Y = 𝟙 Y := rfl

/-- The inclusion of the finite levels. -/
private def cylinderInc : (levelled Y : SSet.{u}) ⟶ cylinder Y := Subcomplex.lift
  (lift (levelledProj Y) (toTopLevels (fun x j => (lev x.1.2 j : WithTop ℕ))
    (fun x _ _ hij => WithTop.coe_le_coe.mpr (lev_mono x.1.2 hij)) (fun _ _ _ => rfl))) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ a b h _
    exact x.2 a b (WithTop.coe_injective h))

private lemma cylinderInc_proj : cylinderInc Y ≫ cylinderProj Y = levelledProj Y := rfl

private instance mono_cylinderInc : Mono (cylinderInc Y) := by
  have : ∀ m, Mono ((cylinderInc Y).app m) := by
    rintro ⟨⟨k⟩⟩
    rw [mono_iff_injective]
    intro x y h
    have h1 := congrArg Subtype.val h
    have h2 : x.1.1 = y.1.1 := congrArg (fun z : (Y ⊗ topLevels : SSet.{u}) _⦋k⦌ => z.1) h1
    refine Subtype.ext (Prod.ext h2 (lev_ext fun j => ?_))
    exact WithTop.coe_injective
      (congrArg (fun z : (Y ⊗ topLevels : SSet.{u}) _⦋k⦌ => tlev z.2 j) h1)
  exact NatTrans.mono_of_mono_app _

/-- The inclusion at the top level is anodyne. -/
private lemma anodyne_cylinderTop : anodyneExtensions (cylinderTop Y) := by
  let L : (cylinder Y : SSet.{u}) ⊗ Δ[1] ⟶ topLevels := toTopLevels
    (fun x j => if x.2 j = 0 then tlev x.1.1.2 j else ⊤) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h1 h2 h2
      · exact tlev_mono _ hij
      · exact le_top
      · exact absurd (Fin.le_zero_iff.mp (h2 ▸ h0)) h1
      · exact le_rfl) (fun _ _ _ => rfl)
  let H : (cylinder Y : SSet.{u}) ⊗ Δ[1] ⟶ cylinder Y :=
    Subcomplex.lift (lift (fst _ _ ≫ cylinderProj Y) L) (by
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ a b h h'
      have h1 : (if x.2 a = 0 then tlev x.1.1.2 a else ⊤) =
        if x.2 b = 0 then tlev x.1.1.2 b else ⊤ := h
      have h2 : (if x.2 a = 0 then tlev x.1.1.2 a else ⊤) ≠ ⊤ := h'
      by_cases ha : x.2 a = 0
      swap
      · exact absurd (ite_eq_right ha) h2
      by_cases hb : x.2 b = 0
      swap
      · exact absurd (h1.trans (ite_eq_right hb)) h2
      rw [ite_eq_left ha] at h1 h2
      rw [ite_eq_left hb] at h1
      exact x.1.2 a b h1 h2)
  refine anodyne_of_deformation (cylinderTop Y) (cylinderProj Y) H rfl ?_ 0 1 rfl rfl
  rw [← cancel_mono (cylinder Y).ι]
  apply hom_ext_deg
  intro k x
  refine Prod.ext rfl (tlev_ext fun j => ?_)
  change (if x.2 j = 0 then ⊤ else ⊤) = ⊤
  split_ifs <;> rfl

private lemma realizationEquiv_cylinderProj : RealizationEquiv (cylinderProj Y) :=
  (RealizationEquiv.of_llp (llp_of_anodyne (anodyne_cylinderTop Y))).of_comp_left
    (by rw [cylinderTop_proj]; exact .of_isIso _)

variable {Y}

/-- The fibres of a pullback square are isomorphic. -/
private lemma isIso_fiber_of_isPullback {A F F' B B' : SSet.{u}} {α : F' ⟶ F} {q' : F' ⟶ B'}
    {q : F ⟶ B}
    {β : B' ⟶ B} (sq : IsPullback α q' q β) (a : A ⟶ B') (b : A ⟶ B) (hb : a ≫ β = b) :
    IsIso (pullback.map q' a q b α (𝟙 _) β sq.w.symm (by simp [hb])) := by
  subst hb
  have h₁ := (IsPullback.of_hasPullback q' a).paste_horiz sq
  have h₂ := IsPullback.of_hasPullback q (a ≫ β)
  have : pullback.map q' a q (a ≫ β) α (𝟙 _) β sq.w.symm (by simp) =
      (h₁.isoIsPullback _ _ h₂).hom := by
    apply h₂.hom_ext <;> simp
  rw [this]
  infer_instance

private lemma constOn_self {k : ℕ} (σ : Y _⦋k⦌) (a : Fin (k + 1)) : ConstOn σ a a := by
  intro h
  have e : collapse a a h = 𝟙 _ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change collapse a a h j = j
    rw [collapse_apply]
    split_ifs with hj
    · exact le_antisymm hj.1 hj.2
    · rfl
  rw [e, op_id, Functor.map_id_apply]

/-- The vertex of the levelled replacement of `Y` given by a vertex of `Y` with level zero. -/
def levelledVertex (y : Y _⦋0⦌) : (levelled Y : SSet.{u}) _⦋0⦌ :=
  ⟨(y, mkLev (fun _ => 0) (fun _ _ _ => le_rfl)), fun a b _ => by
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
    exact constOn_self _ _⟩

/-- The edge of the cylinder from level zero to the top level. -/
private lemma exists_cylinder_edge (y : Y _⦋0⦌) : ∃ e : Δ[1] ⟶ cylinder Y,
    yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) ≫ e =
      yonedaEquiv.symm ((cylinderInc Y).app _ (levelledVertex y)) ∧
    yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ e =
      yonedaEquiv.symm ((cylinderTop Y).app _ y) := by
  let θ : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let f : topLevels.{u} _⦋1⦌ := ⟨⟨fun j => if j = 0 then 0 else ⊤, fun i j hij => by
    change (if i = 0 then _ else _) ≤ if j = 0 then _ else _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact le_top
    · exact absurd (Fin.le_zero_iff.mp (h2 ▸ hij)) h1
    · exact le_rfl⟩⟩
  let z : (cylinder Y : SSet.{u}) _⦋1⦌ := ⟨(Y.map θ.op y, f), fun a b _ _ =>
    constOn_map_of_eq y θ (Subsingleton.elim (α := Fin 1) _ _)⟩
  have key (c : Fin 2) (w : (cylinder Y : SSet.{u}) _⦋0⦌) (h₁ : w.1.1 = y)
      (h₂ : tlev w.1.2 0 = if c = 0 then 0 else ⊤) :
      yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm c) ≫ yonedaEquiv.symm z = yonedaEquiv.symm w := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_app]
    congr 1
    refine Subtype.ext (Prod.ext ?_ (tlev_ext fun j => ?_))
    · rw [h₁]
      change Y.map _ (Y.map θ.op y) = y
      rw [← Functor.map_comp_apply, ← op_comp]
      have : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, Y.map g.op y = y := fun g => by
        have : g = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
        rw [this, op_id, Functor.map_id_apply]
      exact this _
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [h₂]
      rfl
  exact ⟨yonedaEquiv.symm z, key 0 _ rfl rfl, key 1 _ rfl rfl⟩

/-- **Homotopy fibres and the levelled replacement.** Let `q : F ⟶ Y` be a Kan fibration and `y` a
vertex of `Y`. If the property `FiberComparison` holds for the pullback of `q` to the levelled
replacement of `Y` and the vertex `y` with level zero, then it holds for `q` and `y`. -/
theorem fiberComparison_of_levelled {F : SSet.{u}} (q : F ⟶ Y) [Fibration q] (y : Y _⦋0⦌)
    (h : FiberComparison (pullback.snd q (levelledProj Y)) (levelledVertex y)) :
    FiberComparison q y := by
  let ρ := cylinderProj Y
  let qM := pullback.snd q ρ
  have hqM : Fibration qM := inferInstance
  have hrM : IsRealizationFibration qM := isRealizationFibration_of_fibration qM
  have hM := IsPullback.of_hasPullback q ρ
  -- The top level.
  let α : F ⟶ pullback q ρ := pullback.lift (𝟙 F) (q ≫ cylinderTop Y) (by
    rw [Category.assoc, cylinderTop_proj, Category.id_comp, Category.comp_id])
  have sq₁ : IsPullback α q qM (cylinderTop Y) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q ρ) (h₂₂ := ρ) (v₁₃ := q) ?_
      (pullback.lift_snd _ _ _) hM.flip.flip
    rw [cylinderTop_proj, pullback.lift_fst]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hα : hurewiczSing.llp α := hrM.llp_of_isPullback qM (anodyne_cylinderTop Y) sq₁
  have e₁ := fiberComparison_iff_of_square (q' := q) (q := qM) sq₁.w hα
    (llp_of_anodyne (anodyne_cylinderTop Y)) y
    (@RealizationEquiv.of_isIso _ _ _
      (isIso_fiber_of_isPullback sq₁ _ _ (yonedaEquiv_symm_comp _ _)))
  -- The finite levels.
  let q' := pullback.snd q (levelledProj Y)
  let α' : pullback q (levelledProj Y) ⟶ pullback q ρ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ cylinderInc Y) (by
      rw [Category.assoc, cylinderInc_proj]; exact pullback.condition)
  have sq₂ : IsPullback α' q' qM (cylinderInc Y) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q ρ) (h₂₂ := ρ) (v₁₃ := q) ?_
      (pullback.lift_snd _ _ _) hM.flip.flip
    rw [cylinderInc_proj, pullback.lift_fst]
    exact IsPullback.of_hasPullback q (levelledProj Y)
  have : Mono α' := of_isPullback (P := monomorphisms _) sq₂.flip
    (inferInstanceAs (Mono (cylinderInc Y)))
  have hfst : RealizationEquiv (pullback.fst q ρ) :=
    (RealizationEquiv.of_llp hα).of_comp_left (by
      rw [pullback.lift_fst]; exact .of_isIso _)
  have hα' : hurewiczSing.llp α' := (hfst.of_comp_right (by
    rw [pullback.lift_fst]; exact realizationEquiv_levelledProj q)).llp
  have hinc : hurewiczSing.llp (cylinderInc Y) := by
    refine ((realizationEquiv_cylinderProj Y).of_comp_right ?_).llp
    rw [cylinderInc_proj]
    have h1 := realizationEquiv_levelledProj (𝟙 Y)
    have e : pullback.fst (𝟙 Y) (levelledProj Y) =
        pullback.snd (𝟙 Y) (levelledProj Y) ≫ levelledProj Y := by
      rw [← pullback.condition, Category.comp_id]
    rw [e] at h1
    exact (RealizationEquiv.of_isIso _).of_comp_left h1
  have e₂ := fiberComparison_iff_of_square (q' := q') (q := qM) sq₂.w hα' hinc (levelledVertex y)
    (@RealizationEquiv.of_isIso _ _ _
      (isIso_fiber_of_isPullback sq₂ _ _ (yonedaEquiv_symm_comp _ _)))
  -- The edge joining the two vertices.
  have e₃ : FiberComparison qM ((cylinderInc Y).app _ (levelledVertex y)) ↔
      FiberComparison qM ((cylinderTop Y).app _ y) := by
    obtain ⟨e, he₀, he₁⟩ := exists_cylinder_edge y
    exact fiberComparison_iff_of_edge qM hrM e he₀ he₁
  exact e₁.mpr (e₃.mp (e₂.mp h))

end SSet
