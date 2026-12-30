/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveHeadAction
public import MathlibExt.AlgebraicTopology.SimplicialSet.UniversalCocones
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Universal cocones on a simplicial nerve

Let `C` be a simplicial category with products and equalizers. If, for every object `x` and every
degree `q`, the functor sending `y` to the set of `q`-simplices of the mapping simplicial set from
`y` to `x` is representable (`CategoryTheory.SimplicialNerve.LevelwiseRepresentable`), then the
simplicial nerve of `C` has universal cocones for its head action
(`CategoryTheory.SimplicialNerve.nerveCocones`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.Limits MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/- The arrow of degree `q` given by a morphism, that is the corresponding degenerate simplex of the
mapping simplicial set. -/
@[expose]
def homArr {y z : C} (f : y ⟶ z) (q : SimplexCategoryᵒᵖ) : Arr C q :=
  ⟨y, z, (eHomEquiv SSet f).app q PUnit.unit⟩

lemma homArr_map {y z : C} (f : y ⟶ z) {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    (homArr f q).map θ = homArr f q' := by
  simp only [Arr.map, homArr]
  congr 2
  exact (NatTrans.naturality_apply (eHomEquiv SSet f) θ _).symm

lemma homArr_id (y : C) (q : SimplexCategoryᵒᵖ) : homArr (𝟙 y) q = Arr.id C y q := by
  simp only [homArr, Arr.id, eHomEquiv_id]

lemma homArr_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (q : SimplexCategoryᵒᵖ) :
    homArr (f ≫ g) q = Arr.comp (homArr f q) (homArr g q) := by
  simp only [homArr, Arr.comp_mk]
  rw [eHomEquiv_comp]
  rfl

lemma homArr_injective {y z : C} {f f' : y ⟶ z} (h : ∀ q, homArr f q = homArr f' q) :
    f = f' := by
  apply (eHomEquiv SSet).injective
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun ⟨⟩ => ?_)
  exact Arr.mk_injective (h q)

variable (C) in
/- For every object `x` of `C` and every degree `q`, there is an arrow `ω` with target `x` such
that every arrow of degree `q` with target `x` is the composite of `ω` with a unique morphism. -/
@[expose]
def LevelwiseRepresentable : Prop :=
  ∀ (x : C) (q : SimplexCategoryᵒᵖ), ∃ (r : C) (ω : Arr C q), ω.1 = r ∧ ω.2.1 = x ∧
    ∀ (y : C) (a : Arr C q), a.1 = y → a.2.1 = x → ∃! f : y ⟶ r, Arr.comp (homArr f q) ω = a

private lemma exists_universal_family [HasProducts.{v} C] [HasEqualizers C]
    (hC : LevelwiseRepresentable C) {I K : Type v} (q : I → SimplexCategoryᵒᵖ) (x : I → C)
    (r : K → SimplexCategoryᵒᵖ) (z : K → C) (α β : ∀ k, (∀ i, Arr C (q i)) → Arr C (r k))
    (hα : ∀ k (y : C) (a : ∀ i, Arr C (q i)), (∀ i, (a i).1 = y) → (∀ i, (a i).2.1 = x i) →
      (α k a).1 = y ∧ (α k a).2.1 = z k ∧ ∀ (y' : C) (f : y' ⟶ y),
        α k (fun i => Arr.comp (homArr f (q i)) (a i)) = Arr.comp (homArr f (r k)) (α k a))
    (hβ : ∀ k (y : C) (a : ∀ i, Arr C (q i)), (∀ i, (a i).1 = y) → (∀ i, (a i).2.1 = x i) →
      (β k a).1 = y ∧ (β k a).2.1 = z k ∧ ∀ (y' : C) (f : y' ⟶ y),
        β k (fun i => Arr.comp (homArr f (q i)) (a i)) = Arr.comp (homArr f (r k)) (β k a)) :
    ∃ (p : C) (κ : ∀ i, Arr C (q i)), (∀ i, (κ i).1 = p) ∧ (∀ i, (κ i).2.1 = x i) ∧
      (∀ k, α k κ = β k κ) ∧ ∀ (y : C) (a : ∀ i, Arr C (q i)), (∀ i, (a i).1 = y) →
        (∀ i, (a i).2.1 = x i) → (∀ k, α k a = β k a) →
          ∃! f : y ⟶ p, ∀ i, Arr.comp (homArr f (q i)) (κ i) = a i := by
  choose r₁ ω h₁ h₂ hω using fun i => hC (x i) (q i)
  choose r₂ ω' h₁' h₂' hω' using fun k => hC (z k) (r k)
  have assoc' {y y' : C} {q : SimplexCategoryᵒᵖ} {w : Arr C q} {r : C} (hw : w.1 = r) (f : y ⟶ y')
      (g : y' ⟶ r) :
      Arr.comp (homArr f q) (Arr.comp (homArr g q) w) = Arr.comp (homArr (f ≫ g) q) w := by
    rw [homArr_comp, Arr.assoc rfl hw.symm]
  let a₀ : ∀ i, Arr C (q i) := fun i => Arr.comp (homArr (Pi.π r₁ i) (q i)) (ω i)
  have ha₀ : ∀ i, (a₀ i).1 = ∏ᶜ r₁ := fun i => Arr.comp_fst (h₁ i).symm
  have ha₀' : ∀ i, (a₀ i).2.1 = x i := fun i => (Arr.comp_snd (h₁ i).symm).trans (h₂ i)
  choose g hg hg' using fun k =>
    hω' k (∏ᶜ r₁) (α k a₀) (hα k _ a₀ ha₀ ha₀').1 (hα k _ a₀ ha₀ ha₀').2.1
  choose h hh hh' using fun k =>
    hω' k (∏ᶜ r₁) (β k a₀) (hβ k _ a₀ ha₀ ha₀').1 (hβ k _ a₀ ha₀ ha₀').2.1
  let ι := equalizer.ι (Pi.lift g) (Pi.lift h)
  have hι (k : K) : ι ≫ g k = ι ≫ h k := by
    have := congrArg (· ≫ Pi.π r₂ k) (equalizer.condition (Pi.lift g) (Pi.lift h))
    simpa using this
  refine ⟨equalizer (Pi.lift g) (Pi.lift h), fun i => Arr.comp (homArr ι (q i)) (a₀ i),
    fun i => Arr.comp_fst (ha₀ i).symm, fun i => (Arr.comp_snd (ha₀ i).symm).trans (ha₀' i),
    fun k => ?_, fun y a ha ha' hk => ?_⟩
  · rw [(hα k _ a₀ ha₀ ha₀').2.2 _ ι, (hβ k _ a₀ ha₀ ha₀').2.2 _ ι]
    dsimp only at hg hh
    rw [← hg k, ← hh k, assoc' (h₁' k), assoc' (h₁' k), hι]
  · choose f hf hf' using fun i => hω i y (a i) (ha i) (ha' i)
    dsimp only at hf hf'
    have e₀ : (fun i => Arr.comp (homArr (Pi.lift f) (q i)) (a₀ i)) = a := funext fun i => by
      rw [assoc' (h₁ i), Pi.lift_comp_π, hf]
    have e : Pi.lift f ≫ Pi.lift g = Pi.lift f ≫ Pi.lift h := by
      refine Pi.hom_ext _ _ fun k => ?_
      rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
      have hk' := hk k
      rw [← e₀, (hα k _ a₀ ha₀ ha₀').2.2 _ _, (hβ k _ a₀ ha₀ ha₀').2.2 _ _] at hk'
      dsimp only at hg hh
      rw [← hg k, ← hh k, assoc' (h₁' k), assoc' (h₁' k)] at hk'
      refine (hω' k y (Arr.comp (homArr (Pi.lift f ≫ h k) (r k)) (ω' k)) (Arr.comp_fst (h₁' k).symm)
        ((Arr.comp_snd (h₁' k).symm).trans (h₂' k))).unique hk' rfl
    refine ⟨equalizer.lift (Pi.lift f) e, fun i => ?_, fun f' hf'' => ?_⟩
    · dsimp only
      rw [assoc' (ha₀ i), equalizer.lift_ι]
      exact congrFun e₀ i
    · refine equalizer.hom_ext (Pi.hom_ext _ _ fun i => ?_)
      dsimp only at hf''
      have := hf'' i
      rw [assoc' (ha₀ i), assoc' (h₁ i)] at this
      rw [equalizer.lift_ι, Pi.lift_comp_π]
      exact hf' i _ this

section edges

/- The edge of the simplicial nerve given by a morphism. -/
@[expose]
def morEdge {y z : C} (f : y ⟶ z) : (SimplicialNerve C) _⦋1⦌ :=
  (SimplicialNerve.fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

lemma arrMap_morEdge {y z : C} (f : y ⟶ z) (q : SimplexCategoryᵒᵖ) :
    arrMap (D := C) (morEdge f) (edgeArr q) = homArr f q := by
  rw [morEdge, SimplicialNerve.fromNerve_app_apply]
  rfl

lemma morEdge_obj_zero {y z : C} (f : y ⟶ z) : (morEdge f).obj ⟨⟨0⟩⟩ = y :=
  congrArg Sigma.fst (arrMap_morEdge f (op ⦋0⦌))

lemma morEdge_obj_one {y z : C} (f : y ⟶ z) : (morEdge f).obj ⟨⟨1⟩⟩ = z :=
  congrArg (fun a => a.2.1) (arrMap_morEdge f (op ⦋0⦌))

lemma exists_morEdge (u : (SimplicialNerve C) _⦋1⦌) {y z : C} (h₀ : u.obj ⟨⟨0⟩⟩ = y)
    (h₁ : u.obj ⟨⟨1⟩⟩ = z) : ∃ f : y ⟶ z, u = morEdge f := by
  obtain ⟨G, rfl⟩ := (SimplicialNerve.bijective_fromNerve_app C (n := op ⦋1⦌) le_rfl).2 u
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective G
  obtain rfl : a = y := (morEdge_obj_zero f).symm.trans h₀
  obtain rfl : b = z := (morEdge_obj_one f).symm.trans h₁
  exact ⟨f, rfl⟩

lemma eq_morEdge {u : (SimplicialNerve C) _⦋1⦌} {y z : C} {f : y ⟶ z}
    (h : ∀ q, arrMap (D := C) u (edgeArr q) = homArr f q) : u = morEdge f := by
  obtain ⟨f', rfl⟩ := exists_morEdge u (congrArg Sigma.fst (h (op ⦋0⦌)))
    (congrArg (fun a => a.2.1) (h (op ⦋0⦌)))
  exact congrArg morEdge (homArr_injective fun q => by rw [← arrMap_morEdge, h])

end edges

section values

lemma arrMap_eq_of_δ_zero_eq {n : ℕ} {x x' : (SimplicialNerve C) _⦋n + 1⦌}
    (h : (SimplicialNerve C).δ 0 x = (SimplicialNerve C).δ 0 x') {q : SimplexCategoryᵒᵖ}
    (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q) (hw : w.1.as ≠ ⊥) :
    arrMap (D := C) x w = arrMap (D := C) x' w := by
  have hw' : w.2.1.as ≠ ⊥ := fun e => hw (le_bot_iff.mp ((arr_le w).trans_eq e))
  have e : arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2))))
      (arrMap (opFunctor (SimplexCategory.σ (0 : Fin (n + 1)))) w) = w := by
    refine ext_thickening (congrArg SimplicialThickening.mk (δ_σ_zero_of_ne_bot _ hw))
      (congrArg SimplicialThickening.mk (δ_σ_zero_of_ne_bot _ hw')) fun t => ?_
    change (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap ''
      ((SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom.uliftMap '' paths w t) = paths w t
    rw [Set.image_image]
    refine (Set.image_congr fun a ha => δ_σ_zero_of_ne_bot a fun e => hw ?_).trans (Set.image_id _)
    exact le_bot_iff.mp ((fst_le_of_mem_paths ha).trans_eq e)
  rw [← e]
  exact congrArg (fun z : (SimplicialNerve C) _⦋n⦌ => arrMap (D := C) z
    (arrMap (opFunctor (SimplexCategory.σ (0 : Fin (n + 1)))) w)) h

/- The cone data given by the values of a simplex `x` on the arrows whose source is the least
element, relatively to a simplex `x'` with the same face opposite to the first vertex. -/
@[expose]
def coneDataOf {n : ℕ} (x x' : (SimplicialNerve C) _⦋n + 1⦌)
    (h : (SimplicialNerve C).δ 0 x = (SimplicialNerve C).δ 0 x') :
    ConeData (D := C) x' (x.obj ⟨⊥⟩) where
  g q w := arrMap (D := C) x w
  fst q w h _ := congrArg x.obj (congrArg SimplicialThickening.mk h)
  snd q w _ h' := by
    have := congrArg Sigma.fst (arrMap_eq_of_δ_zero_eq h (Arr.id _ w.2.1 q) h')
    exact this
  map θ w _ _ := arrMap_map _ _ _
  comp q a b hab _ h' := by
    rw [arrMap_comp _ hab, arrMap_eq_of_δ_zero_eq h b
      (fun e => h' ((congrArg SimplicialThickening.as hab).trans e))]

end values

section universal
variable [HasProducts.{v} C] [HasEqualizers C] (hC : LevelwiseRepresentable C)

/- The type of the arrows whose source is the least element and whose target is another element. -/
private abbrev ConeIndex (J : Type v) [LinearOrder J] [OrderBot J] : Type v :=
  Σ q : SimplexCategoryᵒᵖ, {w : Arr (SimplicialThickening J) q // w.1.as = ⊥ ∧ w.2.1.as ≠ ⊥}

include hC in
private lemma exists_universal_coneData {J : Type v} [LinearOrder J] [OrderBot J]
    (τ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) :
    ∃ (p : C) (G : ConeData τ p), ∀ (y : C) (G' : ConeData τ y), ∃! f : y ⟶ p,
      ∀ q (w : Arr (SimplicialThickening J) q), w.1.as = ⊥ → w.2.1.as ≠ ⊥ →
        Arr.comp (homArr f q) (G.g q w) = G'.g q w := by
  let I := ConeIndex J
  let K₁ := Σ (i : I) (q' : SimplexCategoryᵒᵖ), ULift.{v} (i.1 ⟶ q')
  let K₂ := Σ (i : I), {d : Arr (SimplicialThickening J) i.1 // i.2.1.2.1 = d.1}
  let m₁ : K₁ → I := fun k => ⟨k.2.1, k.1.2.1.map k.2.2.down, k.1.2.2⟩
  have comp_snd_ne {q} {a b : Arr (SimplicialThickening J) q} (hab : a.2.1 = b.1)
      (h : a.2.1.as ≠ ⊥) : (Arr.comp a b).2.1.as ≠ ⊥ := fun e =>
    h (le_bot_iff.mp ((le_of_eq (congrArg SimplicialThickening.as hab)).trans
      ((arr_le b).trans_eq
        ((congrArg SimplicialThickening.as (Arr.comp_snd hab)).symm.trans e))))
  let m₂ : K₂ → I := fun k => ⟨k.1.1, Arr.comp k.1.2.1 k.2.1,
    (congrArg SimplicialThickening.as (Arr.comp_fst k.2.2)).trans k.1.2.2.1,
    comp_snd_ne k.2.2 k.1.2.2.2⟩
  obtain ⟨p, κ, hκ₁, hκ₂, hκ, hu⟩ := exists_universal_family hC (I := I) (K := K₁ ⊕ K₂)
    (fun i => i.1) (fun i => τ.obj i.2.1.2.1)
    (Sum.elim (fun k => k.2.1) (fun k => k.1.1))
    (Sum.elim (fun k => τ.obj k.1.2.1.2.1) (fun k => τ.obj (m₂ k).2.1.2.1))
    (fun k => match k with
      | .inl k => fun a => a (m₁ k)
      | .inr k => fun a => a (m₂ k))
    (fun k => match k with
      | .inl k => fun a => (a k.1).map k.2.2.down
      | .inr k => fun a => Arr.comp (a k.1) (arrMap τ k.2.1))
    (by
      rintro (k | k) y a h₁ h₂
      · exact ⟨h₁ _, h₂ _, fun _ _ => rfl⟩
      · exact ⟨h₁ _, h₂ _, fun _ _ => rfl⟩)
    (by
      rintro (k | k) y a h₁ h₂
      · refine ⟨h₁ _, h₂ _, fun y' f => ?_⟩
        exact (Arr.map_comp _ (h₁ k.1).symm).trans (by rw [homArr_map])
      · have e : (a k.1).2.1 = (arrMap τ k.2.1).1 := (h₂ k.1).trans (congrArg τ.obj k.2.2)
        refine ⟨(Arr.comp_fst e).trans (h₁ k.1), (Arr.comp_snd e).trans ?_, fun y' f => ?_⟩
        · exact congrArg τ.obj (Arr.comp_snd k.2.2).symm
        · exact Arr.assoc (h₁ k.1).symm e)
  classical
  let g : ∀ q, Arr (SimplicialThickening J) q → Arr C q := fun q w =>
    if h : w.1.as = ⊥ ∧ w.2.1.as ≠ ⊥ then κ ⟨q, w, h⟩ else arrMap τ w
  have hg {q} (w : Arr (SimplicialThickening J) q) (h : w.1.as = ⊥) (h' : w.2.1.as ≠ ⊥) :
      g q w = κ ⟨q, w, h, h'⟩ := dite_eq_left (⟨h, h'⟩ : w.1.as = ⊥ ∧ w.2.1.as ≠ ⊥)
  let G : ConeData τ p :=
    { g := g
      fst q w h h' := by rw [hg w h h', hκ₁]
      snd q w h h' := by rw [hg w h h', hκ₂]
      map {q q'} θ w h h' := by
        rw [hg w h h', hg (w.map θ) h h']
        exact hκ (.inl ⟨⟨q, w, h, h'⟩, q', ⟨θ⟩⟩)
      comp q a b hab h h' := by
        rw [hg a h h']
        refine (hg _ ?_ ?_).trans (hκ (.inr ⟨⟨q, a, h, h'⟩, b, hab⟩))
        · exact (congrArg SimplicialThickening.as (Arr.comp_fst hab)).trans h
        · exact comp_snd_ne hab h' }
  refine ⟨p, G, fun y G' => ?_⟩
  obtain ⟨f, hf, hf'⟩ := hu y (fun i => G'.g i.1 i.2.1) (fun i => G'.fst _ _ i.2.2.1 i.2.2.2)
    (fun i => G'.snd _ _ i.2.2.1 i.2.2.2) (by
      rintro (k | k)
      · exact G'.map k.2.2.down k.1.2.1 k.1.2.2.1 k.1.2.2.2
      · exact G'.comp _ _ _ k.2.2 k.1.2.2.1 k.1.2.2.2)
  refine ⟨f, fun q w h h' => ?_, fun f' h' => hf' f' fun i => ?_⟩
  · exact (congrArg _ (hg w h h')).trans (hf ⟨q, w, h, h'⟩)
  · exact (congrArg _ (hg i.2.1 i.2.2.1 i.2.2.2).symm).trans (h' _ _ i.2.2.1 i.2.2.2)

include hC in
private lemma exists_nerveCocone {n : ℕ} (s : (SimplicialNerve C) _⦋n⦌) :
    ∃ (κ : (SimplicialNerve C) _⦋n + 1⦌), (SimplicialNerve C).δ 0 κ = s ∧
      ∀ x : (SimplicialNerve C) _⦋n + 1⦌, (SimplicialNerve C).δ 0 x = s →
        ∃! u : (SimplicialNerve C) _⦋1⦌, (SimplicialNerve C).δ 0 u = SSet.initVertex κ ∧
          (nerveHeadAction C).pre u κ = x := by
  let τ := (SimplicialNerve C).σ 0 s
  have hτ : (SimplicialNerve C).δ 0 τ = s :=
    SSet.δ_comp_σ_self_apply (S := SimplicialNerve C) (0 : Fin (n + 1)) s
  obtain ⟨p, G, hG⟩ := exists_universal_coneData hC (J := ULift.{v} (Fin (n + 2))) τ
  let κ : (SimplicialNerve C) _⦋n + 1⦌ := G.functor
  have hκ : (SimplicialNerve C).δ 0 κ = (SimplicialNerve C).δ 0 τ := nerve_ext fun q w => by
    have h : (arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2)))) w).1.as ≠ ⊥ :=
      fun e => Fin.succ_ne_zero w.1.as.down (congrArg ULift.down e)
    exact (G.arrMap_functor _).trans (G.fn_of_ne h)
  have hκp : κ.obj ⟨⊥⟩ = p := G.functor_obj_bot
  refine ⟨κ, hκ.trans hτ, fun x hx => ?_⟩
  have hxτ := hx.trans hτ.symm
  obtain ⟨f, hf, hf'⟩ := hG _ (coneDataOf x τ hxτ)
  have hu {y : C} (f : y ⟶ p) : (SimplicialNerve C).δ 0 (morEdge f) = SSet.initVertex κ :=
    vertex_ext ((morEdge_obj_one f).trans hκp.symm)
  have hv {y : C} (f : y ⟶ p) {q} (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q)
      (h : w.1.as = ⊥) (h' : w.2.1.as ≠ ⊥) :
      arrMap (nervePre (C := C) (morEdge f) κ) w = Arr.comp (homArr f q) (G.g q w) := by
    rw [nervePre_bot (hu f) h h', arrMap_morEdge]
    exact congrArg _ ((G.arrMap_functor w).trans (G.fn_bot_of_ne h h'))
  refine ⟨morEdge f, ⟨hu f, nerve_ext fun q w => ?_⟩, fun u' ⟨h₁, h₂⟩ => ?_⟩
  · change arrMap (nervePre (C := C) (morEdge f) κ) w = _
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot (hu f) hw hw', morEdge_obj_zero,
          arrMap_of_eq x (congrArg SimplicialThickening.mk (hw.trans hw'.symm))]
        exact congrArg (fun a => Arr.id C (x.obj ⟨a⟩) q) hw.symm
      · exact (hv f w hw hw').trans (hf q w hw hw')
    · rw [nervePre_of_ne (hu f) hw]
      exact arrMap_eq_of_δ_zero_eq ((hκ.trans hτ).trans hx.symm) w hw
  · have h₂' : nervePre (C := C) u' κ = x := h₂
    have e₀ : u'.obj ⟨⟨0⟩⟩ = x.obj ⟨⊥⟩ := by rw [← h₂']; exact (nervePre_obj_bot h₁).symm
    have e₁ : u'.obj ⟨⟨1⟩⟩ = p := (obj_eq_of_eq h₁).trans hκp
    obtain ⟨f', rfl⟩ := exists_morEdge u' e₀ e₁
    refine congrArg _ (hf' f' fun q w h h' => ?_)
    rw [← hv f' w h h', h₂']
    rfl

include hC in
/- Universal cocones for the head action on the simplicial nerve of a simplicial category `C` with
products and equalizers which satisfies `LevelwiseRepresentable C`. -/
noncomputable def nerveCocones : SSet.UniversalCocones (nerveHeadAction C) where
  cocone s := (exists_nerveCocone hC s).choose
  δ_zero_cocone s := (exists_nerveCocone hC s).choose_spec.1
  exists_pre x := ((exists_nerveCocone hC ((SimplicialNerve C).δ 0 x)).choose_spec.2 x rfl).exists
  inj s u v hu hv h := by
    refine ((exists_nerveCocone hC s).choose_spec.2 _ ?_).unique ⟨hu, rfl⟩ ⟨hv, h.symm⟩
    rw [(nerveHeadAction C).δ_zero_pre _ _ hu, (exists_nerveCocone hC s).choose_spec.1]

end universal

end CategoryTheory.SimplicialNerve
