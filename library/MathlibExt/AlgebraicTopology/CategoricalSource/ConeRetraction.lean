/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveCocones
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import MathlibExt.AlgebraicTopology.CategoricalSource.ConeLift

/-!
# The retraction of a universal cocone

Let `s` be a simplex of the simplicial nerve of a simplicial category with universal cocones. The
first edge of the universal cocone of `s` has a section `i`, given by the degenerate simplex
`σ 0 s`, and it has the right lifting property against the morphisms which induce fibrations between
the mapping simplicial sets (`CategoryTheory.SimplicialNerve.exists_cocone_retraction`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open HomotopicalAlgebra SSet.modelCategoryQuillen MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private lemma morEdge_injective {y z : C} {f f' : y ⟶ z} (h : morEdge f = morEdge f') : f = f' :=
  homArr_injective fun q => by rw [← arrMap_morEdge, h, arrMap_morEdge]

variable (K : SSet.UniversalCocones (nerveHeadAction C)) {n : ℕ} (s : (SimplicialNerve C) _⦋n⦌)

private lemma δ_zero_morEdge {y : C} (f : y ⟶ (K.cocone s).obj ⟨⊥⟩) :
    (SimplicialNerve C).δ 0 (morEdge f) = SSet.initVertex (K.cocone s) :=
  vertex_ext (morEdge_obj_one f)

private lemma arrMap_pre_morEdge {y : C} (f : y ⟶ (K.cocone s).obj ⟨⊥⟩) {q}
    (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q) (h : w.1.as = ⊥)
    (h' : w.2.1.as ≠ ⊥) :
    arrMap (D := C) ((nerveHeadAction C).pre (morEdge f) (K.cocone s)) w =
      Arr.comp (homArr f q) (arrMap (D := C) (K.cocone s) w) := by
  change arrMap (nervePre (C := C) (morEdge f) (K.cocone s)) w = _
  rw [nervePre_bot (δ_zero_morEdge K s f) h h', arrMap_morEdge]

private lemma cocone_hom_ext {y : C} {f f' : y ⟶ (K.cocone s).obj ⟨⊥⟩}
    (h : ∀ q (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q),
      w.1.as = ⊥ → w.2.1.as ≠ ⊥ → Arr.comp (homArr f q) (arrMap (D := C) (K.cocone s) w) =
        Arr.comp (homArr f' q) (arrMap (D := C) (K.cocone s) w)) : f = f' := by
  refine morEdge_injective (K.inj s _ _ (δ_zero_morEdge K s f) (δ_zero_morEdge K s f') ?_)
  refine nerve_ext fun q w => ?_
  by_cases hw : w.1.as = ⊥
  · by_cases hw' : w.2.1.as = ⊥
    · change arrMap (nervePre (C := C) (morEdge f) (K.cocone s)) w =
        arrMap (nervePre (C := C) (morEdge f') (K.cocone s)) w
      rw [nervePre_bot_bot (δ_zero_morEdge K s f) hw hw',
        nervePre_bot_bot (δ_zero_morEdge K s f') hw hw', morEdge_obj_zero, morEdge_obj_zero]
    · rw [arrMap_pre_morEdge K s f w hw hw', arrMap_pre_morEdge K s f' w hw hw', h q w hw hw']
  · change arrMap (nervePre (C := C) (morEdge f) (K.cocone s)) w =
      arrMap (nervePre (C := C) (morEdge f') (K.cocone s)) w
    rw [nervePre_of_ne (δ_zero_morEdge K s f) hw, nervePre_of_ne (δ_zero_morEdge K s f') hw]

private lemma cocone_exists {y : C} (G : ConeData (D := C) (K.cocone s) y) :
    ∃ f : y ⟶ (K.cocone s).obj ⟨⊥⟩,
      ∀ q (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q), w.1.as = ⊥ →
        w.2.1.as ≠ ⊥ → Arr.comp (homArr f q) (arrMap (D := C) (K.cocone s) w) = G.g q w := by
  let x : (SimplicialNerve C) _⦋n + 1⦌ := G.functor
  have hx : (SimplicialNerve C).δ 0 x = s := by
    refine Eq.trans (nerve_ext fun q w => ?_) (K.δ_zero_cocone s)
    have h : (arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2)))) w).1.as ≠ ⊥ :=
      fun e => Fin.succ_ne_zero w.1.as.down (congrArg ULift.down e)
    exact (G.arrMap_functor _).trans (G.fn_of_ne h)
  obtain ⟨u, hu, hu'⟩ := K.exists_pre x
  rw [hx] at hu hu'
  have e₀ : u.obj ⟨⟨0⟩⟩ = y := by
    have h : (nervePre (C := C) u (K.cocone s)).obj ⟨⊥⟩ = u.obj ⟨⟨0⟩⟩ := nervePre_obj_bot hu
    rw [show nervePre (C := C) u (K.cocone s) = x from hu'] at h
    exact h.symm.trans G.functor_obj_bot
  obtain ⟨f, rfl⟩ := exists_morEdge u e₀ (obj_eq_of_eq hu)
  refine ⟨f, fun q w h h' => ?_⟩
  rw [← arrMap_pre_morEdge K s f w h h', hu']
  exact (G.arrMap_functor w).trans (G.fn_bot_of_ne h h')

/- The arrow from `0` to `1` in the simplicial thickening of `Fin (n + 2)`. -/
private def firstArr (n : ℕ) (q : SimplexCategoryᵒᵖ) :
    Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q :=
  arrIcc (x := ⟨0⟩) (y := ⟨1⟩) (Fin.zero_le _) q

private lemma eq_firstArr {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q} (h : w.1.as = ⊥)
    (h' : objIndex (N := n + 1) w.2.1 = 1) : w = firstArr n q := by
  refine arr_eq_arrIcc _ ?_ h (congrArg ULift.up (Fin.ext h'))
  rintro ⟨k⟩ h₁ h₂
  have h₁' : 0 < k.val := h₁
  have h₂' : k.val < 1 := h₂
  omega

/- Let `K` be universal cocones on the simplicial nerve of `C`, and `s` a simplex. There are
morphisms `i : p₀ ⟶ p` and `r : p ⟶ p₀` with `i ≫ r = 𝟙 p₀`, such that `r` has the right lifting
property against every morphism `u` for which `eHomWhiskerRight SSet u x` is a fibration for all
`x`, and such that `i` gives the only edge whose composite with `K.cocone s` is the degenerate
simplex `σ 0 s`. -/
theorem exists_cocone_retraction :
    ∃ (p₀ p : C) (i : p₀ ⟶ p) (r : p ⟶ p₀), i ≫ r = 𝟙 p₀ ∧
      (∀ {y y' : C} (u : y ⟶ y') (_ : ∀ x : C, fibrations _ (eHomWhiskerRight SSet u x))
        (g : y ⟶ p) (e : y' ⟶ p₀), u ≫ e = g ≫ r → ∃ h : y' ⟶ p, u ≫ h = g ∧ h ≫ r = e) ∧
        ∀ w : (SimplicialNerve C) _⦋1⦌, (SimplicialNerve C).δ 0 w = SSet.initVertex (K.cocone s) →
          (nerveHeadAction C).pre w (K.cocone s) = (SimplicialNerve C).σ 0 s → w = morEdge i := by
  obtain ⟨r, hr⟩ := exists_morEdge (SSet.initEdge (K.cocone s)) (y := (K.cocone s).obj ⟨⊥⟩)
    (z := (K.cocone s).obj ⟨⟨1⟩⟩) rfl rfl
  have hr' {q} (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 2)))) q) (h : w.1.as = ⊥)
      (h' : objIndex (N := n + 1) w.2.1 = 1) : arrMap (D := C) (K.cocone s) w = homArr r q := by
    rw [← arrMap_morEdge, ← hr, eq_firstArr h h']
    change _ = arrMap (D := C) (K.cocone s) (arrMap (opFunctor (SSet.firstEdge n)) (edgeArr q))
    rw [eq_firstArr (w := arrMap (opFunctor (SSet.firstEdge n)) (edgeArr q)) rfl rfl]
  let c : (SimplicialNerve C) _⦋n + 1⦌ :=
    (SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 (K.cocone s))
  have hc : (SimplicialNerve C).δ 0 c = (SimplicialNerve C).δ 0 (K.cocone s) :=
    SSet.δ_comp_σ_self_apply (S := SimplicialNerve C) (0 : Fin (n + 1)) _
  obtain ⟨i, hi⟩ := cocone_exists K s (coneDataOf c (K.cocone s) hc)
  refine ⟨(K.cocone s).obj ⟨⟨1⟩⟩, (K.cocone s).obj ⟨⊥⟩, i, r, ?_, ?_, ?_⟩
  · refine homArr_injective fun q => ?_
    have h := hi q (firstArr n q) rfl (fun e => by
      have : 1 = 0 := congrArg (fun a : ULift.{v} (Fin (n + 2)) => a.down.val) e
      omega)
    rw [hr' _ rfl rfl] at h
    rw [homArr_comp, homArr_id]
    refine h.trans ?_
    refine (arrMap_of_eq (K.cocone s) (w := arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2))))
      (arrMap (opFunctor (SimplexCategory.σ (0 : Fin (n + 1)))) (firstArr n q))) ?_).trans ?_
    · refine congrArg SimplicialThickening.mk (congrArg ULift.up ?_)
      change Fin.succAbove 0 (Fin.predAbove 0 (0 : Fin (n + 2))) =
        Fin.succAbove 0 (Fin.predAbove 0 (1 : Fin (n + 2)))
      simp
    · refine congrArg (fun a => Arr.id C ((K.cocone s).obj ⟨⟨a⟩⟩) q) ?_
      change Fin.succAbove 0 (Fin.predAbove 0 (0 : Fin (n + 2))) = 1
      simp
  · intro y y' u hu g e he
    let G : ConeData (D := C) (K.cocone s) y := ConeData.act (K.cocone s) y (homArr g)
      (fun _ => rfl) (fun _ => rfl) (fun θ => (homArr_map g θ).symm)
    obtain ⟨G', hG, hG'⟩ := exists_coneData_lift (N := n + 1) (G := G) hu (by omega) e
      fun q w h h' => by
        change Arr.comp (homArr g q) (arrMap (D := C) (K.cocone s) w) = _
        rw [hr' w h h', ← homArr_comp, he]
    obtain ⟨h, hh⟩ := cocone_exists K s G'
    refine ⟨h, cocone_hom_ext K s fun q w hw hw' => ?_, homArr_injective fun q => ?_⟩
    · rw [homArr_comp, Arr.assoc rfl, hh q w hw hw', hG q w hw hw']
      · rfl
      · exact congrArg (K.cocone s).obj (congrArg SimplicialThickening.mk hw.symm)
    · rw [homArr_comp, ← hr' (firstArr n q) rfl rfl, hh q _ rfl (fun e => by
        have : 1 = 0 := congrArg (fun a : ULift.{v} (Fin (n + 2)) => a.down.val) e
        omega), hG' q _ rfl rfl]
  · intro w hw hw'
    refine K.inj s _ _ hw (δ_zero_morEdge K s i) (hw'.trans (nerve_ext fun q a => ?_))
    have hc' : c = (SimplicialNerve C).σ 0 s :=
      congrArg (fun t => (SimplicialNerve C).σ 0 t) (K.δ_zero_cocone s)
    rw [← hc']
    by_cases ha : a.1.as = ⊥
    · by_cases ha' : a.2.1.as = ⊥
      · change _ = arrMap (nervePre (C := C) (morEdge i) (K.cocone s)) a
        rw [nervePre_bot_bot (δ_zero_morEdge K s i) ha ha', morEdge_obj_zero,
          arrMap_of_eq c (congrArg SimplicialThickening.mk (ha.trans ha'.symm))]
        exact congrArg (fun b => Arr.id C (c.obj ⟨b⟩) q) ha
      · rw [arrMap_pre_morEdge K s i a ha ha', hi q a ha ha']
        rfl
    · change _ = arrMap (nervePre (C := C) (morEdge i) (K.cocone s)) a
      rw [nervePre_of_ne (δ_zero_morEdge K s i) ha]
      exact arrMap_eq_of_δ_zero_eq hc a ha

end CategoryTheory.SimplicialNerve
