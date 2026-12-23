/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveCocones
public import MathlibExt.AlgebraicTopology.QuasicategoricalModels

/-!
# Homotopy equivalences and equivalences in the simplicial nerve

Two morphisms of a simplicial category are homotopic (`CategoryTheory.SimplicialNerve.HomHomotopic`)
if there is an edge between the corresponding vertices of the mapping simplicial set. If `f : a ⟶ b`
and `g : b ⟶ a` are morphisms such that `𝟙 a` is homotopic to `f ≫ g` and `𝟙 b` is homotopic to
`g ≫ f`, then the edge of the simplicial nerve given by `f` is an equivalence
(`CategoryTheory.SimplicialNerve.isEquivalenceEdge_morEdge`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory Opposite Simplicial
open MathlibExt.AlgebraicTopology.QuasicategoricalModels MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/- Two morphisms of a simplicial category are homotopic if there is an edge between the
corresponding vertices of the mapping simplicial set. -/
@[expose]
def HomHomotopic {a b : C} (f g : a ⟶ b) : Prop :=
  Nonempty ((a ⟶[SSet] b).Edge (SSet.unitHomEquiv _ (eHomEquiv SSet f))
    (SSet.unitHomEquiv _ (eHomEquiv SSet g)))

/- The operator which sends `t` to `1` if the path of index `t` of an arrow of the simplicial
thickening of `{0, 1, 2}` contains `1`, and to `0` otherwise. -/
private noncomputable def middle {q : SimplexCategoryᵒᵖ}
    (w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q) : q.unop ⟶ ⦋1⦌ := by
  classical
  refine SimplexCategory.Hom.mk ⟨fun t => if ⟨1⟩ ∈ paths w t then 1 else 0, fun s t hst => ?_⟩
  have h : ⟨1⟩ ∈ paths w s → ⟨1⟩ ∈ paths w t :=
    fun h => SimplicialThickening.monotone_chain w.2.2 hst h
  dsimp only
  split <;> split <;> simp_all

private lemma middle_map {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q')
    (w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q) :
    middle (w.map θ) = θ.unop ≫ middle w := rfl

private lemma middle_of_mem {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : ∀ t, ⟨1⟩ ∈ paths w t) :
    middle w = SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
  ext t
  exact congrArg Fin.val (ite_eq_left (h t))

private lemma middle_of_notMem {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : ∀ t, ⟨1⟩ ∉ paths w t) :
    middle w = SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
  ext t
  exact congrArg Fin.val (ite_eq_right (h t))

private lemma homArr_eq_map {a b : C} (f : a ⟶ b) (q : SimplexCategoryᵒᵖ) :
    (⟨a, b, (a ⟶[SSet] b).map (SimplexCategory.const q.unop ⦋0⦌ 0).op
      (SSet.unitHomEquiv _ (eHomEquiv SSet f))⟩ : Arr C q) = homArr f q :=
  congrArg (fun s => (⟨a, b, s⟩ : Arr C q))
    (NatTrans.naturality_apply (eHomEquiv SSet f) (SimplexCategory.const q.unop ⦋0⦌ 0).op _).symm

section triangle
variable {a b : C} (f : a ⟶ b) (g : b ⟶ a)
  (e : (a ⟶[SSet] a).Edge (SSet.unitHomEquiv _ (eHomEquiv SSet (𝟙 a)))
    (SSet.unitHomEquiv _ (eHomEquiv SSet (f ≫ g))))

/- The arrow from `a` to `a` obtained from the homotopy `e` by the operator `middle w`. -/
private noncomputable def homotopyArr {q : SimplexCategoryᵒᵖ}
    (w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q) : Arr C q :=
  ⟨a, a, (a ⟶[SSet] a).map (middle w).op e.edge⟩

private lemma homotopyArr_of_mem {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : ∀ t, ⟨1⟩ ∈ paths w t) :
    homotopyArr f g e w = homArr (f ≫ g) q := by
  rw [← homArr_eq_map, homotopyArr, middle_of_mem h, op_comp, Functor.map_comp_apply]
  exact congrArg (fun s => (⟨a, a, (a ⟶[SSet] a).map _ s⟩ : Arr C q)) e.tgt_eq

private lemma homotopyArr_of_notMem {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : ∀ t, ⟨1⟩ ∉ paths w t) :
    homotopyArr f g e w = homArr (𝟙 a) q := by
  rw [← homArr_eq_map, homotopyArr, middle_of_notMem h, op_comp, Functor.map_comp_apply]
  exact congrArg (fun s => (⟨a, a, (a ⟶[SSet] a).map _ s⟩ : Arr C q)) e.src_eq

private lemma eq_two {x : ULift.{v} (Fin 3)} (h : x ≠ ⊥) (h' : x ≠ ⟨1⟩) : x = ⟨2⟩ := by
  obtain ⟨x⟩ := x
  fin_cases x
  · exact absurd rfl h
  · exact absurd rfl h'
  · rfl

/- The cone data of a simplex with edges `f`, `g` and `𝟙 a`, given by a homotopy from `𝟙 a` to
`f ≫ g`. -/
private noncomputable def triangleData :
    ConeData (D := C) ((SimplicialNerve C).σ 0 (morEdge g)) a := by
  classical
  refine
    { g q w := if w.2.1.as = ⟨1⟩ then homArr f q else homotopyArr f g e w
      fst q w _ _ := by split_ifs <;> rfl
      snd q w _ h := ?_
      map θ w _ _ := ?_
      comp q x y hxy hx hx' := ?_ }
  · split_ifs with h₁
    · rw [show w.2.1 = ⟨⟨1⟩⟩ from congrArg SimplicialThickening.mk h₁]
      exact (morEdge_obj_zero g).symm
    · rw [show w.2.1 = ⟨⟨2⟩⟩ from congrArg SimplicialThickening.mk (eq_two h h₁)]
      exact (morEdge_obj_one g).symm
  · change (if w.2.1.as = ⟨1⟩ then _ else _) = _
    split_ifs
    · exact (homArr_map f θ).symm
    · exact congrArg (fun s => (⟨a, a, s⟩ : Arr C _))
        (Functor.map_comp_apply (a ⟶[SSet] a) (middle w).op θ e.edge)
  · have hle : x.2.1.as ≤ y.2.1.as := (le_of_eq (congrArg SimplicialThickening.as hxy)).trans
      (arr_le y)
    have hy : y.2.1.as ≠ ⊥ := fun h => hx' (le_bot_iff.mp (hle.trans_eq h))
    have hid (h : x.2.1.as = y.2.1.as) : y.1 = y.2.1 :=
      hxy.symm.trans (congrArg SimplicialThickening.mk h)
    rw [show (Arr.comp x y).2.1 = y.2.1 from Arr.comp_snd hxy]
    by_cases h₁ : x.2.1.as = ⟨1⟩
    · rw [ite_eq_left h₁]
      by_cases h₂ : y.2.1.as = ⟨1⟩
      · rw [ite_eq_left h₂, arrMap_of_eq _ (hid (h₁.trans h₂.symm)), Arr.comp_id]
        rw [← hxy, show x.2.1 = ⟨⟨1⟩⟩ from congrArg SimplicialThickening.mk h₁]
        exact (morEdge_obj_zero g).symm
      · rw [ite_eq_right h₂, homotopyArr_of_mem, homArr_comp]
        · refine congrArg (Arr.comp (homArr f q)) (Eq.symm ?_)
          change arrMap (morEdge g) (arrMap (opFunctor (SimplexCategory.σ (0 : Fin 2))) y) = _
          have hy₁ : y.1.as = ⟨1⟩ := (congrArg SimplicialThickening.as hxy).symm.trans h₁
          have hy₂ : y.2.1.as = ⟨2⟩ := eq_two hy h₂
          rw [eq_edgeArr (w := arrMap (opFunctor (SimplexCategory.σ (0 : Fin 2))) y),
            arrMap_morEdge]
          · exact congrArg (SimplexCategory.σ (0 : Fin 2)).toOrderHom.uliftMap hy₁
          · intro h
            have := (congrArg (SimplexCategory.σ (0 : Fin 2)).toOrderHom.uliftMap hy₂).symm.trans h
            exact absurd this (by decide)
        · intro t
          rw [paths_comp hxy, ← h₁]
          exact .inl (snd_mem_paths x t)
    · have h₂ : x.2.1.as = y.2.1.as := by
        have := eq_two hx' h₁
        rw [eq_two hx' h₁]
        refine (eq_two hy fun h => ?_).symm
        rw [this, h] at hle
        exact absurd hle (by decide)
      rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (h₂.trans h)), arrMap_of_eq _ (hid h₂),
        eq_id (hid h₂), ← hxy, Arr.comp_id rfl, Arr.comp_id]
      rw [show x.2.1 = ⟨⟨2⟩⟩ from congrArg SimplicialThickening.mk (eq_two hx' h₁)]
      exact (morEdge_obj_one g).symm

private lemma arrMap_triangle_of_eq_one {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : w.1.as = ⊥) (h' : w.2.1.as = ⟨1⟩) :
    arrMap (triangleData f g e).functor w = homArr f q := by
  rw [ConeData.arrMap_functor, ConeData.fn_bot_of_ne _ h (by rw [h']; decide)]
  exact ite_eq_left h'

private lemma arrMap_triangle_of_eq_two {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 3))) q} (h : w.1.as = ⊥) (h' : w.2.1.as = ⟨2⟩) :
    arrMap (triangleData f g e).functor w = homotopyArr f g e w := by
  rw [ConeData.arrMap_functor, ConeData.fn_bot_of_ne _ h (by rw [h']; decide)]
  exact ite_eq_right (by rw [h']; decide)

private lemma exists_triangle (h : HomHomotopic (𝟙 a) (f ≫ g)) :
    ∃ t : (SimplicialNerve C) _⦋2⦌, (SimplicialNerve C).δ 2 t = morEdge f ∧
      (SimplicialNerve C).δ 0 t = morEdge g ∧ (SimplicialNerve C).δ 1 t = morEdge (𝟙 a) := by
  obtain ⟨e⟩ := h
  refine ⟨(triangleData f g e).functor, eq_morEdge fun q => ?_, ?_, eq_morEdge fun q => ?_⟩
  · exact arrMap_triangle_of_eq_one f g e
      (w := arrMap (opFunctor (SimplexCategory.δ (2 : Fin 3))) (edgeArr q)) rfl rfl
  · refine Eq.trans (nerve_ext fun q w => ?_)
      (SSet.δ_comp_σ_self_apply (S := SimplicialNerve C) (0 : Fin 2) (morEdge g))
    have h : (arrMap (opFunctor (SimplexCategory.δ (0 : Fin 3))) w).1.as ≠ ⊥ :=
      fun h => Fin.succ_ne_zero w.1.as.down (congrArg ULift.down h)
    exact (ConeData.arrMap_functor _ _).trans (ConeData.fn_of_ne _ h)
  · refine (arrMap_triangle_of_eq_two f g e
      (w := arrMap (opFunctor (SimplexCategory.δ (1 : Fin 3))) (edgeArr q)) rfl rfl).trans
      (homotopyArr_of_notMem f g e fun t => ?_)
    rintro ⟨⟨x⟩, -, h⟩
    fin_cases x <;> cases h

end triangle

/- Let `f : a ⟶ b` and `g : b ⟶ a` be morphisms of a simplicial category such that `𝟙 a` is
homotopic to `f ≫ g` and `𝟙 b` is homotopic to `g ≫ f`. Then the edge of the simplicial nerve given
by `f` is an equivalence. -/
theorem isEquivalenceEdge_morEdge {a b : C} (f : a ⟶ b) (g : b ⟶ a) (h : HomHomotopic (𝟙 a) (f ≫ g))
    (h' : HomHomotopic (𝟙 b) (g ≫ f)) : IsEquivalenceEdge (SimplicialNerve C) (morEdge f) := by
  obtain ⟨s, hs₂, hs₀, hs₁⟩ := exists_triangle f g h
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := exists_triangle g f h'
  refine ⟨morEdge g, s, t, hs₂, hs₀, hs₁.trans (eq_morEdge fun q => ?_).symm, ht₂, ht₀,
    ht₁.trans (eq_morEdge fun q => ?_).symm⟩ <;> rw [arrMap_σ_zero_edgeArr, homArr_id]
  · exact congrArg (fun x => Arr.id C x q) (morEdge_obj_zero f)
  · exact congrArg (fun x => Arr.id C x q) (morEdge_obj_one f)

end CategoryTheory.SimplicialNerve
