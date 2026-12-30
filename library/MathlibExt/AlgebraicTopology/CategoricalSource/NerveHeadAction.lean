/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CanonicalForms
public import MathlibExt.AlgebraicTopology.CategoricalSource.HornGluing
public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveBasic

/-!
# The head action on a simplicial nerve

Let `C` be a simplicial category. If `u` is an edge of the simplicial nerve of `C` whose target is
the first vertex of a simplex `x`, the first edge of `x` can be composed with `u`. This gives a head
action on the simplicial nerve of `C` (`CategoryTheory.SimplicialNerve.nerveHeadAction`).

A simplex of the simplicial nerve is a simplicial functor on the simplicial thickening of a linear
order, and is determined by its values on the arrows, that is on the simplices of the mapping
simplicial sets recorded with their endpoints. The structure
`CategoryTheory.SimplicialNerve.ConeData` consists of values on the arrows whose source is the least
element, and gives a simplicial functor in which the image of the least element is prescribed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite Simplicial
open MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {D : Type u} [EnrichedCategory SSet.{v} D]

section ofArr
variable {J : Type v} [LinearOrder J] (o : J → D)
  (φ : ∀ q : SimplexCategoryᵒᵖ, Arr (SimplicialThickening J) q → Arr D q)
  (h₁ : ∀ q u, (φ q u).1 = o u.1.as) (h₂ : ∀ q u, (φ q u).2.1 = o u.2.1.as)
  (hmap : ∀ {q q' : SimplexCategoryᵒᵖ} (g : q ⟶ q') u, φ q' (u.map g) = (φ q u).map g)
  (hid : ∀ q x, φ q (Arr.id _ x q) = Arr.id D (o x.as) q)
  (hcomp : ∀ q u v, u.2.1 = v.1 → φ q (Arr.comp u v) = Arr.comp (φ q u) (φ q v))

/- The simplicial functor with given values on the arrows. -/
private def ofArr : EnrichedFunctor SSet.{v} (SimplicialThickening J) D where
  obj x := o x.as
  map x y :=
    { app q := ↾fun s => (φ q ⟨x, y, s⟩).hom (h₁ q _) (h₂ q _)
      naturality q q' g := by
        ext s
        apply Arr.mk_injective (a := o x.as) (b := o y.as)
        refine (Arr.mk_hom _ _ _).trans ((hmap g ⟨x, y, s⟩).trans ?_)
        exact congrArg (Arr.map g) (Arr.mk_hom _ (h₁ q _) (h₂ q _)).symm }
  map_id x := by
    ext q ⟨⟩
    apply Arr.mk_injective (a := o x.as) (b := o x.as)
    exact (Arr.mk_hom _ _ _).trans (hid q x)
  map_comp x y z := by
    ext q ⟨s, t⟩
    apply Arr.mk_injective (a := o x.as) (b := o z.as)
    refine (Arr.mk_hom _ _ _).trans ?_
    refine ((congrArg (φ q) (Arr.comp_mk s t).symm).trans (hcomp q _ _ rfl)).trans ?_
    refine Eq.trans ?_ (Arr.comp_mk _ _)
    exact congrArg₂ Arr.comp (Arr.mk_hom _ (h₁ q _) (h₂ q _)).symm
      (Arr.mk_hom _ (h₁ q _) (h₂ q _)).symm

end ofArr

private lemma Arr.map_id (a : D) {q q' : SimplexCategoryᵒᵖ} (f : q ⟶ q') :
    (Arr.id D a q).map f = Arr.id D a q' := by
  simp only [Arr.map, Arr.id]
  congr 2
  exact (NatTrans.naturality_apply (eId SSet a) f _).symm

section cocone
variable {J : Type v} [LinearOrder J]

lemma arr_le {q : SimplexCategoryᵒᵖ} (w : Arr (SimplicialThickening J) q) : w.1.as ≤ w.2.1.as :=
  SimplicialThickening.Path.le (w.2.2.obj 0)

variable [OrderBot J] (τ : EnrichedFunctor SSet.{v} (SimplicialThickening J) D) (y : D)

private lemma arr_eq_id_of_bot {q : SimplexCategoryᵒᵖ} {w : Arr (SimplicialThickening J) q}
    (h' : w.2.1.as = ⊥) : w = Arr.id _ ⟨⊥⟩ q := by
  have h : w.1.as = ⊥ := le_bot_iff.mp ((arr_le w).trans_eq h')
  have e : w.1 = ⟨⊥⟩ := congrArg SimplicialThickening.mk h
  have e' : w.2.1 = ⟨⊥⟩ := congrArg SimplicialThickening.mk h'
  rw [eq_id (e.trans e'.symm), e]

/- Values on the arrows of the simplicial thickening of `J` whose source is the least element and
whose target is another element. The value of an arrow with target `j` is an arrow from `y` to
`τ.obj j`, and the values are compatible with the simplicial operators and with composition with the
values of the simplicial functor `τ`. -/
structure ConeData where
  /- The value of an arrow. It is only relevant for the arrows whose source is the least element
  and whose target is another element. -/
  g : ∀ q : SimplexCategoryᵒᵖ, Arr (SimplicialThickening J) q → Arr D q
  fst : ∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → (g q w).1 = y
  snd : ∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → (g q w).2.1 = τ.obj w.2.1
  map : ∀ {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ →
    g q' (w.map θ) = (g q w).map θ
  comp : ∀ q a b, a.2.1 = b.1 → a.1.as = ⊥ → a.2.1.as ≠ ⊥ →
    g q (Arr.comp a b) = Arr.comp (g q a) (arrMap τ b)

variable {τ y} (G : ConeData τ y)

namespace ConeData

open Classical in
/- The values on all arrows given by `G` on the arrows whose source is the least element, and by
`τ` on the other arrows. -/
noncomputable def fn (q : SimplexCategoryᵒᵖ) (w : Arr (SimplicialThickening J) q) : Arr D q :=
  if w.1.as = ⊥ then (if w.2.1.as = ⊥ then Arr.id D y q else G.g q w) else arrMap τ w

lemma fn_of_ne {q : SimplexCategoryᵒᵖ} {w : Arr (SimplicialThickening J) q} (h : w.1.as ≠ ⊥) :
    G.fn q w = arrMap τ w := ite_eq_right h

private lemma fn_bot_bot {q : SimplexCategoryᵒᵖ} {w : Arr (SimplicialThickening J) q}
    (h : w.1.as = ⊥) (h' : w.2.1.as = ⊥) : G.fn q w = Arr.id D y q := by
  rw [fn, ite_eq_left h, ite_eq_left h']

lemma fn_bot_of_ne {q : SimplexCategoryᵒᵖ} {w : Arr (SimplicialThickening J) q} (h : w.1.as = ⊥)
    (h' : w.2.1.as ≠ ⊥) : G.fn q w = G.g q w := by
  rw [fn, ite_eq_left h, ite_eq_right h']

open Classical in
/- The simplicial functor which sends the least element to `y`, coincides with `τ` on the other
elements, and is given by `G` on the arrows whose source is the least element. -/
noncomputable def functor : EnrichedFunctor SSet.{v} (SimplicialThickening J) D :=
  ofArr (fun x => if x = ⊥ then y else τ.obj ⟨x⟩) G.fn (by
    intro q w
    by_cases h : w.1.as = ⊥
    · rw [ite_eq_left h]
      by_cases h' : w.2.1.as = ⊥
      · rw [G.fn_bot_bot h h']; rfl
      · rw [G.fn_bot_of_ne h h', G.fst q w h h']
    · rw [ite_eq_right h, G.fn_of_ne h]; rfl) (by
    intro q w
    by_cases h : w.1.as = ⊥
    · by_cases h' : w.2.1.as = ⊥
      · rw [ite_eq_left h', G.fn_bot_bot h h']; rfl
      · rw [ite_eq_right h', G.fn_bot_of_ne h h', G.snd q w h h']
    · have h' : w.2.1.as ≠ ⊥ := fun h' => h (le_bot_iff.mp ((arr_le w).trans_eq h'))
      rw [ite_eq_right h', G.fn_of_ne h]; rfl) (by
    intro q q' θ w
    by_cases h : w.1.as = ⊥
    · by_cases h' : w.2.1.as = ⊥
      · rw [G.fn_bot_bot h h', G.fn_bot_bot (w := w.map θ) h h', Arr.map_id]
      · rw [G.fn_bot_of_ne h h', G.fn_bot_of_ne (w := w.map θ) h h', G.map θ w h h']
    · rw [G.fn_of_ne h, G.fn_of_ne (w := w.map θ) h, arrMap_map]) (by
    intro q x
    by_cases h : x.as = ⊥
    · rw [ite_eq_left h, G.fn_bot_bot (w := Arr.id _ x q) h h]
    · rw [ite_eq_right h, G.fn_of_ne (w := Arr.id _ x q) h, arrMap_id]) (by
    intro q a b hab
    have hfst := congrArg SimplicialThickening.as (Arr.comp_fst hab)
    have hsnd := congrArg SimplicialThickening.as (Arr.comp_snd hab)
    have hab' := congrArg SimplicialThickening.as hab
    by_cases h : a.1.as = ⊥
    · by_cases h' : a.2.1.as = ⊥
      · have ha := arr_eq_id_of_bot h'
        have hb : b.1.as = ⊥ := hab'.symm.trans h'
        have e : Arr.comp a b = b := by
          rw [ha]; exact Arr.id_comp (congrArg SimplicialThickening.mk hb)
        rw [G.fn_bot_bot h h', e, Arr.id_comp]
        by_cases h'' : b.2.1.as = ⊥
        · rw [G.fn_bot_bot hb h'']; rfl
        · rw [G.fn_bot_of_ne hb h'', G.fst q b hb h'']
      · have hb : b.1.as ≠ ⊥ := fun hb => h' (hab'.trans hb)
        have hb' : b.2.1.as ≠ ⊥ := fun hb' => hb (le_bot_iff.mp ((arr_le b).trans_eq hb'))
        rw [G.fn_bot_of_ne (hfst.trans h) (fun e => hb' (hsnd.symm.trans e)),
          G.fn_bot_of_ne h h', G.fn_of_ne hb, G.comp q a b hab h h']
    · have h' : a.2.1.as ≠ ⊥ := fun h' => h (le_bot_iff.mp ((arr_le a).trans_eq h'))
      have hb : b.1.as ≠ ⊥ := fun hb => h' (hab'.trans hb)
      rw [G.fn_of_ne h, G.fn_of_ne hb, G.fn_of_ne (fun e => h (hfst.symm.trans e)),
        arrMap_comp _ hab])

lemma arrMap_functor {q : SimplexCategoryᵒᵖ} (w : Arr (SimplicialThickening J) q) :
    arrMap G.functor w = G.fn q w := by
  unfold functor
  exact Arr.mk_hom _ _ _

lemma functor_obj_bot : G.functor.obj ⟨⊥⟩ = y := ite_eq_left rfl

end ConeData

/- The cone data given by composition of the values of `τ` with a family of arrows from `y` to the
image of the least element, compatible with the simplicial operators. -/
@[expose]
noncomputable def ConeData.act (τ : EnrichedFunctor SSet.{v} (SimplicialThickening J) D) (y : D)
    (α : ∀ q : SimplexCategoryᵒᵖ, Arr D q) (hα₁ : ∀ q, (α q).1 = y)
    (hα₂ : ∀ q, (α q).2.1 = τ.obj ⟨⊥⟩)
    (hα : ∀ {q q' : SimplexCategoryᵒᵖ} (g : q ⟶ q'), α q' = (α q).map g) : ConeData τ y where
  g q w := Arr.comp (α q) (arrMap τ w)
  fst q w h _ := by
    rw [Arr.comp_fst, hα₁]
    rw [hα₂]; exact congrArg τ.obj (congrArg SimplicialThickening.mk h.symm)
  snd q w h _ := by
    rw [Arr.comp_snd]
    · rfl
    rw [hα₂]; exact congrArg τ.obj (congrArg SimplicialThickening.mk h.symm)
  map {q q'} θ w h _ := by
    rw [Arr.map_comp, ← hα θ, arrMap_map]
    rw [hα₂]; exact congrArg τ.obj (congrArg SimplicialThickening.mk h.symm)
  comp q a b hab h _ := by
    rw [arrMap_comp _ hab, Arr.assoc]
    · rw [hα₂]; exact congrArg τ.obj (congrArg SimplicialThickening.mk h.symm)
    · exact congrArg τ.obj hab

end cocone

section simplex
variable {J : Type v} [LinearOrder J]

/- The arrow from `x` to `y` given by the path through all the elements between `x` and `y`. -/
@[expose]
def arrIcc {x y : J} (h : x ≤ y) (q : SimplexCategoryᵒᵖ) : Arr (SimplicialThickening J) q :=
  ⟨⟨x⟩, ⟨y⟩, SimplicialThickening.chainMk (fun _ => .Icc h) monotone_const⟩

private lemma paths_arrIcc {x y : J} (h : x ≤ y) (q : SimplexCategoryᵒᵖ)
    (t : Fin (q.unop.len + 1)) : paths (arrIcc h q) t = Set.Icc x y := by
  rw [paths, arrIcc, SimplicialThickening.chainMk_obj, SimplicialThickening.Path.Icc_I]

private lemma arrIcc_map {x y : J} (h : x ≤ y) {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    (arrIcc h q).map θ = arrIcc h q' :=
  ext_thickening rfl rfl fun t =>
    (paths_arrIcc h q (θ.unop.toOrderHom t)).trans (paths_arrIcc h q' t).symm

lemma arr_eq_arrIcc {x y : J} (h : x ≤ y) (hs : ∀ k, x < k → ¬ k < y) {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening J) q} (hx : w.1.as = x) (hy : w.2.1.as = y) :
    w = arrIcc h q := by
  obtain ⟨⟨a⟩, ⟨b⟩, s⟩ := w
  obtain rfl : a = x := hx
  obtain rfl : b = y := hy
  have := SimplicialThickening.Path.subsingleton_of_forall_not_lt hs
  exact ext_thickening rfl rfl fun t => congrArg SimplicialThickening.Path.I (Subsingleton.elim _ _)

end simplex

section nerve
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/- The simplicial functor between simplicial thickenings induced by a map of `SimplexCategory`. -/
abbrev opFunctor {n m : SimplexCategory} (θ : m ⟶ n) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m.len + 1))))
      (SimplicialThickening (ULift.{v} (Fin (n.len + 1)))) :=
  SimplicialThickening.functor θ.toOrderHom.uliftMap

private lemma arrMap_map_op {n m : SimplexCategory} (θ : m ⟶ n) (x : (SimplicialNerve C).obj (op n))
    {q : SimplexCategoryᵒᵖ} (w : Arr (SimplicialThickening (ULift.{v} (Fin (m.len + 1)))) q) :
    arrMap ((SimplicialNerve C).map θ.op x) w = arrMap x (arrMap (opFunctor θ) w) := rfl

lemma vertex_ext {x y : (SimplicialNerve C) _⦋0⦌} (h : x.obj ⟨⟨0⟩⟩ = y.obj ⟨⟨0⟩⟩) : x = y :=
  (SimplicialNerve.vertexEquiv C).injective (by
    rw [SimplicialNerve.vertexEquiv_apply, SimplicialNerve.vertexEquiv_apply, h])

/- The unique arrow from `0` to `1` in the simplicial thickening of the linear order `{0, 1}`. -/
@[expose]
def edgeArr (q : SimplexCategoryᵒᵖ) : Arr (SimplicialThickening (ULift.{v} (Fin 2))) q :=
  arrIcc (x := ⟨0⟩) (y := ⟨1⟩) (by decide) q

private lemma edgeArr_map {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    (edgeArr q).map θ = edgeArr q' :=
  arrIcc_map _ θ

private lemma edgeArr_snd_ne (q : SimplexCategoryᵒᵖ) : (edgeArr.{v} q).2.1.as ≠ ⊥ := fun e =>
  absurd (congrArg ULift.down e) (show (1 : Fin 2) ≠ 0 by decide)

private lemma eq_one_of_ne_bot (a : ULift.{v} (Fin 2)) (h : a ≠ ⊥) : a = ⟨1⟩ := by
  obtain ⟨a⟩ := a
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma eq_edgeArr {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening (ULift.{v} (Fin 2))) q} (h : w.1.as = ⊥) (h' : w.2.1.as ≠ ⊥) :
    w = edgeArr q := by
  refine arr_eq_arrIcc _ ?_ h ?_
  · rintro ⟨k⟩ h₁ h₂
    have h₁' : (0 : Fin 2) < k := h₁
    have h₂' : k < (1 : Fin 2) := h₂
    omega
  · generalize w.2.1.as = b at h'
    obtain ⟨b⟩ := b
    congr 1
    have : b ≠ 0 := fun e => h' (congrArg ULift.up e)
    omega

lemma obj_eq_of_eq {n : ℕ} {u : (SimplicialNerve C) _⦋1⦌} {x : (SimplicialNerve C) _⦋n⦌}
    (h : (SimplicialNerve C).δ 0 u = SSet.initVertex x) : u.obj ⟨⟨1⟩⟩ = x.obj ⟨⊥⟩ :=
  congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => z.obj ⟨⟨0⟩⟩) h

/- The cone data given by composition of a simplex with an edge ending at its first vertex. -/
private noncomputable def preData {n : ℕ} (u : (SimplicialNerve C) _⦋1⦌)
    (x : (SimplicialNerve C) _⦋n⦌) (h : u.obj ⟨⟨1⟩⟩ = x.obj ⟨⊥⟩) : ConeData x (u.obj ⟨⟨0⟩⟩) :=
  ConeData.act x (u.obj ⟨⟨0⟩⟩) (fun q => arrMap u (edgeArr q)) (fun _ => rfl) (fun _ => h)
    (fun θ => (congrArg (arrMap (D := C) u) (edgeArr_map θ).symm).trans (arrMap_map u θ _))

open Classical in
/- The simplex obtained from `x` by composition of its first edge with `u`. -/
noncomputable def nervePre {n : ℕ} (u : (SimplicialNerve C) _⦋1⦌) (x : (SimplicialNerve C) _⦋n⦌) :
    (SimplicialNerve C) _⦋n⦌ :=
  if h : u.obj ⟨⟨1⟩⟩ = x.obj ⟨⊥⟩ then (preData u x h).functor else x

section
variable {n : ℕ} {u : (SimplicialNerve C) _⦋1⦌} {x : (SimplicialNerve C) _⦋n⦌}
  (h : (SimplicialNerve C).δ 0 u = SSet.initVertex x) {q : SimplexCategoryᵒᵖ}
  {w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 1)))) q}

include h

lemma nervePre_obj_bot : (nervePre (C := C) u x).obj ⟨⊥⟩ = u.obj ⟨⟨0⟩⟩ := by
  rw [nervePre, dite_eq_left (obj_eq_of_eq h)]
  exact (preData u x _).functor_obj_bot

private lemma arrMap_nervePre :
    arrMap (nervePre (C := C) u x) w = (preData u x (obj_eq_of_eq h)).fn q w := by
  rw [nervePre, dite_eq_left (obj_eq_of_eq h), ConeData.arrMap_functor]

lemma nervePre_of_ne (hw : w.1.as ≠ ⊥) : arrMap (nervePre (C := C) u x) w = arrMap x w := by
  rw [arrMap_nervePre h, ConeData.fn_of_ne _ hw]

lemma nervePre_bot_bot (hw : w.1.as = ⊥) (hw' : w.2.1.as = ⊥) :
    arrMap (nervePre (C := C) u x) w = Arr.id C (u.obj ⟨⟨0⟩⟩) q := by
  rw [arrMap_nervePre h, ConeData.fn_bot_bot _ hw hw']

lemma nervePre_bot (hw : w.1.as = ⊥) (hw' : w.2.1.as ≠ ⊥) :
    arrMap (nervePre (C := C) u x) w = Arr.comp (arrMap u (edgeArr q)) (arrMap x w) := by
  rw [arrMap_nervePre h, ConeData.fn_bot_of_ne _ hw hw']
  rfl

end

lemma nerve_ext {n : ℕ} {x y : (SimplicialNerve C) _⦋n⦌}
    (h : ∀ q (w : Arr (SimplicialThickening (ULift.{v} (Fin (n + 1)))) q),
      arrMap x w = arrMap y w) : x = y :=
  ext_arrMap h

private lemma map_nervePre {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (h₀ : f.toOrderHom 0 = 0)
    (h₁ : ∀ i, i ≠ 0 → f.toOrderHom i ≠ 0) (u : (SimplicialNerve C) _⦋1⦌)
    (x : (SimplicialNerve C) _⦋n⦌) (h : (SimplicialNerve C).δ 0 u = SSet.initVertex x) :
    (SimplicialNerve C).map f.op (nervePre (C := C) u x) =
      nervePre (C := C) u ((SimplicialNerve C).map f.op x) := by
  have h' : (SimplicialNerve C).δ 0 u = SSet.initVertex ((SimplicialNerve C).map f.op x) :=
    h.trans (SSet.initVertex_map f h₀ x).symm
  have key (a : ULift.{v} (Fin (m + 1))) : f.toOrderHom.uliftMap a = ⊥ ↔ a = ⊥ := by
    obtain ⟨a⟩ := a
    constructor
    · intro e
      by_contra hne
      exact h₁ a (fun e => hne (congrArg ULift.up e)) (congrArg ULift.down e)
    · intro e
      obtain rfl : a = 0 := congrArg ULift.down e
      exact congrArg ULift.up h₀
  refine nerve_ext fun q w => ?_
  rw [arrMap_map_op]
  by_cases hw : w.1.as = ⊥
  · by_cases hw' : w.2.1.as = ⊥
    · rw [nervePre_bot_bot h' hw hw']
      exact nervePre_bot_bot h ((key _).mpr hw) ((key _).mpr hw')
    · rw [nervePre_bot h' hw hw']
      exact nervePre_bot h ((key _).mpr hw) (fun e => hw' ((key _).mp e))
  · rw [nervePre_of_ne h' hw]
    exact nervePre_of_ne h (fun e => hw ((key _).mp e))

lemma δ_σ_zero_of_ne_bot {n : ℕ} (a : ULift.{v} (Fin (n + 2))) (h : a ≠ ⊥) :
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap
      ((SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom.uliftMap a :
        ULift.{v} (Fin (n + 1))) = a := by
  obtain ⟨a⟩ := a
  have h' : a ≠ 0 := fun e => h (congrArg ULift.up e)
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr h'
  refine congrArg ULift.up ?_
  change Fin.succAbove 0 (Fin.predAbove 0 a.succ) = a.succ
  simp

lemma arrMap_of_eq {E : Type*} [EnrichedCategory SSet.{v} E] {J : Type v} [LinearOrder J]
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening J) E) {q : SimplexCategoryᵒᵖ}
    {w : Arr (SimplicialThickening J) q} (h : w.1 = w.2.1) :
    arrMap x w = Arr.id E (x.obj w.1) q := by
  rw [eq_id h, arrMap_id]
  rfl

private lemma δ_zero_nervePre {n : ℕ} (u : (SimplicialNerve C) _⦋1⦌)
    (x : (SimplicialNerve C) _⦋n + 1⦌) (h : (SimplicialNerve C).δ 0 u = SSet.initVertex x) :
    (SimplicialNerve C).δ 0 (nervePre (C := C) u x) = (SimplicialNerve C).δ 0 x :=
  nerve_ext fun _ w => nervePre_of_ne (C := C) h (w := arrMap (opFunctor (SimplexCategory.δ 0)) w)
    (fun e => Fin.succ_ne_zero w.1.as.down (congrArg ULift.down e))

lemma arrMap_σ_zero_edgeArr (y : (SimplicialNerve C) _⦋0⦌) (q : SimplexCategoryᵒᵖ) :
    arrMap (D := C) ((SimplicialNerve C).σ 0 y) (edgeArr q) = Arr.id C (y.obj ⟨⟨0⟩⟩) q :=
  arrMap_of_eq y (w := arrMap (opFunctor (SimplexCategory.σ 0)) (edgeArr q))
    (congrArg SimplicialThickening.mk (congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)))

variable (C) in
/- The head action on the simplicial nerve of a simplicial category given by composition of the
first edge of a simplex with an edge. -/
@[expose]
noncomputable def nerveHeadAction : SSet.HeadAction (SimplicialNerve C) where
  pre u x := nervePre (C := C) u x
  δ_zero_pre u x h := by exact δ_zero_nervePre u x h
  δ_succ_pre u x j h := by
    refine map_nervePre _ ?_ (fun i hi => ?_) u x h
    · change Fin.succAbove j.succ 0 = 0
      simp
    · change Fin.succAbove j.succ i ≠ 0
      exact Fin.succAbove_ne_zero _ hi
  δ_one_pre u x h := vertex_ext (nervePre_obj_bot h)
  σ_succ_pre u x j h := by
    refine map_nervePre _ ?_ (fun i hi => ?_) u x h
    · change Fin.predAbove j.succ 0 = 0
      simp
    · change Fin.predAbove j.succ i ≠ 0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [Fin.succ_predAbove_succ]
      exact Fin.succ_ne_zero _
  pre_id x := by
    have h : (SimplicialNerve C).δ 0 ((SimplicialNerve C).σ 0 (SSet.initVertex x)) =
        SSet.initVertex x := SSet.CanSystem.δ_zero_id _
    refine nerve_ext fun q w => ?_
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot h hw hw',
          arrMap_of_eq x (congrArg SimplicialThickening.mk (hw.trans hw'.symm))]
        exact congrArg (fun a => Arr.id C (x.obj ⟨a⟩) q) hw.symm
      · rw [nervePre_bot h hw hw']
        rw [arrMap_σ_zero_edgeArr, Arr.id_comp]
        exact congrArg x.obj (congrArg SimplicialThickening.mk hw)
    · rw [nervePre_of_ne h hw]
  pre_pre v u x h h' := by
    have h₃ : (SimplicialNerve C).δ 0 v = SSet.initVertex u :=
      h'.trans (SSet.initVertex_edge u).symm
    have h₁ : (SimplicialNerve C).δ 0 v = SSet.initVertex (nervePre (C := C) u x) :=
      vertex_ext ((obj_eq_of_eq h₃).trans (nervePre_obj_bot h).symm)
    have h₂ : (SimplicialNerve C).δ 0 (nervePre (C := C) v u) = SSet.initVertex x :=
      (δ_zero_nervePre v u h₃).trans h
    refine nerve_ext fun q w => ?_
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot h₁ hw hw', nervePre_bot_bot h₂ hw hw']
        exact congrArg (fun a => Arr.id C a q) (nervePre_obj_bot h₃).symm
      · rw [nervePre_bot h₁ hw hw', nervePre_bot h₂ hw hw', nervePre_bot h hw hw',
          nervePre_bot h₃ rfl (edgeArr_snd_ne q), Arr.assoc]
        · exact obj_eq_of_eq h₃
        · refine (obj_eq_of_eq h).trans (congrArg x.obj (congrArg SimplicialThickening.mk hw.symm))
    · rw [nervePre_of_ne h₁ hw, nervePre_of_ne h₂ hw, nervePre_of_ne h hw]
  pre_σ u := by
    have h : (SimplicialNerve C).δ 0 u =
        SSet.initVertex ((SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 u)) := by
      rw [SSet.initVertex_σ, SSet.initVertex_zero]
    refine nerve_ext fun q w => ?_
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot h hw hw',
          arrMap_of_eq u (congrArg SimplicialThickening.mk (hw.trans hw'.symm))]
        exact congrArg (fun a => Arr.id C (u.obj ⟨a⟩) q) hw.symm
      · rw [nervePre_bot h hw hw', eq_edgeArr hw hw', arrMap_σ_zero_edgeArr, Arr.comp_id]
        rfl
    · rw [nervePre_of_ne h hw]
      have h₁ : w.1 = ⟨⟨1⟩⟩ := congrArg SimplicialThickening.mk (eq_one_of_ne_bot _ hw)
      have h₂ : w.2.1 = ⟨⟨1⟩⟩ := congrArg SimplicialThickening.mk (eq_one_of_ne_bot _
        (fun e => hw (le_bot_iff.mp ((arr_le w).trans_eq e))))
      rw [arrMap_of_eq u (h₁.trans h₂.symm)]
      refine (arrMap_of_eq u (w := arrMap (opFunctor (SimplexCategory.δ 0))
        (arrMap (opFunctor (SimplexCategory.σ 0)) w)) ?_).trans ?_
      · exact congrArg SimplicialThickening.mk (congrArg ULift.up
          (congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ _)))
      · refine congrArg (fun a => Arr.id C (u.obj a) q) (Eq.trans ?_ h₁.symm)
        exact congrArg SimplicialThickening.mk (congrArg ULift.up
          (congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ 0)))

end nerve

end CategoryTheory.SimplicialNerve
