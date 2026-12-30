/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathProjections
public import MathlibExt.CategoryTheory.DGSourceMore.SimplicialGroupKan

/-!
# The mapping path endpoint is a Kan fibration

For any map `f : A ⟶ B` of simplicial commutative algebras over a commutative ring, the
endpoint projection `finish f : obj f ⟶ B` is a Kan fibration on underlying simplicial
sets. No cofibrancy or weak-equivalence hypothesis on `f` is required.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial
open SSet

variable {k : Type u} [CommRing k] {A B : SAlg k} (p : A ⟶ B)

private abbrev ker (m : SimplexCategoryᵒᵖ) := RingHom.ker (p.app m).hom.toRingHom
private abbrev U (A : SAlg k) := (underlying k).obj A
private abbrev valAt {T : SSet.{u}} (a : T ⟶ U A) (m : SimplexCategoryᵒᵖ) (x : T.obj m) :
    A.obj m := a.app m x

private def kerSpace : SSet.{u} where
  obj m := ker p m
  map {m l} θ := ↾fun z => ⟨(A.map θ).hom z.1, by
    change (p.app l).hom ((A.map θ).hom z.1) = 0
    apply (ConcreteCategory.congr_hom (p.naturality θ) z.1).trans
    change (B.map θ).hom ((p.app m).hom z.1) = 0
    rw [show (p.app m).hom z.1 = 0 from z.2, map_zero]⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (ConcreteCategory.congr_hom (A.map_id m) z.1)
  map_comp θ η := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (ConcreteCategory.congr_hom (A.map_comp θ η) z.1)

private lemma ker_kan : (kerSpace p).KanComplex := by
  let degree (m : SimplexCategoryᵒᵖ) : AddGroup ((kerSpace p).obj m) :=
    inferInstanceAs (AddGroup (ker p m))
  exact SSet.kanComplex_of_addGroup (X := kerSpace p)
    (fun _ _ θ x y => Subtype.ext (map_add (A.map θ).hom x.1 y.1))

private theorem fibration_of_simplex_lifts (h : ∀ (n : ℕ) (i : Fin (n + 2))
    (a : (SSet.horn (n + 1) i : SSet) ⟶ U A) (b : Δ[n + 1] ⟶ U B),
    a ≫ (underlying k).map p = (SSet.horn (n + 1) i).ι ≫ b →
    ∃ v : Δ[n + 1] ⟶ U A, v ≫ (underlying k).map p = b) : IsAlgebraFibration p := by
  intro _ _ j hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a b sq
  obtain ⟨v, hv⟩ := h n i a b sq.w
  let d : (SSet.horn (n + 1) i : SSet) ⟶ kerSpace p := {
    app m := ↾fun z => ⟨valAt a m z - valAt v m z.1, by
      apply (map_sub (p.app m).hom ..).trans
      exact sub_eq_zero.mpr ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hv m) z.1).symm)⟩
    naturality m l θ := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      apply Eq.trans _ (map_sub (A.map θ).hom ..).symm
      exact congrArg₂ (fun x y : A.obj l => x - y) (a.naturality_apply θ z)
        (v.naturality_apply θ z.1) }
  have hfib := ker_kan p
  obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling d
  let fill : Δ[n + 1] ⟶ U A := {
    app m := ↾fun y => (w.app m y).val + valAt v m y
    naturality m l θ := by
      apply ConcreteCategory.hom_ext
      intro z
      apply Eq.trans _ (map_add (A.map θ).hom ..).symm
      exact congrArg₂ (fun x y : A.obj l => x + y)
        (congrArg Subtype.val (w.naturality_apply θ z)) (v.naturality_apply θ z) }
  refine CommSq.HasLift.mk' ⟨fill, ?_, ?_⟩
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    have e := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hw m) z)
    exact (congrArg (fun x : A.obj m => x + valAt v m z.1) e.symm).trans (sub_add_cancel ..)
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    apply (map_add (p.app m).hom _ _).trans
    rw [show (p.app m).hom (w.app m z).val = 0 from (w.app m z).property, zero_add]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hv m) z

variable (f : A ⟶ B)

private def value {n m : SimplexCategoryᵒᵖ} (b : B.obj n) (θ : m.unop ⟶ n.unop) : B.obj m :=
  (B.map θ.op).hom b
private lemma value_nat {n m l : SimplexCategoryᵒᵖ} (b : B.obj n)
    (θ : m.unop ⟶ n.unop) (s : m ⟶ l) :
    (B.map s).hom (value b θ) = value b (s.unop ≫ θ) :=
  (ConcreteCategory.congr_hom (B.map_comp θ.op s) b).symm

-- Add a path from zero to the difference between the simplex and its value at the vertex.
private def modPath {n : SimplexCategoryᵒᵖ} (b : B.obj n) (v : Fin (n.unop.len + 1))
    (c : sections f n) : sections f n := by
  let d (m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (t : Time m) : B.obj m :=
    value b (cut g.unop t) - value b (cut (SimplexCategory.const _ _ v) t)
  refine ⟨(c.1.1, fun m g t => c.1.2 m g t + d m g t), ?_, ?_⟩
  · intro m l g h t
    change (B.map h).hom (_ + _) = _ + _
    rw [map_add, c.2.1]
    apply congrArg (_ + ·)
    dsimp only [d]
    rw [map_sub, value_nat (m := m) b _ h, value_nat (m := m) b _ h]
    rfl
  · intro m g
    change c.1.2 m g (endpoint m 0) + (_ - _) = _
    rw [c.2.2]
    change _ + (value b (SimplexCategory.const _ _ 0) - value b (SimplexCategory.const _ _ 0)) = _
    rw [sub_self, add_zero]

private lemma correction_finish {n : SimplexCategoryᵒᵖ} (b : B.obj n) (v : Fin (n.unop.len + 1))
    (c : sections f n) (e : ((finish f).app n).hom c = value b (SimplexCategory.const _ _ v)) :
    ((finish f).app n).hom (modPath f b v c) = b := by
  change ((finish f).app n).hom c + (value b (cut (𝟙 n.unop) (endpoint n 1)) -
    value b (cut (SimplexCategory.const _ _ v) (endpoint n 1))) = b
  have hid : value b (𝟙 n.unop) = b := ConcreteCategory.congr_hom (B.map_id n) b
  rw [cut_one, cut_one, hid, e]
  abel

/-- The endpoint projection of the mapping path algebra is an algebra fibration. -/
theorem finish_fibration : IsAlgebraFibration (finish f) := by
  apply fibration_of_simplex_lifts
  intro n i a b w
  let v := SimplexCategory.const ⦋n + 1⦌ ⦋n + 1⦌ i
  let z : (horn.{u} (n + 1) i).toSSet _⦋n + 1⦌ := ⟨SSet.stdSimplex.objEquiv.symm v, by
    apply (mem_horn_iff_notMem_range ..).mpr
    exact ⟨i.succAbove 0, Fin.succAbove_ne i 0, fun ⟨_, e⟩ => Fin.succAbove_ne i 0 e.symm⟩⟩
  let c : sections f (op ⦋n + 1⦌) := a.app _ z
  have ec : ((finish f).app _).hom c = value (SSet.yonedaEquiv b) v := by
    apply (ConcreteCategory.congr_hom (NatTrans.congr_app w _) z).trans
    have e' := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := U B) (SSet.yonedaEquiv b) v
    rw [Equiv.symm_apply_apply] at e'
    exact e'
  let y : (U (obj f)) _⦋n + 1⦌ := modPath f (SSet.yonedaEquiv b) i c
  refine ⟨(SSet.yonedaEquiv (X := U (obj f)) (n := ⦋n + 1⦌)).symm y, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact correction_finish f _ _ c ec

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
