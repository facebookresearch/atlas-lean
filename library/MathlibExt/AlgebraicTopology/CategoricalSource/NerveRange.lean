/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveHeadAction

/-!
# The ordinary nerve inside the simplicial nerve

Let `C` be a simplicial category. A simplex of the simplicial nerve of `C` is in the image of the
nerve of the underlying category if and only if, as a simplicial functor on a simplicial thickening,
its value on an arrow only depends on the endpoints. Consequently a simplex of positive dimension is
in this image if and only if it is strict for the head action and its face opposite to the first
vertex is in the image (`CategoryTheory.SimplicialNerve.mem_range_succ_iff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/- The simplicial functors on a simplicial thickening whose value on an arrow only depends on the
endpoints of the arrow. -/
private def Thin {J : Type v} [LinearOrder J]
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) : Prop :=
  ∀ (q : SimplexCategoryᵒᵖ) (w w' : Arr (SimplicialThickening J) q), w.1 = w'.1 → w.2.1 = w'.2.1 →
    arrMap x w = arrMap x w'

private lemma thin_ofFunctor {J : Type v} [LinearOrder J] (G : J ⥤ C) :
    Thin (SimplicialThickening.ofFunctor G) := by
  rintro q ⟨i, j, s⟩ ⟨i', j', s'⟩ h h'
  obtain rfl : i = i' := h
  obtain rfl : j = j' := h'
  rfl

private lemma Thin.eq_ofFunctor {J : Type v} [LinearOrder J]
    {x : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (hx : Thin x) :
    x = SimplicialThickening.ofFunctor (SimplicialThickening.toFunctor x) := by
  refine ext_arrMap fun q w => ?_
  obtain ⟨i, j, s⟩ := w
  have h : i.as ≤ j.as := SimplicialThickening.Path.le (s.obj 0)
  refine (hx q ⟨i, j, s⟩ ⟨i, j, (SimplicialThickening.pathVertex h).app q PUnit.unit⟩ rfl
    rfl).trans ?_
  have e : (SimplicialThickening.ofFunctor (SimplicialThickening.toFunctor x)).map i j =
      toUnit _ ≫ SimplicialThickening.pathVertex h ≫ x.map i j := by
    rw [SimplicialThickening.ofFunctor_map_eq _ h]
    congr 1
    exact Equiv.apply_symm_apply _ _
  have e' := congrArg (fun f => f.app q s) e
  exact (congrArg (fun a => (⟨x.obj i, x.obj j, a⟩ : Arr C q)) e').symm

private lemma mem_range_iff {n : ℕ} (x : (SimplicialNerve C) _⦋n⦌) :
    x ∈ (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).obj (op ⦋n⦌) ↔ Thin (C := C) x := by
  constructor
  · rintro ⟨G, rfl⟩
    rw [SimplicialNerve.fromNerve_app_apply]
    exact thin_ofFunctor _
  · intro hx
    refine ⟨(Monotone.functor (f := (ULift.up : Fin (n + 1) → ULift.{v} _)) fun _ _ h ↦ h) ⋙
      SimplicialThickening.toFunctor (C := C) x, ?_⟩
    rw [SimplicialNerve.fromNerve_app_apply]
    exact hx.eq_ofFunctor.symm

private lemma Thin.map_op {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : (SimplicialNerve C) _⦋n⦌}
    (hx : Thin (C := C) x) : Thin (C := C) ((SimplicialNerve C).map θ.op x) :=
  fun q w w' h h' => hx q (arrMap (opFunctor θ) w) (arrMap (opFunctor θ) w')
    (congrArg (opFunctor θ).obj h) (congrArg (opFunctor θ).obj h')

private lemma δ_zero_initEdge {X : SSet.{u}} {n : ℕ} (x : X _⦋n + 1⦌) :
    X.δ 0 (SSet.initEdge x) = SSet.initVertex (X.δ 0 x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  congr 3

lemma mem_range_succ_iff {n : ℕ} (x : (SimplicialNerve C) _⦋n + 1⦌) :
    x ∈ (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).obj (op ⦋n + 1⦌) ↔
      (nerveHeadAction C).Strict x ∧ (SimplicialNerve C).δ 0 x ∈
        (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).obj (op ⦋n⦌) := by
  rw [mem_range_iff, mem_range_iff]
  have hE := δ_zero_initEdge x
  have hE' : (SimplicialNerve C).δ 0 (SSet.initEdge x) =
      SSet.initVertex ((SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 x)) := by
    rw [SSet.initVertex_σ, hE]
  constructor
  · intro hx
    refine ⟨⟨hE, nerve_ext fun q w => ?_⟩, hx.map_op _⟩
    change _ = arrMap (nervePre (C := C) (SSet.initEdge x)
      ((SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 x))) w
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot hE' hw hw',
          arrMap_of_eq x (congrArg SimplicialThickening.mk (hw.trans hw'.symm))]
        exact congrArg (fun a => Arr.id C (x.obj ⟨a⟩) q) hw
      · rw [nervePre_bot hE' hw hw']
        let a := arrMap (opFunctor (SSet.firstEdge n)) (edgeArr q)
        let b := arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2))))
          (arrMap (opFunctor (SimplexCategory.σ (0 : Fin (n + 1)))) w)
        have hab : a.2.1 = b.1 := by
          refine congrArg SimplicialThickening.mk (congrArg ULift.up ?_)
          change (1 : Fin (n + 2)) = Fin.succAbove 0 (Fin.predAbove 0 w.1.as.down)
          rw [show w.1.as.down = 0 from congrArg ULift.down hw]
          simp
        refine Eq.trans ?_ (arrMap_comp x hab)
        refine hx q _ _ ?_ ?_
        · rw [Arr.comp_fst hab]
          exact congrArg SimplicialThickening.mk hw
        · rw [Arr.comp_snd hab]
          exact (congrArg SimplicialThickening.mk (δ_σ_zero_of_ne_bot _ hw')).symm
    · rw [nervePre_of_ne hE' hw]
      have hw' : w.2.1.as ≠ ⊥ := fun e => hw (le_bot_iff.mp ((arr_le w).trans_eq e))
      exact hx q w (arrMap (opFunctor (SimplexCategory.δ (0 : Fin (n + 2))))
          (arrMap (opFunctor (SimplexCategory.σ (0 : Fin (n + 1)))) w))
        (congrArg SimplicialThickening.mk (δ_σ_zero_of_ne_bot _ hw)).symm
        (congrArg SimplicialThickening.mk (δ_σ_zero_of_ne_bot _ hw')).symm
  · rintro ⟨⟨-, h⟩, hx⟩ q w w' h₁ h₂
    have hx' := hx.map_op (SimplexCategory.σ (0 : Fin (n + 1)))
    rw [h]
    change arrMap (nervePre (C := C) (SSet.initEdge x)
        ((SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 x))) w =
      arrMap (nervePre (C := C) (SSet.initEdge x)
        ((SimplicialNerve C).σ 0 ((SimplicialNerve C).δ 0 x))) w'
    by_cases hw : w.1.as = ⊥
    · by_cases hw' : w.2.1.as = ⊥
      · rw [nervePre_bot_bot hE' hw hw', nervePre_bot_bot hE' (h₁ ▸ hw) (h₂ ▸ hw')]
      · rw [nervePre_bot hE' hw hw', nervePre_bot hE' (h₁ ▸ hw) (h₂ ▸ hw')]
        exact congrArg _ (hx' q w w' h₁ h₂)
    · rw [nervePre_of_ne hE' hw, nervePre_of_ne hE' (h₁ ▸ hw)]
      exact hx' q w w' h₁ h₂

end CategoryTheory.SimplicialNerve
