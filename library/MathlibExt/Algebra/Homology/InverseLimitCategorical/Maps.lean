/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.Basic

/-!
# Original tower maps and native limit functoriality

A map of the original additive towers defines a native natural transformation.
Mathlib's limit functor supplies its map on the chosen limits. The comparison
with coherent families identifies this map with the original componentwise
map. Identity, composition and change of coherent-family coordinates retain
the same transition maps and the same canonical projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace AdditiveInverseTower.Categorical

open CategoryTheory CategoryTheory.Limits Opposite

variable {A A' A'' : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (A' n)]
  [∀ n, AddCommGroup (A'' n)]
  (step : ∀ n, A (n + 1) →+ A n)
  (step' : ∀ n, A' (n + 1) →+ A' n)

/-- Original componentwise tower maps define a native natural transformation. -/
def diagramMap (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    diagram step ⟶ diagram step' :=
  NatTrans.ofOpSequence (F := diagram step) (G := diagram step')
    (fun n => AddCommGrpCat.ofHom (f n)) (by
      intro n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      have hs := congrArg
        (fun g : (diagram step).obj (op (n + 1)) ⟶ (diagram step).obj (op n) => g x)
        (diagram_map_succ step n)
      have ht := congrArg
        (fun g : (diagram step').obj (op (n + 1)) ⟶ (diagram step').obj (op n) =>
          g (f (n + 1) x))
        (diagram_map_succ step' n)
      have h := congrArg (fun g : A (n + 1) →+ A' n => g x) (hf n)
      change (diagram step).map (homOfLE (Nat.le_add_right n 1)).op x = step n x at hs
      change (diagram step').map (homOfLE (Nat.le_add_right n 1)).op (f (n + 1) x) =
        step' n (f (n + 1) x) at ht
      change step' n (f (n + 1) x) = f n (step n x) at h
      change f n ((diagram step).map (homOfLE (Nat.le_add_right n 1)).op x) =
        (diagram step').map (homOfLE (Nat.le_add_right n 1)).op (f (n + 1) x)
      exact (congrArg (f n) hs).trans (h.symm.trans ht.symm))

/-- The natural transformation retains the original map at each object. -/
@[simp] theorem diagramMap_app (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    (diagramMap step step' f hf).app (op n) = AddCommGrpCat.ofHom (f n) := rfl

/-- The original coherent-family map retains each original evaluation square. -/
@[reassoc] theorem coherentMap_π (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    AddCommGrpCat.ofHom (AdditiveInverseTower.map step step' f hf) ≫
        AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step' n) =
      AddCommGrpCat.ofHom (AdditiveInverseTower.evaluation step n) ≫
        AddCommGrpCat.ofHom (f n) :=
  congrArg (fun g : Coherent step →+ A' n => AddCommGrpCat.ofHom g)
    (AdditiveInverseTower.evaluation_map step step' f hf n)

/-- The native limit functor gives the map of the actual chosen limit objects. -/
def categoricalMap (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    limit (diagram step) ⟶ limit (diagram step') :=
  lim.map (diagramMap step step' f hf)

/-- Native limit functoriality retains the original component map. -/
@[reassoc (attr := simp)] theorem categoricalMap_π (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    categoricalMap step step' f hf ≫ limit.π (diagram step') (op n) =
      limit.π (diagram step) (op n) ≫ AddCommGrpCat.ofHom (f n) := by
  have happ := congrArg
    (fun g : (diagram step).obj (op n) ⟶ (diagram step').obj (op n) =>
      limit.π (diagram step) (op n) ≫ g)
    (diagramMap_app step step' f hf n)
  exact (limit.map_π (diagramMap step step' f hf) (op n)).trans happ

/-- The native map is computed by the original coherent-family map. -/
@[reassoc] theorem categoricalMap_comp_limitIsoCoherent (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    categoricalMap step step' f hf ≫ (limitIsoCoherent step').hom =
      (limitIsoCoherent step).hom ≫
        AddCommGrpCat.ofHom (AdditiveInverseTower.map step step' f hf) := by
  apply (coherentConeIsLimit step').hom_ext
  intro j
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let n := j.unop
  have hπ := congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        (diagram step').obj (op n) => g x)
    (categoricalMap_π step step' f hf n)
  change limitEvaluation step' n (categoricalMap step step' f hf x) =
    f n (limitEvaluation step n x) at hπ
  have he := congrArg (fun g : Coherent step →+ A' n => g (toCoherent step x))
    (AdditiveInverseTower.evaluation_map step step' f hf n)
  change AdditiveInverseTower.evaluation step' n
      (AdditiveInverseTower.map step step' f hf (toCoherent step x)) =
    f n (AdditiveInverseTower.evaluation step n (toCoherent step x)) at he
  change AdditiveInverseTower.evaluation step' n
      (toCoherent step' (categoricalMap step step' f hf x)) =
    AdditiveInverseTower.evaluation step' n
      (AdditiveInverseTower.map step step' f hf (toCoherent step x))
  calc
    _ = limitEvaluation step' n (categoricalMap step step' f hf x) :=
      evaluation_toCoherent step' (categoricalMap step step' f hf x) n
    _ = f n (limitEvaluation step n x) := hπ
    _ = f n (AdditiveInverseTower.evaluation step n (toCoherent step x)) :=
      congrArg (f n) (evaluation_toCoherent step x n).symm
    _ = _ := he.symm

/-- The inverse coherent-family chart retains the same native limit map. -/
@[reassoc] theorem limitIsoCoherent_inv_comp_categoricalMap (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    (limitIsoCoherent step).inv ≫ categoricalMap step step' f hf =
      AddCommGrpCat.ofHom (AdditiveInverseTower.map step step' f hf) ≫
        (limitIsoCoherent step').inv := by
  apply (limitIsoCoherent step').eq_comp_inv.mpr
  calc
    _ = (limitIsoCoherent step).inv ≫
        (categoricalMap step step' f hf ≫ (limitIsoCoherent step').hom) :=
      Category.assoc _ _ _
    _ = _ := (limitIsoCoherent step).inv_comp_eq.mpr
      (categoricalMap_comp_limitIsoCoherent step step' f hf)

/-- Original tower maps are recovered elementwise from the native limit map. -/
@[simp] theorem toCoherent_categoricalMap (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (x : ↥(limit (diagram step) : AddCommGrpCat.{u})) :
    toCoherent step' (categoricalMap step step' f hf x) =
      AdditiveInverseTower.map step step' f hf (toCoherent step x) :=
  congrArg
    (fun g : (limit (diagram step) : AddCommGrpCat.{u}) ⟶
        AddCommGrpCat.of (Coherent step') => g.hom' x)
    (categoricalMap_comp_limitIsoCoherent step step' f hf)

/-- An original family map agrees with the native map after returning to the limit. -/
@[simp] theorem categoricalMap_fromCoherent (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (x : Coherent step) :
    categoricalMap step step' f hf (fromCoherent step x) =
      fromCoherent step' (AdditiveInverseTower.map step step' f hf x) :=
  congrArg (fun g : AddCommGrpCat.of (Coherent step) ⟶ limit (diagram step') => g x)
    (limitIsoCoherent_inv_comp_categoricalMap step step' f hf)

/-- Identity component maps satisfy the original tower condition. -/
theorem identity_compatible (n : ℕ) :
    (step n).comp (AddMonoidHom.id (A (n + 1))) =
      (AddMonoidHom.id (A n)).comp (step n) := by
  apply AddMonoidHom.ext
  intro x
  rfl

/-- The native natural transformation of identity components is the identity. -/
@[simp] theorem diagramMap_id :
    diagramMap step step (fun n => AddMonoidHom.id (A n))
      (identity_compatible step) = 𝟙 (diagram step) := by
  apply NatTrans.ext
  funext j
  apply AddCommGrpCat.hom_ext
  rfl

/-- The actual chosen-limit map of the original identities is the identity. -/
@[simp] theorem categoricalMap_id :
    categoricalMap step step (fun n => AddMonoidHom.id (A n))
      (identity_compatible step) = 𝟙 (limit (diagram step)) := by
  let limitFunctor : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} := lim
  exact (congrArg (fun α : diagram step ⟶ diagram step => limitFunctor.map α)
    (diagramMap_id step)).trans (limitFunctor.map_id (diagram step))

variable (step'' : ∀ n, A'' (n + 1) →+ A'' n)

/-- Composition of original component maps satisfies the same tower condition. -/
theorem composition_compatible (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →+ A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) (n : ℕ) :
    (step'' n).comp ((g (n + 1)).comp (f (n + 1))) =
      ((g n).comp (f n)).comp (step n) := by
  rw [← AddMonoidHom.comp_assoc, hg, AddMonoidHom.comp_assoc,
    hf, ← AddMonoidHom.comp_assoc]

/-- Composition retains the exact original natural transformations. -/
theorem diagramMap_comp (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →+ A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) :
    diagramMap step step'' (fun n => (g n).comp (f n))
        (composition_compatible step step' step'' f hf g hg) =
      diagramMap step step' f hf ≫ diagramMap step' step'' g hg := by
  apply NatTrans.ext
  funext j
  apply AddCommGrpCat.hom_ext
  rfl

/-- Native limit functoriality retains composition of the original tower maps. -/
theorem categoricalMap_comp (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : ∀ n, A' n →+ A'' n)
    (hg : ∀ n, (step'' n).comp (g (n + 1)) = (g n).comp (step' n)) :
    categoricalMap step step' f hf ≫ categoricalMap step' step'' g hg =
      categoricalMap step step'' (fun n => (g n).comp (f n))
        (composition_compatible step step' step'' f hf g hg) := by
  change lim.map (diagramMap step step' f hf) ≫
      lim.map (diagramMap step' step'' g hg) = _
  rw [categoricalMap, diagramMap_comp]
  exact (Functor.map_comp _ _ _).symm

/-- A map of native limits is determined by its original component equations. -/
theorem categoricalMap_unique (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n))
    (g : limit (diagram step) ⟶ limit (diagram step'))
    (hg : ∀ n, g ≫ limit.π (diagram step') (op n) =
      limit.π (diagram step) (op n) ≫ AddCommGrpCat.ofHom (f n)) :
    g = categoricalMap step step' f hf := by
  apply limit.hom_ext
  intro j
  exact (hg j.unop).trans (categoricalMap_π step step' f hf j.unop).symm

end AdditiveInverseTower.Categorical
