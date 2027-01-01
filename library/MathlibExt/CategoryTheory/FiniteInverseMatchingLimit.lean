/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.PosetSubsetLimitMaps
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Genuine finite inverse matching limit class laws

Finite induction uses upper-closed subsets of the same original source.
Each deletion is an actual minimal source object; the full matching maps
of every other original object are retained. The complete source cones
and relative pullback comparison prove the class law at each step. The
empty endpoint has a genuine isomorphism of actual terminal limits. The
full original limit map is read back through the actual full-source
inclusion equivalence.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe w v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.FiniteInverseMatchingLimit

open PosetMatchingLimits PosetUpperClosedLimits PosetSubsetLimitMaps
variable {J : Type w} [PartialOrder J] [Finite J]
  {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C]

/-- Every full original subset has its actual finite source-object presentation. -/
instance subsetFinite (s : ObjectProperty J) : Finite s.FullSubcategory :=
  Finite.of_injective (fun q : s.FullSubcategory => q.obj) (by
    intro q q' h
    exact ObjectProperty.FullSubcategory.ext h)

/-- Deleting an actual original object strictly decreases the finite original source cardinal. -/
theorem deletion_card_lt (s : ObjectProperty J) (p : J) (hp : s p) :
    Nat.card (deletionObjects s p).FullSubcategory < Nat.card s.FullSubcategory := by
  let _ : Fintype s.FullSubcategory := Fintype.ofFinite _
  let _ : Fintype (deletionObjects s p).FullSubcategory := Fintype.ofFinite _
  let i : (deletionObjects s p).FullSubcategory → s.FullSubcategory := fun q => ⟨q.obj, q.property.1⟩
  have hi : Function.Injective i := by
    intro q q' h
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun q : s.FullSubcategory => q.obj) h
  have hpnot : (⟨p, hp⟩ : s.FullSubcategory) ∉ Set.range i := by
    rintro ⟨q, hq⟩
    exact q.property.2 (congrArg (fun q : s.FullSubcategory => q.obj) hq)
  have hc := Fintype.card_lt_of_injective_of_notMem i hi hpnot
  simpa only [Nat.card_eq_fintype_card] using hc

/-- Every nonempty actual finite subsource has an actual original minimal object with every incoming original
  comparison accounted for. -/
theorem exists_minimal_subset (s : ObjectProperty J) (hs : Nonempty s.FullSubcategory) :
    ∃ p, s p ∧ ∀ q, s q → q ≤ p → q = p := by
  let a := Classical.choice hs
  let t : Set J := {q | s q}
  have htn : t.Nonempty := ⟨a.obj, a.property⟩
  obtain ⟨p, hp⟩ := t.toFinite.isPWO.exists_minimal htn
  exact ⟨p, hp.1, fun q hq hqp => le_antisymm hqp (hp.le_of_le hq hqp)⟩

private theorem subsetLimitMap_mem_aux (W : MorphismProperty C) [W.ContainsIdentities] [W.RespectsIso]
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] {X Y : J ⥤ C} (f : X ⟶ Y)
    (k : ℕ) (s : ObjectProperty J) (hk : Nat.card s.FullSubcategory = k) (hs : IsUpperSet (Set.ofPred s))
    (hm : ∀ p, s p → W (relativeMatchingMap f p)) : W (subsetLimitMap f s) := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
      classical
      by_cases he : IsEmpty s.FullSubcategory
      · let t : subsetDiagram X s ⟶ subsetDiagram Y s := Functor.whiskerLeft s.ι f
        let _ : IsIso t := (NatTrans.isIso_iff_isIso_app t).mpr (fun q => False.elim (he.false q))
        let _ : IsIso (subsetLimitMap f s) := inferInstanceAs (IsIso (limMap t))
        exact W.of_isIso _
      · let _ : Nonempty s.FullSubcategory := not_isEmpty_iff.mp he
        obtain ⟨p, hp, hmin⟩ := exists_minimal_subset s inferInstance
        have hd : IsUpperSet (Set.ofPred (deletionObjects s p)) := hs.erase hmin
        have hc : Nat.card (deletionObjects s p).FullSubcategory < k :=
          (deletion_card_lt s p hp).trans_eq hk
        have hr : W (deletionLimitMap f s p) :=
          ih (Nat.card (deletionObjects s p).FullSubcategory) hc (deletionObjects s p) rfl hd
            (fun q hq => hm q hq.1)
        exact subsetLimitMap_mem W f s p hp hs hmin (hm p hp) hr

/-- Every complete original upper-closed subset limit map has its genuine class law from the actual original
  relative matching tests at its original objects. -/
theorem subsetLimitMap_mem (W : MorphismProperty C) [W.ContainsIdentities] [W.RespectsIso]
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] {X Y : J ⥤ C} (f : X ⟶ Y)
    (s : ObjectProperty J) (hs : IsUpperSet (Set.ofPred s)) (hm : ∀ p, s p → W (relativeMatchingMap f p)) :
    W (subsetLimitMap f s) := subsetLimitMap_mem_aux W f (Nat.card s.FullSubcategory) s rfl hs hm

omit [Finite J] in
/-- The full original source is exactly the full original subcategory with every original object included. -/
def fullSourceEquivalence : ObjectProperty.FullSubcategory (fun _ : J => True) ≌ J where
  functor := ObjectProperty.ι (fun _ : J => True)
  inverse :=
    { obj q := ⟨q, trivial⟩
      map f := ObjectProperty.homMk f
      map_id q := by apply ObjectProperty.hom_ext; rfl
      map_comp f g := by apply ObjectProperty.hom_ext; rfl }
  unitIso := NatIso.ofComponents (fun q => ObjectProperty.isoMk (fun _ : J => True) (Iso.refl q.obj)) (by
    intro q q' f
    apply ObjectProperty.hom_ext
    simp)
  counitIso := NatIso.ofComponents (fun q => Iso.refl q) (by intro q q' f; simp)

/-- The complete original finite inverse source limit map belongs to the genuine class derived from every
  original relative matching coefficient map. -/
theorem limitMap_mem (W : MorphismProperty C) [W.ContainsIdentities] [W.RespectsIso]
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] {X Y : J ⥤ C} (f : X ⟶ Y)
    (hm : ∀ p, W (relativeMatchingMap f p)) : W (limMap f) := by
  let s : ObjectProperty J := fun _ => True
  have hs : IsUpperSet (Set.ofPred s) := fun _ _ _ _ => trivial
  have h := subsetLimitMap_mem W f s hs (fun p _ => hm p)
  let e := fullSourceEquivalence (J := J)
  let _ : e.functor.IsEquivalence := e.isEquivalence_functor
  let I := Functor.Initial.limIso (E := C) e.functor
  let E : Arrow.mk (subsetLimitMap f s) ≅ Arrow.mk (limMap f) :=
    Arrow.isoMk (I.app X) (I.app Y) (by
      change I.hom.app X ≫ limMap f = subsetLimitMap f s ≫ I.hom.app Y
      exact (I.hom.naturality f).symm)
  exact (W.arrow_mk_iso_iff E).mp h

end CategoryTheory.Limits.FiniteInverseMatchingLimit
