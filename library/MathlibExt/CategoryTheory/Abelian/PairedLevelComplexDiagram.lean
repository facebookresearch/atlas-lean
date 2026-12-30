/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import MathlibExt.Topology.Sheaves.PairedLevelAlexandrov
meta import Lean.Elab.Tactic.Omega

/-!
# Nonnegative complexes as paired-level diagrams

The main vertex of level n contains K.X n and the other vertex contains zero.
Adjacent main maps are the original differential; longer maps vanish because
they factor through an other vertex. This gives a fully faithful additive
functor preserving finite limits and colimits, with no model or limit Iso input.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace Topology.PairedLevel

/-- Every order arrow is nondecreasing in level. -/
theorem level_le_of_le {x y : PairedLevel} (h : x ≤ y) : x.level ≤ y.level := by
  change x = y ∨ x.level < y.level at h
  rcases h with rfl | h
  · exact le_refl _
  · exact Nat.le_of_lt h

/-- An arrow from a main vertex to an other vertex strictly increases level. -/
theorem level_lt_main_other {n m : ℕ} (h : main n ≤ other m) : n < m := by
  change main n = other m ∨ n < m at h
  rcases h with h | h
  · have hb : (false : Bool) = true := congrArg PairedLevel.branch h
    cases hb
  · exact h

/-- An arrow from an other vertex to a main vertex strictly increases level. -/
theorem level_lt_other_main {n m : ℕ} (h : other n ≤ main m) : n < m := by
  change other n = main m ∨ n < m at h
  rcases h with h | h
  · have hb : (true : Bool) = false := congrArg PairedLevel.branch h
    cases hb
  · exact h

end Topology.PairedLevel

namespace CategoryTheory.PairedLevelComplexDiagram

open Limits HomologicalComplex Topology.PairedLevel
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The main-to-main map is identity on equal levels and the original differential otherwise. -/
def mainMap (K : CochainComplex C ℕ) (n m : ℕ) : K.X n ⟶ K.X m :=
  if h : n = m then eqToHom (congrArg K.X h) else K.d n m

/-- The actual paired-level coefficient object. -/
def obj (K : CochainComplex C ℕ) : Topology.PairedLevel → C
  | ⟨n, false⟩ => K.X n
  | ⟨_, true⟩ => (0 : C)

/-- The actual diagram arrow, including its zero other-branch maps. -/
def map (K : CochainComplex C ℕ) {x y : Topology.PairedLevel} (_f : x ⟶ y) :
    obj K x ⟶ obj K y :=
  match x, y with
  | ⟨n, false⟩, ⟨m, false⟩ => mainMap K n m
  | ⟨_, false⟩, ⟨_, true⟩ => 0
  | ⟨_, true⟩, ⟨_, false⟩ => 0
  | ⟨_, true⟩, ⟨_, true⟩ => 0

private theorem mainMap_comp (K : CochainComplex C ℕ) (n m l : ℕ)
    (hnm : n ≤ m) (hml : m ≤ l) :
    mainMap K n l = mainMap K n m ≫ mainMap K m l := by
  by_cases hnm' : n = m
  · subst m
    simp [mainMap]
  · by_cases hml' : m = l
    · subst l
      simp [mainMap]
    · have hnl : n ≠ l := by omega
      have hs : ¬ (ComplexShape.up ℕ).Rel n l := by
        change ¬ n + 1 = l
        omega
      simp only [mainMap, dite_eq_right hnm', dite_eq_right hml', dite_eq_right hnl]
      rw [K.shape n l hs, K.d_comp_d]

/-- The genuine diagram of a nonnegative complex on the paired-level poset. -/
def diagram (K : CochainComplex C ℕ) : Topology.PairedLevel ⥤ C where
  obj := obj K
  map := map K
  map_id x := by
    rcases x with ⟨n, b⟩
    cases b
    · change mainMap K n n = 𝟙 (K.X n)
      simp [mainMap]
    · change (0 : (0 : C) ⟶ (0 : C)) = 𝟙 (0 : C)
      exact (Limits.isZero_zero C).eq_of_src _ _
  map_comp {x y z} f g := by
    rcases x with ⟨n, bx⟩
    rcases y with ⟨m, bY⟩
    rcases z with ⟨l, bz⟩
    cases bx <;> cases bY <;> cases bz
    · exact mainMap_comp K n m l (level_le_of_le f.le) (level_le_of_le g.le)
    · change (0 : K.X n ⟶ (0 : C)) = mainMap K n m ≫ (0 : K.X m ⟶ (0 : C))
      simp only [comp_zero]
    · have hnm : n < m := level_lt_main_other f.le
      have hml : m < l := level_lt_other_main g.le
      have hnl : n ≠ l := by omega
      have hs : ¬ (ComplexShape.up ℕ).Rel n l := by
        change ¬ n + 1 = l
        omega
      change mainMap K n l = (0 : K.X n ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ K.X l)
      simp only [mainMap, dite_eq_right hnl, K.shape n l hs, zero_comp]
    · simp [map]
    · change (0 : (0 : C) ⟶ K.X l) = (0 : (0 : C) ⟶ K.X m) ≫ mainMap K m l
      simp only [zero_comp]
    · simp [map]
    · simp [map]
    · simp [map]

/-- A complex morphism acts by its original components on the main vertices. -/
def mapMorphism {K L : CochainComplex C ℕ} (f : K ⟶ L) : diagram K ⟶ diagram L where
  app x := match x with
    | ⟨n, false⟩ => f.f n
    | ⟨_, true⟩ => 0
  naturality {x y} h := by
    rcases x with ⟨n, bx⟩
    rcases y with ⟨m, bY⟩
    cases bx <;> cases bY
    · change mainMap K n m ≫ f.f m = f.f n ≫ mainMap L n m
      by_cases hnm : n = m
      · subst m
        simp [mainMap]
      · simpa only [mainMap, dite_eq_right hnm] using (f.comm n m).symm
    · change (0 : K.X n ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ (0 : C)) =
        f.f n ≫ (0 : L.X n ⟶ (0 : C))
      simp only [comp_zero]
    · change (0 : (0 : C) ⟶ K.X m) ≫ f.f m =
        (0 : (0 : C) ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ L.X m)
      simp only [zero_comp]
    · rfl

/-- The actual additive paired-level diagram functor. -/
def functor (C : Type u) [Category.{v} C] [Abelian C] :
    CochainComplex C ℕ ⥤ Topology.PairedLevel ⥤ C where
  obj := diagram
  map := mapMorphism
  map_id K := by
    ext x
    rcases x with ⟨n, b⟩
    cases b
    · change (𝟙 K : K ⟶ K).f n = 𝟙 (K.X n)
      exact HomologicalComplex.id_f K n
    · change (0 : (0 : C) ⟶ (0 : C)) = 𝟙 (0 : C)
      exact (Limits.isZero_zero C).eq_of_src _ _
  map_comp f g := by
    ext x
    rcases x with ⟨n, b⟩
    cases b
    · change (f ≫ g).f n = f.f n ≫ g.f n
      exact HomologicalComplex.comp_f f g n
    · change (0 : (0 : C) ⟶ (0 : C)) =
        (0 : (0 : C) ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ (0 : C))
      simp only [zero_comp]

instance functor_additive : (functor C).Additive where
  map_add {K L f g} := by
    ext x
    change (mapMorphism (f + g)).app x = (mapMorphism f + mapMorphism g).app x
    rw [NatTrans.app_add]
    rcases x with ⟨n, b⟩
    cases b
    · change (f + g).f n = f.f n + g.f n
      exact HomologicalComplex.add_f_apply f g n
    · change (0 : (0 : C) ⟶ (0 : C)) = 0 + 0
      exact (zero_add (0 : (0 : C) ⟶ (0 : C))).symm

instance functor_faithful : (functor C).Faithful where
  map_injective {K L} {f g} h := by
    ext n
    exact congrArg (fun t : diagram K ⟶ diagram L => t.app (main n)) h

/-- Main-vertex components recover the original complex morphism. -/
def preimage {K L : CochainComplex C ℕ} (t : diagram K ⟶ diagram L) : K ⟶ L where
  f n := t.app (main n)
  comm' n m hnm := by
    have hn : n + 1 = m := hnm
    have hlt : (main n).level < (main m).level := by
      change n < m
      omega
    let h : main n ⟶ main m := homOfLE (le_of_level_lt hlt)
    let tn : K.X n ⟶ L.X n := t.app (main n)
    let tm : K.X m ⟶ L.X m := t.app (main m)
    have ht := t.naturality h
    change mainMap K n m ≫ tm = tn ≫ mainMap L n m at ht
    have hne : n ≠ m := by omega
    simp only [mainMap, dite_eq_right hne] at ht
    change tn ≫ L.d n m = K.d n m ≫ tm
    exact ht.symm

instance functor_full : (functor C).Full where
  map_surjective {K L} t := by
    refine ⟨preimage t, ?_⟩
    ext x
    rcases x with ⟨n, b⟩
    cases b
    · rfl
    · change (0 : (0 : C) ⟶ (0 : C)) = t.app (other n)
      exact (Limits.isZero_zero C).eq_of_src _ _

instance functor_preservesFiniteLimits : PreservesFiniteLimits (functor C) where
  preservesFiniteLimits J _ _ := by
    apply preservesLimitsOfShape_of_evaluation (functor C) J
    intro x
    rcases x with ⟨n, b⟩
    cases b
    · change PreservesLimitsOfShape J (HomologicalComplex.eval C (ComplexShape.up ℕ) n)
      infer_instance
    · let G := functor C ⋙ (evaluation Topology.PairedLevel C).obj (other n)
      have hG : IsZero G := G.isZero (fun _ => by
        change IsZero (0 : C)
        exact Limits.isZero_zero C)
      exact G.preservesLimitsOfShape_of_isZero hG J

instance functor_preservesFiniteColimits : PreservesFiniteColimits (functor C) where
  preservesFiniteColimits J _ _ := by
    apply preservesColimitsOfShape_of_evaluation (functor C) J
    intro x
    rcases x with ⟨n, b⟩
    cases b
    · change PreservesColimitsOfShape J (HomologicalComplex.eval C (ComplexShape.up ℕ) n)
      infer_instance
    · let G := functor C ⋙ (evaluation Topology.PairedLevel C).obj (other n)
      have hG : IsZero G := G.isZero (fun _ => by
        change IsZero (0 : C)
        exact Limits.isZero_zero C)
      exact G.preservesColimitsOfShape_of_isZero hG J

/-- Original short exact sequences of complexes give genuine short exact diagrams. -/
theorem map_shortExact (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) :
    (S.map (functor C)).ShortExact :=
  hS.map_of_exact (functor C)

end CategoryTheory.PairedLevelComplexDiagram
