/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import MathlibExt.Algebra.Homology.ZeroDifferential

/-!
# Null-homotopies for zero-differential complexes

For every complex shape, maps from zero-differential complexes of projectives to acyclic
complexes are null-homotopic. Dually, maps from acyclic complexes to zero-differential complexes
of injectives are null-homotopic. Incoming and outgoing exact sequence maps provide the homotopy
components. For integer cochains these give K-projectivity and K-injectivity without a
boundedness condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A chain map from a zero-differential complex has cycle-valued components.

Source: derived here. -/
lemma zeroSourceCycle (f : K ⟶ L)
    (hd : HomologicalComplex.ZeroDifferential K) (i : ι) :
    f.f i ≫ L.d i (c.next i) = 0 := by
  rw [f.comm, hd, zero_comp]

/-- Projectivity lifts each cycle-valued component across the incoming map of an acyclic target.

Source: derived here. -/
def projectiveZeroLift (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : HomologicalComplex.ZeroDifferential K) (hL : L.Acyclic) (i : ι) :
    K.X i ⟶ L.X (c.prev i) :=
  CategoryTheory.ShortComplex.Exact.liftFromProjective (S := L.sc i)
    (hL i) (f.f i) (zeroSourceCycle f hd i)

/-- The projective lift followed by the incoming differential is the given chain-map component.

Source: derived here. -/
lemma projectiveZeroLift_comp (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : HomologicalComplex.ZeroDifferential K) (hL : L.Acyclic) (i : ι) :
    projectiveZeroLift f hd hL i ≫ L.d (c.prev i) i = f.f i :=
  CategoryTheory.ShortComplex.Exact.liftFromProjective_comp (S := L.sc i)
    (hL i) (f.f i) (zeroSourceCycle f hd i)

/-- The projective lift supplies a homotopy component along an incoming shape relation, and zero
otherwise.

Source: derived here. -/
def projectiveZeroComponent (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : HomologicalComplex.ZeroDifferential K) (hL : L.Acyclic) (i j : ι) : K.X i ⟶ L.X j := by
  classical
  exact if h : c.Rel j i then
    projectiveZeroLift f hd hL i ≫ eqToHom (congrArg L.X (c.prev_eq' h))
  else 0

/-- A map from a zero-differential complex of projectives to an acyclic complex is null-homotopic
for every complex shape.

Source: derived here. -/
def homotopyZero_of_projective_of_zeroDifferentials (f : K ⟶ L)
    [∀ i, Projective (K.X i)] (hd : HomologicalComplex.ZeroDifferential K) (hL : L.Acyclic) :
    Homotopy f 0 := by
  classical
  refine { hom := projectiveZeroComponent f hd hL, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [projectiveZeroComponent, dite_eq_right h]
  · intro i
    change f.f i = dNext i (projectiveZeroComponent f hd hL) +
      prevD i (projectiveZeroComponent f hd hL) + 0
    have hn : dNext i (projectiveZeroComponent f hd hL) = 0 := by
      change K.d i (c.next i) ≫ _ = 0
      rw [hd, zero_comp]
    rw [hn, zero_add, add_zero]
    by_cases hr : c.Rel (c.prev i) i
    · change f.f i =
        projectiveZeroComponent f hd hL i (c.prev i) ≫ L.d (c.prev i) i
      simpa only [projectiveZeroComponent, dite_eq_left hr, eqToHom_refl,
        Category.comp_id] using (projectiveZeroLift_comp f hd hL i).symm
    · rw [prevD_eq_zero _ i hr, ← projectiveZeroLift_comp f hd hL i,
        L.shape _ _ hr, comp_zero]

/-- A chain map into a zero-differential complex has components killed by the incoming differential.

Source: derived here. -/
lemma zeroTargetCocycle (f : K ⟶ L)
    (hd : HomologicalComplex.ZeroDifferential L) (i : ι) :
    K.d (c.prev i) i ≫ f.f i = 0 := by
  rw [← f.comm, hd, comp_zero]

/-- Injectivity extends each cocycle-valued component across the outgoing map of an acyclic source.

Source: derived here. -/
def injectiveZeroDesc (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : HomologicalComplex.ZeroDifferential L) (hK : K.Acyclic) (i : ι) :
    K.X (c.next i) ⟶ L.X i :=
  CategoryTheory.ShortComplex.Exact.descToInjective (S := K.sc i)
    (hK i) (f.f i) (zeroTargetCocycle f hd i)

/-- The outgoing differential followed by the injective descent is the given chain-map component.

Source: derived here. -/
lemma d_comp_injectiveZeroDesc (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : HomologicalComplex.ZeroDifferential L) (hK : K.Acyclic) (i : ι) :
    K.d i (c.next i) ≫ injectiveZeroDesc f hd hK i = f.f i :=
  CategoryTheory.ShortComplex.Exact.comp_descToInjective (S := K.sc i)
    (hK i) (f.f i) (zeroTargetCocycle f hd i)

/-- The injective descent supplies a homotopy component along an outgoing shape relation, and zero
otherwise.

Source: derived here. -/
def injectiveZeroComponent (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : HomologicalComplex.ZeroDifferential L) (hK : K.Acyclic) (i j : ι) : K.X i ⟶ L.X j := by
  classical
  exact if h : c.Rel j i then
    eqToHom (congrArg K.X (c.next_eq' h).symm) ≫ injectiveZeroDesc f hd hK j
  else 0

/-- A map from an acyclic complex to a zero-differential complex of injectives is null-homotopic for
every complex shape.

Source: derived here. -/
def homotopyZero_of_injective_of_zeroDifferentials (f : K ⟶ L)
    [∀ i, Injective (L.X i)] (hd : HomologicalComplex.ZeroDifferential L) (hK : K.Acyclic) :
    Homotopy f 0 := by
  classical
  refine { hom := injectiveZeroComponent f hd hK, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [injectiveZeroComponent, dite_eq_right h]
  · intro i
    change f.f i = dNext i (injectiveZeroComponent f hd hK) +
      prevD i (injectiveZeroComponent f hd hK) + 0
    have hp : prevD i (injectiveZeroComponent f hd hK) = 0 := by
      change _ ≫ L.d (c.prev i) i = 0
      rw [hd, comp_zero]
    rw [hp, add_zero, add_zero]
    by_cases hr : c.Rel i (c.next i)
    · change f.f i =
        K.d i (c.next i) ≫ injectiveZeroComponent f hd hK (c.next i) i
      simpa only [injectiveZeroComponent, dite_eq_left hr, eqToHom_refl,
        Category.id_comp] using (d_comp_injectiveZeroDesc f hd hK i).symm
    · rw [dNext_eq_zero _ i hr, ← d_comp_injectiveZeroDesc f hd hK i,
        K.shape _ _ hr, zero_comp]

end HomologicalComplex

namespace CochainComplex

open CategoryTheory HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A zero-differential integer cochain complex of projectives is K-projective.

Source: derived here. -/
lemma isKProjective_of_projective_of_zeroDifferentials (K : CochainComplex C ℤ)
    [∀ i, Projective (K.X i)] (hd : HomologicalComplex.ZeroDifferential K) : K.IsKProjective where
  nonempty_homotopy_zero {_L} f hL :=
    ⟨homotopyZero_of_projective_of_zeroDifferentials f hd hL⟩

/-- A zero-differential integer cochain complex of injectives is K-injective.

Source: derived here. -/
lemma isKInjective_of_injective_of_zeroDifferentials (L : CochainComplex C ℤ)
    [∀ i, Injective (L.X i)] (hd : HomologicalComplex.ZeroDifferential L) : L.IsKInjective where
  nonempty_homotopy_zero {_K} f hK :=
    ⟨homotopyZero_of_injective_of_zeroDifferentials f hd hK⟩

end CochainComplex
