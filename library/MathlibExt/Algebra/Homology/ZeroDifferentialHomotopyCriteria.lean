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

/-!
# Native null-homotopies for zero-differential complexes

In any complex shape, actual degreewise projectivity lifts a map from a
zero-differential complex across the native exact source maps of an
acyclic target. Actual degreewise injectivity gives the dual descent.
Missing neighbours contribute zero. Native K-projective and K-injective
classes are asserted only for their cochain-complex domain over integers;
neither criterion needs a boundedness hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

private lemma zeroSourceCycle (f : K ⟶ L)
    (hd : ∀ i j, K.d i j = 0) (i : ι) :
    f.f i ≫ L.d i (c.next i) = 0 := by
  rw [f.comm, hd, zero_comp]

private def projectiveZeroLift (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : ∀ i j, K.d i j = 0) (hL : L.Acyclic) (i : ι) :
    K.X i ⟶ L.X (c.prev i) :=
  CategoryTheory.ShortComplex.Exact.liftFromProjective (S := L.sc i)
    (hL i) (f.f i) (zeroSourceCycle f hd i)

private lemma projectiveZeroLift_comp (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : ∀ i j, K.d i j = 0) (hL : L.Acyclic) (i : ι) :
    projectiveZeroLift f hd hL i ≫ L.d (c.prev i) i = f.f i :=
  CategoryTheory.ShortComplex.Exact.liftFromProjective_comp (S := L.sc i)
    (hL i) (f.f i) (zeroSourceCycle f hd i)

private def projectiveZeroComponent (f : K ⟶ L) [∀ i, Projective (K.X i)]
    (hd : ∀ i j, K.d i j = 0) (hL : L.Acyclic) (i j : ι) : K.X i ⟶ L.X j := by
  classical
  exact if h : c.Rel j i then
    projectiveZeroLift f hd hL i ≫ eqToHom (congrArg L.X (c.prev_eq' h))
  else 0

/-- Actual projective terms and zero source differentials give a native
null-homotopy to any acyclic target, for every complex shape. Each incoming
component is the native projective lift; an absent incoming neighbour forces
the original map component to vanish by exactness. -/
def homotopyZero_of_projective_of_zeroDifferentials (f : K ⟶ L)
    [∀ i, Projective (K.X i)] (hd : ∀ i j, K.d i j = 0) (hL : L.Acyclic) :
    Homotopy f 0 := by
  classical
  refine { hom := projectiveZeroComponent f hd hL, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [projectiveZeroComponent, dif_neg h]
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
      simpa only [projectiveZeroComponent, dif_pos hr, eqToHom_refl,
        Category.comp_id] using (projectiveZeroLift_comp f hd hL i).symm
    · rw [prevD_eq_zero _ i hr, ← projectiveZeroLift_comp f hd hL i,
        L.shape _ _ hr, comp_zero]

private lemma zeroTargetCocycle (f : K ⟶ L)
    (hd : ∀ i j, L.d i j = 0) (i : ι) :
    K.d (c.prev i) i ≫ f.f i = 0 := by
  rw [← f.comm, hd, comp_zero]

private def injectiveZeroDesc (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : ∀ i j, L.d i j = 0) (hK : K.Acyclic) (i : ι) :
    K.X (c.next i) ⟶ L.X i :=
  CategoryTheory.ShortComplex.Exact.descToInjective (S := K.sc i)
    (hK i) (f.f i) (zeroTargetCocycle f hd i)

private lemma d_comp_injectiveZeroDesc (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : ∀ i j, L.d i j = 0) (hK : K.Acyclic) (i : ι) :
    K.d i (c.next i) ≫ injectiveZeroDesc f hd hK i = f.f i :=
  CategoryTheory.ShortComplex.Exact.comp_descToInjective (S := K.sc i)
    (hK i) (f.f i) (zeroTargetCocycle f hd i)

private def injectiveZeroComponent (f : K ⟶ L) [∀ i, Injective (L.X i)]
    (hd : ∀ i j, L.d i j = 0) (hK : K.Acyclic) (i j : ι) : K.X i ⟶ L.X j := by
  classical
  exact if h : c.Rel j i then
    eqToHom (congrArg K.X (c.next_eq' h).symm) ≫ injectiveZeroDesc f hd hK j
  else 0

/-- Actual injective terms and zero target differentials give a native
null-homotopy from any acyclic source, for every complex shape. Each outgoing
component is the native injective descent; a missing outgoing neighbour forces
the original map component to vanish by exactness. -/
def homotopyZero_of_injective_of_zeroDifferentials (f : K ⟶ L)
    [∀ i, Injective (L.X i)] (hd : ∀ i j, L.d i j = 0) (hK : K.Acyclic) :
    Homotopy f 0 := by
  classical
  refine { hom := injectiveZeroComponent f hd hK, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [injectiveZeroComponent, dif_neg h]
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
      simpa only [injectiveZeroComponent, dif_pos hr, eqToHom_refl,
        Category.id_comp] using (d_comp_injectiveZeroDesc f hd hK i).symm
    · rw [dNext_eq_zero _ i hr, ← d_comp_injectiveZeroDesc f hd hK i,
        K.shape _ _ hr, zero_comp]

end HomologicalComplex

namespace CochainComplex

open CategoryTheory HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A zero-differential cochain complex with actual projective terms is
natively K-projective, with no boundedness input. The defining homotopies are
the all-shape projective lifts constructed above. -/
lemma isKProjective_of_projective_of_zeroDifferentials (K : CochainComplex C ℤ)
    [∀ i, Projective (K.X i)] (hd : ∀ i j, K.d i j = 0) : K.IsKProjective where
  nonempty_homotopy_zero {L} f hL :=
    ⟨homotopyZero_of_projective_of_zeroDifferentials f hd hL⟩

/-- A zero-differential cochain complex with actual injective terms is
natively K-injective, with no boundedness input. The defining homotopies are
the all-shape injective descents constructed above. -/
lemma isKInjective_of_injective_of_zeroDifferentials (L : CochainComplex C ℤ)
    [∀ i, Injective (L.X i)] (hd : ∀ i j, L.d i j = 0) : L.IsKInjective where
  nonempty_homotopy_zero {K} f hK :=
    ⟨homotopyZero_of_injective_of_zeroDifferentials f hd hK⟩

end CochainComplex
