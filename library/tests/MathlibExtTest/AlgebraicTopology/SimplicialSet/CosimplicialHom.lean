/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.CosimplicialHom

/-!
# Tests for simplicial sets of maps out of a cosimplicial object

Check the simplices, the faces and the Yoneda bijection. For a constant cosimplicial set, with the
bijections as weak equivalences and all maps as fibrations, the hypotheses of the Kan fibration
theorem hold: constant simplicial sets are Kan complexes and maps between them Kan fibrations.
-/

open CategoryTheory Limits SSet
open scoped Simplicial

universe v u

section

variable {C : Type u} [Category.{v} C] (R : SimplexCategory ⥤ C) {E E' : C}

example (n : ℕ) : ((cosimplicialHom R).obj E) _⦋n⦌ = (R.obj ⦋n⦌ ⟶ E) := rfl

example {n : ℕ} (i : Fin (n + 2)) (x : R.obj ⦋n + 1⦌ ⟶ E) :
    ((cosimplicialHom R).obj E).δ i x = R.map (SimplexCategory.δ i) ≫ x := rfl

example {n : ℕ} (x : R.obj ⦋n⦌ ⟶ E) (p : E ⟶ E') :
    cosimplicialHomEquiv (cosimplicialHomEquiv.symm x ≫ (cosimplicialHom R).map p) = x ≫ p := by
  rw [cosimplicialHomEquiv_comp, Equiv.apply_symm_apply]

end

section

variable (X : Type)

private abbrev constant : SimplexCategory ⥤ Type := (Functor.const SimplexCategory).obj X

private instance : (MorphismProperty.isomorphisms Type).HasFactorization ⊤ where
  nonempty_mapFactorizationData f :=
    ⟨⟨_, 𝟙 _, f, Category.id_comp f, MorphismProperty.isomorphisms.infer_property _, trivial⟩⟩

private theorem pullbacks {E E' B : Type} (p : E ⟶ E') (g : B ⟶ E')
    (_ : (⊤ : MorphismProperty Type) p) :
    ∃ (Q : Type) (fst : Q ⟶ E) (snd : Q ⟶ B),
      IsPullback fst snd p g ∧ (⊤ : MorphismProperty Type) snd :=
  ⟨_, _, _, IsPullback.of_hasPullback p g, trivial⟩

private theorem lifts {E E' : Type} (p : E ⟶ E') (_ : (⊤ : MorphismProperty Type) p)
    (hp : MorphismProperty.isomorphisms Type p) (n : ℕ) :
    HasLiftingProperty (boundary n).ι ((cosimplicialHom (constant X)).map p) := by
  have : IsIso p := hp
  infer_instance

private theorem vertices {n : SimplexCategory} (v : ⦋0⦌ ⟶ n) :
    MorphismProperty.isomorphisms Type ((constant X).map v) :=
  MorphismProperty.isomorphisms.infer_property (𝟙 X)

example (E : Type) : KanComplex ((cosimplicialHom (constant X)).obj E) :=
  kanComplex_cosimplicialHom_obj (W := .isomorphisms Type) (F := ⊤) pullbacks (lifts X)
    (vertices X) Types.isTerminalPUnit (Types.isTerminalPUnit.from E) trivial

open modelCategoryQuillen in
example {E E' : Type} (p : E ⟶ E') :
    HomotopicalAlgebra.Fibration ((cosimplicialHom (constant X)).map p) :=
  fibration_cosimplicialHom_map (W := .isomorphisms Type) (F := ⊤) pullbacks (lifts X)
    (vertices X) p trivial

end
