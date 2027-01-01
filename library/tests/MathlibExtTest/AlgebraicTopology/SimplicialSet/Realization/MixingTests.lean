/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Mixing

/-!
# Tests for maps with natural homotopies between simplices over the same simplex

The simplicial set of all sequences of elements of a nonempty type, multiplied by a simplicial set
`X`, projects to `X` by a map which realizes to a homotopy equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

universe u

/-- The simplicial set of all sequences of elements of a type. -/
def sequences (S : Type u) : SSet.{u} where
  obj k := Fin (k.unop.len + 1) → S
  map θ := ↾fun f i => f (θ.unop i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Multiplying by the simplicial set of sequences of elements of a nonempty type does not change
the homotopy type of the realization. -/
theorem realizationEquiv_fst_sequences (X : SSet.{u}) (S : Type u) [Nonempty S] :
    RealizationEquiv (fst X (sequences S)) :=
  realizationEquiv_of_mixing (fst X (sequences S))
    (fun τ => ⟨(τ, fun _ => Classical.arbitrary S), rfl⟩)
    (fun z z' _ χ => (z.1, fun i => if χ i = 0 then z.2 i else z'.2 i))
    (fun _ _ _ _ => rfl)
    (fun z _ _ _ h => Prod.ext rfl (funext fun i => ite_eq_left (h i)))
    (fun _ _ h' _ h => Prod.ext h' (funext fun i => ite_eq_right (by rw [h i]; decide)))
    fun _ _ _ _ _ _ => rfl

/-- Let `f`, `g` and `h` be composable maps such that `f ≫ g` and `g ≫ h` realize to homotopy
equivalences. Then `h` realizes to a homotopy equivalence. -/
example {W X Y Z : SSet.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (hfg : RealizationEquiv (f ≫ g)) (hgh : RealizationEquiv (g ≫ h)) : RealizationEquiv h :=
  (hfg.of_two_of_six hgh).of_comp_left hgh
