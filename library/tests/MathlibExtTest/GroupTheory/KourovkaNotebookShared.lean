/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KourovkaNotebookShared

namespace KourovkaNotebookSharedTest

open MathlibExt.GroupTheory.KourovkaNotebookShared

/-- In a subsingleton group any two elements are conjugate, so it is conjugacy separable. -/
example (G : Type*) [Group G] [Subsingleton G] : IsConjugacySeparable G :=
  fun x y _ => by rw [Subsingleton.elim x y]

/-- The restricted wreath product contains the identity. -/
example (A B : Type*) [Group A] [Group B] : (1 : A ≀ᵣ B) ∈ restrictedWreath A B :=
  (restrictedWreath A B).one_mem

/-- An element whose function part has finite support lies in the restricted wreath product. -/
example (A B : Type*) [Group A] [Group B] (x : A ≀ᵣ B) (hx : {b : B | x.left b ≠ 1}.Finite) :
    x ∈ restrictedWreath A B :=
  Subgroup.subset_closure hx

/-- With no laws, the verbal subgroup is trivial. -/
example (G : Type) [Group G] : verbalSubgroup ∅ G = ⊥ := by
  simp [verbalSubgroup]

end KourovkaNotebookSharedTest
