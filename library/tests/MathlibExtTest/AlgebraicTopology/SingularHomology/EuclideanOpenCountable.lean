/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanOpenCountable
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Topology.Instances.CantorSet
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! # Countability tests: an open complement, a closed subspace, and coefficient size -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology OpenHomology Set

namespace OpenCountabilityTest

-- An open set with infinitely many components, with a countable *non-finitely-generated*
-- coefficient group. A count of singular simplices would not even work for one interval.
example (n : ℕ) : Countable ↥(((singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℚ)).obj (TopCat.of (⋃ k : ℤ, Ioo (k : ℝ) (k + 1)))) :=
  countable_union (AddCommGrpCat.of ℚ) (fun k : ℤ => Ioo (k : ℝ) (k + 1))
    (fun _ => isOpen_Ioo) (fun _ => convex_Ioo ..) n

-- In degree zero a point retains its entire coefficient group. This prevents replacing
-- the countability condition on coefficients by an unrestricted one.
example : Uncountable ↥(((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
    (AddCommGrpCat.of ℝ)).obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) := by
  let : Uncountable ↥(AddCommGrpCat.of ℝ) := inferInstanceAs (Uncountable ℝ)
  exact (singularHomologyZeroIso_of_contractible _ (AddCommGrpCat.of ℝ) _).symm
    |>.addCommGroupIsoToAddEquiv.injective.uncountable

private def gen (X : TopCat.{0}) (i : ZerothHomotopy X) : ↥(singularHomologyℤ 0 X) :=
  ((X.singularHomology₀Iso (AddCommGrpCat.of ℤ)).inv)
    (Sigma.ι (fun _ : ZerothHomotopy X => AddCommGrpCat.of ℤ) i (1 : ℤ))

private lemma gen_injective (X : TopCat.{0}) : Function.Injective (gen X) := by
  classical
  intro i j h
  let Z := AddCommGrpCat.of ℤ
  let e := X.singularHomology₀Iso Z
  have eq := e.addCommGroupIsoToAddEquiv.symm.injective h
  let read : (∐ fun _ : ZerothHomotopy X => Z) ⟶ Z :=
    Sigma.desc fun l => if l = i then 𝟙 Z else 0
  by_contra ne
  have coord (k : ZerothHomotopy X) : Sigma.ι (fun _ : ZerothHomotopy X => Z) k ≫ read =
      if k = i then 𝟙 Z else 0 := Sigma.ι_comp_desc ..
  have ei := ConcreteCategory.congr_hom (coord i) (1 : ℤ)
  have ej := ConcreteCategory.congr_hom (coord j) (1 : ℤ)
  rw [ite_eq_left rfl] at ei; rw [ite_eq_right (Ne.symm ne)] at ej
  have bad := ei.symm.trans ((congrArg read eq).trans ej)
  exact one_ne_zero (show (1 : ℤ) = 0 from bad)

-- Countable homology of opens does not extend to all *closed*, even compact,
-- subspaces of the real line. Distinct Cantor components give distinct unit classes.
example : IsClosed cantorSet ∧ Uncountable ↥(singularHomologyℤ 0 (TopCat.of cantorSet)) := by
  refine ⟨isClosed_cantorSet, ?_⟩
  let X := TopCat.of (ℕ → Bool)
  let : Uncountable (ℕ → Bool) := by
    apply uncountable_iff_forall_not_surjective.mpr
    intro f onto
    obtain ⟨b,hb⟩ := Function.exists_fixed_point_of_surjective f onto Bool.not
    cases b <;> contradiction
  have : Uncountable (ZerothHomotopy X) :=
    (zerothHomotopyDiscreteEquiv (X := ℕ → Bool)).symm.injective.uncountable
  have : Uncountable ↥(((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).obj X) := (gen_injective X).uncountable
  let e := ((singularHomologyFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ)).mapIso
    (TopCat.isoOfHomeo (X := X) (Y := TopCat.of cantorSet) cantorSetHomeomorphNatToBool.symm)
  exact e.addCommGroupIsoToAddEquiv.injective.uncountable

-- Noninjective transition maps are allowed: every copy of ℤ dies at the next stage.
example : let F := Functor.ofSequence (X := fun _ => AddCommGrpCat.of ℤ) (fun _ => 0)
    Countable ↥(colimit F) ∧ ∀ n, colimit.ι F n = 0 := by
  intro F
  have : ∀ n, Countable (F.obj n) := fun _ => inferInstanceAs (Countable ℤ)
  refine ⟨AddCommGrpCat.countable_filteredColimit F, fun n => ?_⟩
  have h := colimit.w F (homOfLE (Nat.le_add_right n 1))
  rw [show F.map (homOfLE (Nat.le_add_right n 1)) = 0 from Functor.ofSequence_map_homOfLE_succ ..,
    zero_comp] at h
  exact h.symm

end OpenCountabilityTest
