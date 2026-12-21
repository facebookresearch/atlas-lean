/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ToricDynamicalSystems

/-!
# A Cayley toric ideal of height one

Three mutually linked complexes with one species and exponents zero, one, and two have
stoichiometric rank one and a single connected component.
-/

namespace WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted

open MassActionGraph MathlibExt.RingTheory.ToricIdeal

private def threeComplexes : MassActionGraph (Fin 3) Unit where
  E := {e | e.1 ≠ e.2}
  irrefl := fun _ h => h rfl
  Y := fun i _ => i.val

private theorem threeComplexes_strong : threeComplexes.ComponentsStronglyConnected := by
  intro i j _
  by_cases h : i = j
  · subst j
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

private theorem threeComplexes_deficiency : threeComplexes.deficiency = 1 := by
  let S := Submodule.span ℚ
    ((fun e : Fin 3 × Fin 3 => fun s => (threeComplexes.Y e.2 s : ℚ) -
      threeComplexes.Y e.1 s) '' threeComplexes.E)
  have hone : (1 : Unit → ℚ) ∈ S := by
    apply Submodule.subset_span
    refine ⟨(0, 1), ?_, ?_⟩
    · change (0 : Fin 3) ≠ 1
      decide
    · funext s
      norm_num [threeComplexes]
  have hS : S = ⊤ := by
    refine eq_top_iff.mpr (fun f _ => ?_)
    have hf : f = f () • (1 : Unit → ℚ) := by
      funext ⟨⟩
      simp
    rw [hf]
    exact Submodule.smul_mem S _ hone
  have hr : Module.finrank ℚ S = 1 := by
    rw [hS, finrank_top, Module.finrank_pi]
    decide
  have hlinked (i j : Fin 3) : threeComplexes.Linked i j := by
    by_cases h : i = j
    · subst j
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl h⟩
  let _ : Unique threeComplexes.undirected.ConnectedComponent :=
    { default := threeComplexes.undirected.connectedComponentMk 0
      uniq := fun c => Quot.inductionOn c fun i =>
        SimpleGraph.ConnectedComponent.sound (hlinked i 0) }
  change (3 : ℤ) - (Module.finrank ℚ S : ℤ) -
    (Nat.card threeComplexes.undirected.ConnectedComponent : ℤ) = 1
  rw [hr, Nat.card_unique]
  decide

example : (toricIdeal ℚ threeComplexes.cayley).height = 1 := by
  simpa [threeComplexes_deficiency] using
    (height_toricIdeal_cayley threeComplexes threeComplexes_strong).1

example : 0 ≤ threeComplexes.deficiency :=
  (height_toricIdeal_cayley threeComplexes threeComplexes_strong).2

end WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted
