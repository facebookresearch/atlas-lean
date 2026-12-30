/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.KineticsKernel

/-! Tests for the kinetics kernel, including a singleton class and a one-way edge. -/

namespace DomainsTest.Biology.Dynamics.KineticsKernel

open MathlibExt.Biology.Dynamics.ComplexBalanced ReactionNetwork

-- An identity change of coordinates intertwines a flow with itself.
example {S : Type*} (Φ : (S → ℝ) → ℝ → S → ℝ) : LinearlyConjugateFlows Φ Φ := by
  exact ⟨LinearMap.id, Set.bijOn_id _, fun _ _ _ => rfl⟩

-- The third reaction keeps an otherwise unused complex in the graph.
private def balancedPairWithLoop : ReactionNetwork Unit (Fin 3) where
  src r _ := r.val
  prod r _ := ![1, 0, 2] r

example (k : Fin 3 → ℝ) (hk : ∀ r, 0 < k r) :
    ∃ v : LinearMap.ker (balancedPairWithLoop.kineticsMap k),
      0 < v.val ⟨_, src_mem_complexes 2⟩ ∧ v.val ⟨_, src_mem_complexes 0⟩ = 0 := by
  have hwr : balancedPairWithLoop.IsWeaklyReversible := by
    apply isWeaklyReversible_of_reversible
    intro r
    fin_cases r
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  obtain ⟨b, hb⟩ := (isWeaklyReversible_iff_exists_kineticsBasis hk).mp hwr
  let C := balancedPairWithLoop.linkageClassOf 2
  refine ⟨b C, (hb C _).1 rfl, (hb C _).2 fun h => ?_⟩
  have hreach := SimpleGraph.ConnectedComponent.eq.mp h
  have hp : ∀ y z, balancedPairWithLoop.Reacts y z → (y () = 2 ↔ z () = 2) := by
    rintro _ _ ⟨r, rfl, rfl⟩
    fin_cases r <;> decide
  have := (reachable_imp_iff_of_reacts (fun y => y () = 2) hp hreach).mpr rfl
  exact Nat.zero_ne_add_one 1 this

private def oneWayKinetics : ReactionNetwork Unit Unit where
  src _ _ := 0
  prod _ _ := 1

-- The product receives, rather than loses, the rate times the source coordinate.
example (x : oneWayKinetics.complexes → ℝ) :
    oneWayKinetics.kineticsMap (fun _ => 2) x ⟨_, prod_mem_complexes ()⟩ =
      2 * x ⟨_, src_mem_complexes ()⟩ := by
  rw [kineticsMap_apply]
  have h : oneWayKinetics.src () ≠ oneWayKinetics.prod () :=
    fun e => Nat.zero_ne_one (congrFun e ())
  simp [h]

-- The single linkage class cannot support an everywhere positive kernel basis vector.
example : ¬ ∃ b : Module.Basis oneWayKinetics.linkageGraph.ConnectedComponent ℝ
    (LinearMap.ker (oneWayKinetics.kineticsMap (fun _ => 1))),
    ∀ C c, (c ∈ C.supp → 0 < (b C).val c) ∧ (c ∉ C.supp → (b C).val c = 0) := by
  intro h
  have hwr : oneWayKinetics.IsWeaklyReversible :=
    (isWeaklyReversible_iff_exists_kineticsBasis (fun _ => one_pos)).mpr h
  exact Nat.one_ne_zero (oneWayKinetics.prop_of_reaches (p := fun y => y () = 0)
    (hwr ()) (fun _ _ => rfl) rfl)

example {S : Type*} (N : ReactionNetwork S Empty) :
    Nonempty (Module.Basis N.linkageGraph.ConnectedComponent ℝ
      (LinearMap.ker (N.kineticsMap (fun _ => 1)))) := by
  obtain ⟨b, _⟩ := (isWeaklyReversible_iff_exists_kineticsBasis (N := N)
    (fun _ => one_pos)).mp isWeaklyReversible_of_isEmpty
  exact ⟨b⟩

#print axioms LinearlyConjugateFlows
#print axioms deficiency_le_iff_numLinkageClasses_ge
#print axioms kineticsMap
#print axioms kineticsMap_apply
#print axioms isWeaklyReversible_iff_exists_kineticsBasis

end DomainsTest.Biology.Dynamics.KineticsKernel
