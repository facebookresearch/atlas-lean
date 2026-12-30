/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.KilledWalkAmplification

/-!
# One-vertex tests for gap amplification

A single loop with equality as its constraint is satisfiable. Replacing equality by disequality
makes every base labeling violate the loop. The same positive uniform constant must work for both
graphs, and also at the second power, whose 1024 strings include walks with no stop.
-/

namespace CSLibExtTest.KilledWalkAmplification

open DinurGraphPowering KilledWalkPowerWanted Matrix
open scoped BigOperators

/-- **One-loop test graph.** There is one vertex and one self-reversing port. The alphabet is
$\{0,1\}$, and its constraint is $x=y$ if the parameter is true, $x\ne y$ otherwise. -/
@[expose] public def loop (eqTest : Bool) : ConstraintGraph Unit 1 Bool where
  graph := ⟨id, fun _ ↦ rfl⟩
  constraint := fun _ x y ↦ if eqTest then x = y else x ≠ y
  constraint_reverse := by cases eqTest <;> simp [eq_comm]

private lemma spectrum (b : Bool) (x : Unit → ℝ) (hx : ∑ v, x v = 0) :
    x ⬝ᵥ ((loop b).graph.adjMatrix *ᵥ x) ≤ 0 * (x ⬝ᵥ x) := by
  have hz : x = 0 := funext fun u ↦ by cases u; simpa using hx
  simp [hz]

private lemma base_gap : (⨅ f : Unit → Bool, (uniformProb
    (fun e : Unit × Fin 1 ↦ ¬ (loop false).constraint e (f e.1) (f ((loop false).graph.rot e).1)) :
      ℝ)) = 1 := by
  delta loop
  simp [uniformProb]

/-- **Positive and zero gap fixtures.** The first power of the equality loop is satisfiable,
whereas the first power of the disequality loop is not. For the latter, a common $c>0$ bounds
both powered violation minima from below at $t=1,2$, and its second power has $2^{10}=1024$ darts.
These conclusions instantiate the general theorem on the two loop constraints. -/
public theorem oneLoopPowers : ∃ γ : ℝ, 0 < γ ∧
    (∃ c : Coordinates (loop true) 1, ∃ F : Unit → Alphabet Bool 1 1, ∀ e : PowerEdge Unit 1 1,
      powerConstraint (loop true) c e (F e.1) (F (powerHead (loop true) e))) ∧
    (∃ c : Coordinates (loop false) 1,
      (¬ ∃ F : Unit → Alphabet Bool 1 1, ∀ e : PowerEdge Unit 1 1,
        powerConstraint (loop false) c e (F e.1) (F (powerHead (loop false) e))) ∧
      γ ≤ (loop false).killedWalkUnsat c) ∧
    (∃ c : Coordinates (loop false) 2, γ ≤ (loop false).killedWalkUnsat c) ∧
    Fintype.card (PowerEdge Unit 1 2) = 1024 := by
  obtain ⟨γ, hγ, hall⟩ := ConstraintGraph.killedWalk_gap_amplification 1 2 0 (by norm_num)
  have applyLoop (b : Bool) := hall Unit Bool (by decide) (loop b) (fun _ ↦ ⟨0, rfl⟩) (spectrum b)
  obtain ⟨⟨c₁⟩, _, h₁⟩ := applyLoop true 1 (by decide)
  obtain ⟨⟨c₂⟩, _, h₂⟩ := applyLoop false 1 (by decide)
  obtain ⟨⟨c₃⟩, hcard, h₃⟩ := applyLoop false 2 (by decide)
  refine ⟨γ, hγ, ⟨c₁, ((h₁ c₁).1).2 ⟨fun _ ↦ false, fun _ ↦ rfl⟩⟩, ⟨c₂, ?_, ?_⟩, ⟨c₃, ?_⟩, ?_⟩
  · intro hs
    obtain ⟨f, hf⟩ := (h₂ c₂).1.mp hs
    exact hf ((), 0) rfl
  · simpa only [base_gap, Nat.cast_one, div_one, min_self, mul_one] using (h₂ c₂).2
  · have hg := (h₃ c₃).2
    norm_num [base_gap] at hg
    linarith only [hg]
  · exact hcard.trans (by norm_num)

end CSLibExtTest.KilledWalkAmplification
