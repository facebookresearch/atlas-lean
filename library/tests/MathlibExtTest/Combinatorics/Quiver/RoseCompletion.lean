/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Quiver.RoseCompletion

open Quiver Function
namespace RoseCompletionTest

-- A red half-edge between the two vertices and a blue loop at the first vertex.
private inductive Arrow : Bool → Bool → Type
  | red : Arrow false true
  | blue : Arrow false false

private local instance : Quiver Bool := ⟨Arrow⟩
private def lab : Bool ⥤q SingleObj Bool where
  obj _ := SingleObj.star _
  map := fun e ↦ match e with | .red => false | .blue => true

private lemma out (u : Bool) : Injective (lab.star u) := by
  rintro ⟨v, e⟩ ⟨w, f⟩ h
  cases e <;> cases f <;> first
    | rfl
    | exact Bool.noConfusion (congrArg (fun t : Star (SingleObj.star Bool) ↦ (t.2 : Bool)) h)

private lemma inc (v : Bool) : Injective (lab.costar v) := by
  rintro ⟨u, e⟩ ⟨w, f⟩ h
  cases e <;> cases f <;> rfl

-- Both missing transitions are forced: complete red to a transposition and blue to the identity.
example : ∃ σ : Bool → Equiv.Perm Bool, (SchreierGraph.labelling Bool σ).IsCovering ∧
    σ false false = true ∧ σ false true = false ∧ σ true false = false ∧ σ true true = true := by
  obtain ⟨σ, j, obj, _, comm, cov⟩ := RoseCompletion.complete lab out inc
  have act {a b : Bool} (e : a ⟶ b) : σ (lab.map e) a = b := by
    have eq : (j.map e).val = lab.map e := by
      change (j ⋙q SchreierGraph.labelling Bool σ).map e = lab.map e; rw [comm]
    have rule := congrArg SchreierGraph.toVertex (j.map e).property
    change σ (j.map e).val (j.obj a).toVertex = (j.obj b).toVertex at rule
    simpa only [obj, eq] using rule
  have red := act Arrow.red; have blue := act Arrow.blue
  change σ false false = true at red; change σ true false = false at blue
  refine ⟨σ, cov, red, ?_, blue, ?_⟩
  · cases h : σ false true
    · rfl
    · exact Bool.noConfusion ((σ false).injective (red.trans h.symm))
  · cases h : σ true true
    · exact Bool.noConfusion ((σ true).injective (blue.trans h.symm))
    · rfl

end RoseCompletionTest
