/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TripleOverlapReflectionAudit
import Mathlib.Tactic

open InformationTheory

-- With contamination probability d=5/8 and odds (1,1/2,1), the first two audits miss the reflection
-- but the third detects it.
example : let d : ℝ := 5/8; let p := (![1,1/2,1] : Fin 3 → ℝ)
    let J := fun x y z : ℝ => let a := x+y+z; let b := x*y+y*z+z*x
      1-(1-d)*((a+b)/(d+a+b+x*y*z))
    let B := fun i j k => J (p i) (p j) (p k)=J (d/p i) (d/p j) (d/p k)
    B 0 1 2 ∧ B 0 0 1 ∧ ¬B 0 1 1 := by
  intro d p J B
  have h := (triple_overlap_reflection_audit d (by constructor <;> norm_num [d])).2 p
    (fun i => by fin_cases i <;> norm_num [p])
  have a : B 0 1 2 := by norm_num [B,J,p,d]
  have b : B 0 0 1 := by norm_num [B,J,p,d]
  refine ⟨a,b,?_⟩; intro c; have eq := h.mp ⟨a,b,c⟩ 0; norm_num [p,d] at eq
