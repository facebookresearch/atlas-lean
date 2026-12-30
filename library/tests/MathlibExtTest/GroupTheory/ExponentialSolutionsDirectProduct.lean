/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentialSolutionsDirectProduct

open GroupKnapsack

variable {G : Type*} [instG : Group G]

-- The concatenation preserves both kinds of order and does not rename repeated variables.
example (a b : Fin 2 → G) :
    directProductExpression (G := fun _ : Fin 2 => G) (fun i => [(a i, true), (b i, false)]) =
      [(Pi.mulSingle 0 (a 0), true), (Pi.mulSingle 0 (b 0), false),
       (Pi.mulSingle 1 (a 1), true), (Pi.mulSingle 1 (b 1), false)] := rfl

-- An empty equation imposes no condition on the assignment but fixes the target.
example (t : G) (v : Bool → ℤ) : v ∈ intSolutions [] t ↔ 1 = t := by
  simp [intSolutions]

-- One negative exponent occurs twice in each coordinate; the other name is unused.
example (a b : Fin 2 → G) (v : Bool → ℤ) (hv : v true = -1) :
    v ∈ intSolutions (directProductExpression (G := fun _ : Fin 2 => G)
      (fun i => [(a i, true), (b i, true)])) (fun i => (a i)⁻¹ * (b i)⁻¹) := by
  rw [intSolutions_directProductExpression, Set.mem_iInter]
  intro i
  simp [intSolutions, hv]

-- The targets are separately attainable with exponents 0 and 1, but not simultaneously.
example (g : G) (hg : g ≠ 1) :
    intSolutions (directProductExpression (G := fun _ : Fin 2 => G) (fun _ => [(g, ())]))
      (fun i => if i = 0 then 1 else g) = ∅ := by
  rw [intSolutions_directProductExpression]
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  rw [Set.mem_iInter] at hv
  have h₀ : g ^ v () = 1 := by simpa [intSolutions] using hv 0
  have h₁ : g ^ v () = g := by simpa [intSolutions] using hv 1
  exact hg (h₁.symm.trans h₀)
