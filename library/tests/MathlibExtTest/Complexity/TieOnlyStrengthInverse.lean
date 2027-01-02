/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TieOnlyStrengthInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : Fin 4 → ℝ) (s : ℝ) (pq : ∀ i,0<q i) (ps : 0<s) (base : q 0=1)
    (order : q 0<q 2) :
    let T := fun i j => s/(s+(q i/q j+q j/q i))
    (∀ i,i≠0 → T 0 i=(![0,4/9,8/25,4/9] : Fin 4 → ℝ) i) →
      (∀ i,i≠2 → T 2 i=(![8/25,4/9,0,16/81] : Fin 4 → ℝ) i) →
        s=2 ∧ q=![1,2,4,1/2] := by
  intro T l r; let p : Fin 4 → ℝ := ![1,2,4,1/2]
  have h := tie_only_strength_inverse p q 2 s (by intro i; fin_cases i <;> norm_num [p]) pq
    (by norm_num) ps 0 1 2 (by decide) (by decide) (by norm_num [p]) order
  have left (i : Fin 4) (ne : i≠0) : 2/(2+(p 0/p i+p i/p 0))=T 0 i := by
    rw [l i ne]; fin_cases i <;> first | exact False.elim (ne rfl) | norm_num [p]
  have right (i : Fin 4) (ne : i≠2) : 2/(2+(p 2/p i+p i/p 2))=T 2 i := by
    rw [r i ne]; fin_cases i <;> first | exact False.elim (ne rfl) | norm_num [p]
  obtain ⟨t,k,_,scale⟩ := h.mp ⟨left,right⟩
  have anchor : 1=k := by simpa [p,base] using scale 0
  exact ⟨t.symm,funext fun i => by rw [scale i,←anchor,one_mul]⟩
