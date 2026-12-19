/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GreedyBirkhoff
import Mathlib.Tactic

/-! # Different legal choices can give different greedy trace lengths -/

open Matrix Finset MathlibExt.Combinatorics.GreedyBirkhoff

namespace MathlibExtTest.GreedyBirkhoff

private abbrev I := Fin 3
private noncomputable def A : Matrix I I ℝ := fun i j => if i = j then 1/2 else 1/4
private abbrev rot : Equiv.Perm I := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private abbrev id₃ : Equiv.Perm I := Equiv.refl I

private theorem stochastic : A ∈ doublyStochastic ℝ I := by
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold A; split <;> norm_num
  · fin_cases i <;> norm_num [A, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [A, Fin.sum_univ_three]

-- Check each selected minimum against the actual three entries of the evolving residual.
local macro "calcEntry" : tactic => `(tactic|
  norm_num [Matrix.sub_apply, Matrix.smul_apply, A, rot, id₃, Equiv.swap_apply_def,
    Equiv.toPEquiv_apply])

local macro "checkRound" : tactic => `(tactic|
  (refine Trace.step (by norm_num) ⟨?_, ?_⟩ ?_
   · first | (use 0; solve | calcEntry) | (use 1; solve | calcEntry) | (use 2; solve | calcEntry)
   · intro b hb; obtain ⟨i, hi⟩ := hb; rw [← hi]; fin_cases i <;> calcEntry))

local macro "checkEnd" : tactic => `(tactic|
  (convert (Trace.stop (ι := I)) using 1
   ext i j; fin_cases i <;> fin_cases j <;> calcEntry))

-- Removing the cyclic matchings first leaves a half-weight identity matrix.
example : Trace A [(1/4,rot), (1/4,rot.symm), (1/2,id₃)] := by
  checkRound; checkRound; checkRound; checkEnd

-- The very same matrix also permits four rounds removing quarter weights. Here the
-- common-denominator bound is attained. No normalization of the residual is used.
example : Trace A [(1/4,Equiv.swap 0 2), (1/4,Equiv.swap 0 1), (1/4,Equiv.swap 1 2),
    (1/4,id₃)] := by
  checkRound; checkRound; checkRound; checkRound; checkEnd

example {l} (tr : Trace A l) : l.length ≤ 4 := by
  apply (denominator_bound stochastic (by decide : 0 < 4) ?_ tr).1
  intro i j; by_cases h : i = j
  · exact ⟨2, by norm_num [A, h]⟩
  · exact ⟨1, by norm_num [A, h]⟩

-- A permutation matrix has only three positive entries; the support bound forces a
-- single round on any complete trace, even if no common denominator is supplied.
example {l} (tr : Trace (id₃.permMatrix ℝ) l) : l.length = 1 := by
  obtain ⟨bound, _, _, mass, _⟩ :=
    (bounded_greedy_decomposition (permMatrix_mem_doublyStochastic (σ := id₃))).2 _ tr
  have eq : (univ.filter (fun p : I × I => 0 < id₃.permMatrix ℝ p.1 p.2)) =
      (univ.filter fun p : I × I => p.1 = p.2) := by
    ext p; simp [id₃]; split <;> simp_all
  have card : (univ.filter fun p : I × I => p.1 = p.2).card = 3 := by decide
  rw [eq, card, Fintype.card_fin] at bound
  cases l with
  | nil => simp at mass
  | cons _ t => simp only [List.length_cons] at bound ⊢; omega

-- Continuation at common mass two, choosing the identity, whose three entries tie at the
-- minimum one, and the last of the tied rows.
private noncomputable def A₂ : Matrix I I ℝ := fun i j => if i = j then 1 else 1/2

example : ∃ l, Trace A₂ ((1, id₃) :: l) := by
  have row (i : I) : ∑ j, A₂ i j = 2 := by fin_cases i <;> norm_num [A₂, Fin.sum_univ_three]
  have col (j : I) : ∑ i, A₂ i j = 2 := by fin_cases j <;> norm_num [A₂, Fin.sum_univ_three]
  have h := (greedy_continuation A₂ (by norm_num : (0 : ℝ) < 2)
    (fun i j => by unfold A₂; split <;> norm_num) row col).2 id₃
    (fun i => by norm_num [A₂, id₃]) 2 (fun i => by norm_num [A₂, id₃])
  simpa [A₂, id₃] using h

end MathlibExtTest.GreedyBirkhoff
