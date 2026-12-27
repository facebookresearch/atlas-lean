/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.LinearAlgebra.SignVectors
import Mathlib.Tactic.FinCases

/-! # Sign vectors of subspaces: examples

* The line `ℝ ∙ (1, -1)` in `ℝ²` has the sign vector `(+, -)`, and the zero subspace has only the
  zero sign vector.
* For `S = ℝ ∙ (-1, 1)` and `T = ℝ ∙ (-1, 0)` (the example after Müller and Regensburger's
  Proposition 3.1): the sign vectors of `S` and of the orthogonal complement of `T` share only
  the zero sign vector; for every coordinatewise positive `c*` and every coordinatewise positive
  `c'`, at most one nonnegative point of `c' + S` lies in the set `c* ∘ exp(T⊥)`; the sign
  vectors of `S` and `T` differ; and `T` and its orthogonal complement share only the zero sign
  vector.
-/

open Submodule

namespace MathlibExtTest.SignVectors

example : (![1, -1] : Fin 2 → SignType) ∈ (ℝ ∙ (![1, -1] : Fin 2 → ℝ)).signVectors :=
  ⟨![1, -1], Submodule.mem_span_singleton_self _, by
    funext i
    fin_cases i <;> simp⟩

example : (⊥ : Submodule ℝ (Fin 2 → ℝ)).signVectors = {0} := by
  ext τ
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hu
    subst hu
    funext i
    simp
  · rintro rfl
    exact zero_mem_signVectors _

/-- The line `S = ℝ ∙ (-1, 1)`. -/
private noncomputable abbrev lineS : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ ![-1, 1]

/-- The line `T = ℝ ∙ (-1, 0)`. -/
private noncomputable abbrev lineT : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ ![-1, 0]

private theorem lineS_inter :
    lineS.signVectors ∩ (lineT.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨zero_mem_signVectors _, zero_mem_signVectors _⟩, ?_⟩
  rintro τ ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have hw0 : w 0 = 0 := by
    have := (Submodule.mem_orthogonalBilin.1 hw) ![-1, 0] (Submodule.mem_span_singleton_self _)
    simpa [dotProduct, Fin.sum_univ_two] using this
  have ha : SignType.sign (w 0) = SignType.sign (a * -1) := by
    simpa using congrFun hwu 0
  rw [hw0, sign_zero, eq_comm, sign_eq_zero_iff, mul_neg_one, neg_eq_zero] at ha
  subst ha
  funext i
  simp

/-- For every coordinatewise positive `c*` and every coordinatewise positive `c'`, at most one
nonnegative point of `c' + S` lies in the set `c* ∘ exp(T⊥)`. -/
example (cstar c' : Fin 2 → ℝ) (hcstar : ∀ i, 0 < cstar i) (hc' : ∀ i, 0 < c' i) :
    {c : Fin 2 → ℝ | (∀ i, 0 ≤ c i) ∧ c - c' ∈ lineS ∧
      ∃ v ∈ lineT.orthogonalBilin (dotProductBilin ℝ ℝ),
        c = fun i => cstar i * Real.exp (v i)}.Subsingleton :=
  (forall_subsingleton_iff_signVectors_inter_eq lineS lineT).2 lineS_inter cstar c' hcstar hc'

/-- The sign vectors of `S` and `T` differ. -/
example : lineS.signVectors ≠ lineT.signVectors := by
  -- `(-, +)` is a sign vector of `S` but not of `T`
  intro h
  have hmem : (![-1, 1] : Fin 2 → SignType) ∈ lineS.signVectors :=
    ⟨![-1, 1], Submodule.mem_span_singleton_self _, by
      funext i
      fin_cases i <;> simp⟩
  rw [h] at hmem
  obtain ⟨u, hu, hτ⟩ := hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have := congrFun hτ 1
  simp at this

/-- The line `T` and its orthogonal complement share only the zero sign vector. -/
example : lineT.signVectors ∩ (lineT.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors = {0} :=
  signVectors_inter_signVectors_orthogonalBilin lineT

end MathlibExtTest.SignVectors
