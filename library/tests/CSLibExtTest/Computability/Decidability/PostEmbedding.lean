/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.PostEmbedding

/-! Examples and checks for `CSLibExt.Computability.Decidability.PostEmbedding`. -/

namespace CSLibExtTest.Computability.Decidability.PostEmbedding

open Cslib.Decidability.Post

/-- The morphism that keeps each letter. -/
private def keep (a : Bool) : List Bool := [a]

/-- The morphism that doubles each letter. -/
private def double (a : Bool) : List Bool := [a, a]

/-- The language with the single word `true`. -/
private def single : Language Bool := {[true]}

/-- Keeping letters embeds into doubling them, so `[true]` solves `(keep, double, {[true]})`. -/
example : PEP keep double single :=
  (pep_iff _ _ _).mpr ⟨[true], (isPEPSolution_iff _ _ _ _).mpr ⟨rfl, by decide⟩⟩

/-- Doubling does not embed into keeping: `[true]` does not solve `(double, keep, {[true]})`. -/
example : ¬ IsPEPSolution double keep single [true] := by
  rw [isPEPSolution_iff]
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- `[true]` is a direct and codirect solution of `(keep, double, {[true]})`: each factor of each
of its two factorizations embeds. -/
example : PEPCoDir keep double single := by
  refine (pepCoDir_iff _ _ _).mpr
    ⟨[true], (isCoDirSolution_iff _ _ _ _).mpr ⟨rfl, fun τ τ' h => ?_⟩⟩
  rcases τ with _ | ⟨a, τ⟩
  · simp only [List.nil_append] at h
    subst h
    exact ⟨by decide, by decide⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hτ : τ = [] := (List.append_eq_nil_iff.mp h.symm).1
    have hτ' : τ' = [] := (List.append_eq_nil_iff.mp h.symm).2
    subst hτ hτ'
    exact ⟨by decide, by decide⟩

/-- With the empty language as `R'`, partial directness is the plain problem. -/
example (σ : List Bool) :
    IsPartialDirSolution keep double single 0 σ ↔ IsPEPSolution keep double single σ :=
  isPartialDirSolution_iff_isPEPSolution (fun τ => Language.notMem_zero τ) σ

/-- The empty language is Presburger-definable, with the empty semilinear set. -/
example : IsPresburgerDefinable (0 : Language Bool) := by
  rw [isPresburgerDefinable_iff]
  refine ⟨∅, ⟨∅, by simp, by simp⟩, fun w => ?_⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  exact Language.notMem_zero w

end CSLibExtTest.Computability.Decidability.PostEmbedding
