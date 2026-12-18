/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Computability.RE
import CSLibExt.Computability.Decidability.TuringReducible
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory PolynomialEncoding.StreamScan

private def scanOnes (q b : Bool) : Bool × List Bool := (q && b, [])

private theorem scanOnes_spec (x : List Bool) (q : Bool) :
    scan scanOnes (fun b => [b]) q x = [q && x.all id] := by
  induction x generalizing q with
  | nil => simp [scan]
  | cons b x ih => simp [scan, scanOnes, ih, Bool.and_assoc]

private theorem polyUnaryCheck : IsPolyTime fun z : List Bool × List Bool =>
    z.2.headD false && z.1.all id := by
  have h := (polyScan scanOnes (fun b => [b]) true).map_fst.comp (isPolyTime_heads Bool.and)
  simpa [Function.comp_def, scanOnes_spec] using h

/-- **Unary languages belong to $\mathsf{P}/\mathrm{poly}$.** Every language of binary strings
whose members consist entirely of ones is decidable in polynomial time with polynomial advice.
The unary restriction permits the empty string at length zero.

Source: S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
§6.1, Example 6.4, p. 103. -/
theorem mem_ppoly_of_unary (L : DecisionProblem)
    (hu : ∀ x, L x = true → x = List.replicate x.length true) : L ∈ PPoly := by
  refine ⟨1, fun n => [L (List.replicate n true)], by simp, _, polyUnaryCheck, ?_⟩
  intro x
  simp only [List.headD_cons, Bool.and_eq_true, List.all_eq_true, id_eq]
  constructor
  · intro hx
    have he := hu x hx
    exact ⟨he ▸ hx, (List.eq_replicate_iff.mp he).2⟩
  · rintro ⟨hx, ha⟩
    have he : x = List.replicate x.length true := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
    exact he ▸ hx

/-- **An undecidable unary language in $\mathsf{P}/\mathrm{poly}$.** Some language of strings of
ones is decidable in polynomial time with polynomial advice but has no computable membership
predicate.

Source: S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
§6.1, Example 6.4, p. 103. -/
theorem exists_undecidable_unary_mem_ppoly :
    ∃ L : DecisionProblem, (∀ x, L x = true → x = List.replicate x.length true) ∧
      L ∈ PPoly ∧ ¬ComputablePred (fun x => L x = true) := by
  classical
  let L (x : List Bool) :=
    decide (x = List.replicate x.length true ∧ Decidability.haltingSet x.length)
  have hu (x : List Bool) (h : L x = true) := (of_decide_eq_true h).1
  refine ⟨L, hu, mem_ppoly_of_unary L hu, fun h => Decidability.not_computablePred_haltingSet ?_⟩
  have ones : Primrec fun n : ℕ => List.replicate n true := by
    simpa using Primrec.list_map Primrec.list_range (Primrec₂.const true)
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, h.decide.comp ones.to_comp, ?_⟩
  funext n
  simp [L]

end Cslib.Complexity.Classes
