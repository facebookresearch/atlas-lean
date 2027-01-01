/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyJointLikelihood
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the joint likelihood maximum

The empty alignment has likelihood one. On a tree with one edge and two states, a constant site
and a changing site together attain likelihood `1 / 8`.
-/

namespace DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyJointLikelihood

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

example {X : Type} (T : UnrootedPhyloTree X) (χ : Fin 0 → X → Bool) :
    IsGreatest (ncmLikelihoods T χ) 1 := by
  simpa [totalLength] using isGreatest_ncmLikelihoods (by decide) T χ

private def oneEdge : UnrootedPhyloTree (Fin 2) where
  V := Fin 2
  G := SimpleGraph.pathGraph 2
  isTree := SimpleGraph.isTree_pathGraph_add_one 1
  label := id
  label_injective := Function.injective_id
  degree_eq_one_iff v := by fin_cases v <;> simp <;> decide
  three_le_degree v hv := (hv ⟨v, rfl⟩).elim

-- With both endpoints labelled, the given character is the only possible extension.
private theorem oneEdge_length (χ : Fin 2 → Fin 2) :
    charLength oneEdge.G oneEdge.label χ = if χ 0 = χ 1 then 0 else 1 := by
  classical
  change charLength (SimpleGraph.pathGraph 2) id χ = _
  have hext (σ : Fin 2 → Fin 2) : IsExtension id χ σ ↔ σ = χ :=
    ⟨fun h => funext h, fun h => congrFun h⟩
  have hedge (F : Fintype (SimpleGraph.pathGraph 2).edgeSet) :
      @SimpleGraph.edgeFinset _ (SimpleGraph.pathGraph 2) F = {s(0, 1)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;> decide
  simp [charLength, hext]
  rw [changeNumber, @hedge, Finset.filter_singleton]
  by_cases h : χ 0 = χ 1 <;> simp [Changed, h]

example :
    let χ : Fin 2 → Fin 2 → Fin 2 := fun i => if i = 0 then fun _ => 0 else id
    IsGreatest (ncmLikelihoods oneEdge χ) (1 / 8) := by
  intro χ
  have hlen : totalLength oneEdge χ = 1 := by
    simp [totalLength, Fin.sum_univ_two, oneEdge_length, χ]
  convert isGreatest_ncmLikelihoods (by decide) oneEdge χ using 1
  norm_num [hlen]

end DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyJointLikelihood
