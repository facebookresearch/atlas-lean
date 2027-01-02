/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingUnitHardness
import CSLibExt.Computability.Complexity.Consequences
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for hardness of restricted matching with labels of length one

The theorem is applied in contrapositive form, its condition on the answers is met by some map
when the running time is ignored, and instances of the kind that the reduction builds (the label
`0` at every vertex, the query `0 1 ⋯ (n - 1)`) are accepted and rejected as expected.
-/

namespace DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingUnitHardness

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

-- If `P ≠ NP`, every polynomial-time map fails to return a compatible path on some compatible
-- instance with labels of length one.
example (h : Cslib.Complexity.P ≠ Cslib.Complexity.NP) (A : CompatibilityInstance ℕ → List ℕ)
    (hA : IsPolyTime A) : ∃ i, HasUnitLabels i ∧ IsCompatibleInstance i ∧
      ∀ p : List (Fin i.1), A i = p.map Fin.val →
        ¬ IsCompatible (instanceGraph i) (instanceLabel i) i.2.2.2 p := by
  by_contra! hc
  refine h (Set.Subset.antisymm Cslib.Complexity.P_subset_NP
    (np_subset_p_of_unitRestrictedMatchingAlgorithm A hA fun i hu hi => ?_))
  obtain ⟨p, hp, hq⟩ := hc i hu hi
  exact ⟨p, hp, isCompatible_iff_exists_isRestrictedApproxMatching.1 hq⟩

-- The condition on the answers is satisfiable: only the running time is at stake.
example : ∃ A : CompatibilityInstance ℕ → List ℕ, ∀ i, HasUnitLabels i → IsCompatibleInstance i →
    ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
      ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k := by
  classical
  exact ⟨fun i => if h : IsCompatibleInstance i then h.2.choose.map Fin.val else [],
    fun i _ hi => ⟨hi.2.choose, by simp [hi],
      isCompatible_iff_exists_isRestrictedApproxMatching.1 hi.2.choose_spec⟩⟩

/-- Two vertices labeled `0`, the arcs `es`, and the query `0 1`. -/
private def twoVertices (es : List (ℕ × ℕ)) : CompatibilityInstance ℕ :=
  (2, es, [[0], [0]], [0, 1])

private theorem length_label (es : List (ℕ × ℕ)) (v : Fin 2) :
    (instanceLabel (twoVertices es) v).length = 1 := by
  fin_cases v <;> rfl

-- With the arc `1 → 0`, the path `1, 0` spells the query after one edit, of the label of `0`.
example : HasUnitLabels (twoVertices [(1, 0)]) ∧
    IsRestrictedApproxMatching (instanceGraph (twoVertices [(1, 0)]))
      (instanceLabel (twoVertices [(1, 0)])) [0, 1] ([1, 0] : List (Fin 2)) 1 := by
  refine ⟨by simp [HasUnitLabels, twoVertices],
    by simp [IsPath, instanceGraph, twoVertices], ![[1], [0]], fun v => ?_, rfl, rfl⟩
  exact Eq.trans (by fin_cases v <;> rfl) (length_label _ v).symm

-- With only loops, no path visits both vertices, so no edit of the labels spells the query.
example : ¬ IsCompatibleInstance (twoVertices [(0, 0), (1, 1)]) := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp, hd, hl⟩ :=
    (hasCompatiblePath_iff_exists_nodup_of_length_one (length_label _) (by decide)).1 h
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have hab : (a.val, b.val) ∈ [(0, 0), (1, 1)] := List.isChain_pair.1 hp
  have hne : a.val ≠ b.val := by simpa [Fin.ext_iff] using hd
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab
  omega

end DomainsTest.Biology.ComputationalBiology.StringToGraphMatchingUnitHardness
