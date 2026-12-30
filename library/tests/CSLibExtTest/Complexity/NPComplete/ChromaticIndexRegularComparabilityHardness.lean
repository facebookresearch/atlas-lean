/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to CHROMATIC INDEX of k-regular comparability graphs

One reduction is run on a satisfiable formula, an unsatisfiable one and an input that encodes no
formula. The complete graph on four vertices satisfies the conditions for `k = 3`; the cycle on five
vertices is `2`-regular, but no comparability graph.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

-- The variable `0` alone is satisfiable, `0` and its negation are not, and the empty bit string
-- encodes no formula.
example (k : ℕ) (hk : 3 ≤ k) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chromaticIndexRegularComparabilityDec k (f (encodeCNF [[(0, true)]])) = true ∧
    chromaticIndexRegularComparabilityDec k (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    chromaticIndexRegularComparabilityDec k (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chromaticIndexRegularComparability k hk
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    cases hv₀ : v 0 <;> simp [hv₀] at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)

-- An instance is `k`-regular if a computable test for its edges finds `k` neighbors everywhere.
private theorem regular_of_test {k n : ℕ} {es : List (ℕ × ℕ)} (t : Fin n → Fin n → Bool)
    (h : ∀ u v, t u v = true ↔ (ChromaticIndexRegular.Graph (n, es)).Adj u v)
    (hk : ∀ u, (Finset.univ.filter fun v => t u v = true).card = k)
    [(ChromaticIndexRegular.Graph (n, es)).LocallyFinite] :
    (ChromaticIndexRegular.Graph (n, es)).IsRegularOfDegree k := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Eq.trans (congrArg Finset.card ?_) (hk u)
  ext v
  simp [h]

private def complete : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

example : WellFormed 3 (4, complete) := by
  classical
  have h : ∀ u v : Fin 4, decide (u ≠ v) = true ↔ u ≠ v ∧
      ((u.val, v.val) ∈ complete ∨ (v.val, u.val) ∈ complete) := by decide
  refine ⟨⟨by decide, regular_of_test (fun u v => decide (u ≠ v)) h (by decide)⟩,
    (· < ·), inferInstance, fun u v => (h u v).symm.trans ?_⟩
  rw [decide_eq_true_eq]
  exact lt_or_lt_iff_ne.symm

private def cycle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

example : ChromaticIndexRegular.WellFormed 2 (5, cycle) ∧ ¬ WellFormed 2 (5, cycle) := by
  classical
  have h : ∀ u v : Fin 5, decide (v = u + 1 ∨ u = v + 1) = true ↔ u ≠ v ∧
      ((u.val, v.val) ∈ cycle ∨ (v.val, u.val) ∈ cycle) := by decide
  refine ⟨⟨by decide, regular_of_test _ h (by decide)⟩, ?_⟩
  rintro ⟨-, r, hr, hadj⟩
  have hr' (u v : Fin 5) : (v = u + 1 ∨ u = v + 1) ↔ r u v ∨ r v u :=
    (decide_eq_true_iff.symm.trans (h u v)).trans (hadj u v)
  -- The order goes up and down in turn along the cycle.
  have key (i : Fin 5) : r i (i + 1) ↔ ¬ r (i + 1) (i + 1 + 1) := by
    have h₁ : ¬ (r i (i + 1 + 1) ∨ r (i + 1 + 1) i) := by
      rw [← hr']
      decide +revert
    have h₂ := (hr' i (i + 1)).mp (.inl rfl)
    have h₃ := (hr' (i + 1) (i + 1 + 1)).mp (.inl rfl)
    have h₄ := hr.trans i (i + 1) (i + 1 + 1)
    have h₅ := hr.trans (i + 1 + 1) (i + 1) i
    tauto
  have h₀ : r 0 1 ↔ ¬ r 1 2 := key 0
  have h₁ : r 1 2 ↔ ¬ r 2 3 := key 1
  have h₂ : r 2 3 ↔ ¬ r 3 4 := key 2
  have h₃ : r 3 4 ↔ ¬ r 4 0 := key 3
  have h₄ : r 4 0 ↔ ¬ r 0 1 := key 4
  tauto
