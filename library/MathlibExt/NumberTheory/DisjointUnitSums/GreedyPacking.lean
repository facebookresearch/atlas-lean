/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.HarmonicMass
import Mathlib.Tactic.Linarith

/-!
# Packing nearly full sets

In a finite set of natural numbers with reciprocal weights at most `e ≥ 0`
(using `1/0 = 0`), a subset of least cardinality reaching `t > 0` has
weight at most `t + e`. If `t + e ≤ 1` and the total weight is at least
`k`, we can choose `k` disjoint subsets in this weight range.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset

variable {S : Finset ℕ} {t e : ℝ}

private theorem take_chunk (ht : 0 < t) (hw : t ≤ weight S)
    (he : ∀ n ∈ S, (n : ℝ)⁻¹ ≤ e) :
    ∃ A ⊆ S, t ≤ weight A ∧ weight A ≤ t + e := by
  let P := S.powerset.filter fun A => t ≤ weight A
  obtain ⟨A, ha, hm⟩ := exists_min_image P card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hw⟩⟩
  obtain ⟨ha, h⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha
  refine ⟨A, hs, h, ?_⟩
  have hA : A.Nonempty := by
    by_contra! h'
    simp [h', weight, ht.not_ge] at h
  obtain ⟨n, hn⟩ := hA
  have hlt : weight (A.erase n) < t := by
    by_contra! h'
    exact (card_erase_lt_of_mem hn).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h'⟩))
  refine (sum_erase_add A (fun n : ℕ => (1 : ℝ) / n) hn).symm.le.trans (add_le_add hlt.le ?_)
  rw [one_div]
  exact he n (hs hn)

/-- Let `S` be a finite set of natural numbers with reciprocal sum at least `k` and each
reciprocal at most `e ≥ 0`, using `1/0 = 0`. If `t > 0` and `t + e ≤ 1`, there are `k` pairwise
disjoint subsets of `S` with reciprocal sums in `[t, t + e]`. -/
theorem pack {k : ℕ} (h₀ : 0 ≤ e) (ht : 0 < t) (hb : t + e ≤ 1)
    (hw : (k : ℝ) ≤ weight S) (he : ∀ n ∈ S, (n : ℝ)⁻¹ ≤ e) :
    ∃ A : Fin k → Finset ℕ, (∀ i, A i ⊆ S ∧ t ≤ weight (A i) ∧ weight (A i) ≤ t + e) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hw
    obtain ⟨B, hs, hl, hu⟩ := take_chunk ht (by linarith : t ≤ weight S) he
    have hr : (k : ℝ) ≤ weight (S \ B) := by
      rw [weight, sum_sdiff_eq_sub hs]
      change _ ≤ weight S - weight B
      linarith
    obtain ⟨A, ha, hd⟩ := ih hr fun n hn => he n (mem_sdiff.mp hn).1
    have sep (i) : Disjoint (A i) B := disjoint_sdiff_self_left.mono_left (ha i).1
    refine ⟨Fin.cons B A, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hs (And.intro hl hu)
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(ha i).1.trans sdiff_subset, (ha i).2⟩
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact (hij rfl).elim
    · exact (sep _).symm
    · exact sep _
    · exact hd (fun h => hij (congrArg Fin.succ h))

end MathlibExt.NumberTheory.DisjointUnitSums
