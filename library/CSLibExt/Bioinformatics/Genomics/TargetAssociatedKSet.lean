/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel

/-!
# The target-associated k-set problem

A gene `g` is altered in the finite set of tumour samples `A g`. For a finite selection `S`,
`targetWeight A w p S` counts each covered sample's target `w j` once and charges `p j` for
*each additional* selected gene altered in that sample. The problem maximizes this score over
selections of at most `k` genes. The parameter regime considered here is `0 < p j` and
`-w j ≤ p j` at every sample.
The score itself is defined for arbitrary real targets and penalties. Only the second inequality
is needed for diminishing returns; neither is needed for the score identities. Since only
finite sets enter the sums, these formulas also apply without enumerating the ambient types.

The score splits into weighted coverage minus a sum of per-gene costs. In particular, unit
targets and penalties give twice the coverage minus the total number of hits. For pairwise
disjoint alteration sets the score equals the sum of singleton scores. On a finite gene type,
an optimal set and a greedy run both exist. For `k > 0` and `-w j ≤ p j` at every sample,
every greedy run starting from the empty set returns a score at least `1/k` times the optimum.
Admissible instances attain equality for every positive `k`. The objective identity for the
hardness reduction is distinct from a proof of NP-hardness. The results here are deterministic
and make no planted-model recovery claim.

## Reference

* R. Sarto Basso, D. S. Hochbaum and F. Vandin, “Efficient algorithms to discover alterations
  with complementary functional association in cancer”, *PLoS Computational Biology* 15 (2019),
  [e1006802](https://doi.org/10.1371/journal.pcbi.1006802), Algorithm 1 and Propositions 1–2.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Genomics.TargetAssociatedKSet

open Finset Cslib.Algorithms.Lean.MaxNTimesCoverage

variable {G J : Type*} [DecidableEq J] (A : G → Finset J) (w p : J → ℝ)

/-- Given finite alteration sets `A` and a finite gene selection `S`, the coverage count at
sample `j` is the number of genes in `S` altered in `j`. No weights or penalties enter it. -/
def coverageCount (S : Finset G) (j : J) : ℕ := (S.filter fun g => j ∈ A g).card

/-- Given finite alteration sets, the count at `j` equals `coverCount` for zero–one incidences:
each selected gene contributes one exactly when it is altered in that sample. -/
theorem coverageCount_eq_coverCount (S : Finset G) (j : J) :
    coverageCount A S j = coverCount (fun g i => if i ∈ A g then 1 else 0) S j :=
  card_filter ..

/-- Given finite alteration sets `A` and a finite gene selection `S`, the covered samples are
those altered in at least one gene in `S`, independently of any targets or penalties. -/
def coveredSamples (S : Finset G) : Finset J := S.biUnion A

/-- For finite alteration sets `A`, real targets `w`, real penalties `p`, and a finite gene set
`S`, sum the targets of covered samples and subtract `p j` for each hit on `j` after the first.
This total formula does not require the problem's assumptions `0 < p j` and `-w j ≤ p j`. -/
noncomputable def targetWeight (S : Finset G) : ℝ :=
  (∑ j ∈ coveredSamples A S, w j) - ∑ j ∈ coveredSamples A S, (coverageCount A S j - 1 : ℕ) * p j

/-- For any alteration sets and real targets and penalties, selecting no genes has score zero. -/
@[simp] theorem targetWeight_empty : targetWeight A w p ∅ = 0 := by
  simp [targetWeight, coveredSamples]

/-- For any alteration sets and real targets and penalties, selecting just `g` earns the sum of
its altered samples' targets, without any overlap penalty. -/
@[simp] theorem targetWeight_singleton (g : G) : targetWeight A w p {g} = ∑ j ∈ A g, w j := by
  simp only [targetWeight, coveredSamples, singleton_biUnion]
  apply sub_eq_self.mpr
  exact sum_eq_zero fun j hj => by simp [coverageCount, filter_singleton, hj]

private theorem sum_coverageCount_mul (S : Finset G) :
    (∑ j ∈ coveredSamples A S, (coverageCount A S j : ℝ) * p j) = ∑ g ∈ S, ∑ j ∈ A g, p j := by
  calc
    _ = ∑ j ∈ coveredSamples A S, ∑ g ∈ S, if j ∈ A g then p j else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, coverageCount]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      rw [← sum_filter, filter_mem_eq_inter, coveredSamples,
        inter_eq_right.mpr (subset_biUnion_of_mem A hg)]

/-- For finite alteration sets, any gene selection `S` and arbitrary real `w, p`, its score is
coverage weighted by `w + p` minus the sum of `p` over all selected gene–sample incidences. -/
theorem targetWeight_eq_coverage_sub (S : Finset G) :
    targetWeight A w p S = (∑ j ∈ coveredSamples A S, (w j + p j)) - ∑ g ∈ S, ∑ j ∈ A g, p j := by
  have penalty := sum_congr (s₁ := coveredSamples A S) rfl fun j hj => by
    obtain ⟨g, hg, hjg⟩ := mem_biUnion.mp hj
    have h : 1 ≤ coverageCount A S j := card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, hjg⟩⟩
    calc ((coverageCount A S j - 1 : ℕ) : ℝ) * p j
        = ((coverageCount A S j : ℝ) - 1) * p j := by rw [Nat.cast_sub h, Nat.cast_one]
      _ = (coverageCount A S j : ℝ) * p j - p j := by rw [sub_mul, one_mul]
  rw [targetWeight, penalty, sum_sub_distrib, sum_coverageCount_mul, sum_add_distrib]
  exact sub_sub_eq_add_sub ..

/-- With unit targets and unit penalties on every sample, the score of any finite selection `S`
is the Dendrix objective: twice its covered sample count minus its total alteration count. -/
theorem targetWeight_unit (S : Finset G) :
    targetWeight A (fun _ => 1) (fun _ => 1) S =
      2 * (coveredSamples A S).card - ∑ g ∈ S, ((A g).card : ℝ) := by
  rw [targetWeight_eq_coverage_sub]
  simp [mul_comm, ← one_add_one_eq_two]

/-- For any real targets and penalties, if the alteration sets indexed by `S` are pairwise
disjoint, its score is the sum of the individual gene targets, with no overlap charge. -/
theorem targetWeight_of_pairwiseDisjoint {S : Finset G} (hd : (S : Set G).PairwiseDisjoint A) :
    targetWeight A w p S = ∑ g ∈ S, ∑ j ∈ A g, w j := by
  rw [targetWeight_eq_coverage_sub, coveredSamples, sum_biUnion hd]
  simp only [sum_add_distrib, add_sub_cancel_right]

/-- For finite alteration sets and arbitrary real `w, p`, `S` is a solution with budget `k` if
it has at most `k` genes and no selection of at most `k` genes has strictly greater score.
For the source problem additionally assume `0 < p j` and `-w j ≤ p j` for every sample. -/
def IsOptimalKSet (k : ℕ) (S : Finset G) : Prop :=
  S.card ≤ k ∧ ∀ T : Finset G, T.card ≤ k → targetWeight A w p T ≤ targetWeight A w p S

/-- If the gene type is finite, then for any budget `k`, finite alteration sets and real `w, p`,
some set of at most `k` genes maximizes the score, even when all nonempty scores are negative. -/
theorem exists_isOptimalKSet [Finite G] (k : ℕ) : ∃ S, IsOptimalKSet A w p k S := by
  let F := {S : Finset G // S.card ≤ k}
  let _ := Fintype.ofFinite G
  have : Nonempty F := ⟨⟨∅, by simp⟩⟩
  obtain ⟨S, hS⟩ := Finite.exists_max (fun T : F => targetWeight A w p T.val)
  exact ⟨S.val, S.property, fun T hT => hS ⟨T, hT⟩⟩

variable [DecidableEq G]

private theorem gain_eq_new_sub_cost {S : Finset G} {g : G} (hg : g ∉ S) :
    targetWeight A w p (insert g S) - targetWeight A w p S =
      (∑ j ∈ A g \ coveredSamples A S, (w j + p j)) - ∑ j ∈ A g, p j := by
  rw [targetWeight_eq_coverage_sub, targetWeight_eq_coverage_sub, sum_insert hg]
  simp only [coveredSamples, biUnion_insert]
  rw [← sdiff_union_self_eq_union, sum_union sdiff_disjoint]
  abel

/-- For finite alteration sets, arbitrary real `w, p`, and a gene `g ∉ S`, adding `g` earns
`w j` on each newly covered sample and pays `p j` on each already covered sample of `g`. -/
theorem targetWeight_insert_sub {S : Finset G} {g : G} (hg : g ∉ S) :
    targetWeight A w p (insert g S) - targetWeight A w p S =
      (∑ j ∈ A g \ coveredSamples A S, w j) - ∑ j ∈ A g ∩ coveredSamples A S, p j := by
  rw [gain_eq_new_sub_cost A w p hg, sum_add_distrib,
    ← sum_inter_add_sum_sdiff (A g) (coveredSamples A S) p]
  abel

/-- If `-w j ≤ p j` at every sample, the target score is submodular: for `S ⊆ T` and `g ∉ T`,
the gain from adding `g` to `T` is at most the gain from adding it to `S`. No separate sign
assumption on `p` is needed: a newly shared sample loses precisely `w j + p j ≥ 0`. -/
theorem targetWeight_isSubmodular (hp : ∀ j, -w j ≤ p j) : IsSubmodular (targetWeight A w p) := by
  intro S T g hST hg
  rw [gain_eq_new_sub_cost A w p hg, gain_eq_new_sub_cost A w p (fun h => hg (hST h))]
  apply sub_le_sub_right
  exact sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (Subset.rfl : A g ⊆ A g) (biUnion_subset_biUnion_of_subset_left A hST))
    fun j _ _ => (neg_le_iff_add_nonneg').mp (hp j)

/-- For a gene `g ∉ S` and arbitrary real `w, p`, reset each covered sample's target to `-p j`.
Summing the reset targets over the samples altered in `g` (`j ∈ A g`) gives exactly the gain
from inserting `g` (Algorithm 1's stage score). -/
theorem targetWeight_insert_sub_eq_reset {S : Finset G} {g : G} (hg : g ∉ S) :
    targetWeight A w p (insert g S) - targetWeight A w p S =
      ∑ j ∈ A g, if j ∈ coveredSamples A S then -p j else w j := by
  rw [targetWeight_insert_sub A w p hg, sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff,
    sum_neg_distrib, sub_eq_add_neg, add_comm]

omit [DecidableEq G] in
/-- If `-w j ≤ p j` for every sample, the score of any selection `S` is at most the sum of the
scores of its singleton genes. Neither monotonicity nor nonnegative targets are assumed. -/
theorem targetWeight_le_sum_singletons (hp : ∀ j, -w j ≤ p j) (S : Finset G) :
    targetWeight A w p S ≤ ∑ g ∈ S, targetWeight A w p {g} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert g S hg ih =>
    have h := targetWeight_isSubmodular A w p hp ∅ S g (empty_subset _) hg
    rw [targetWeight_empty, insert_empty, sub_zero, sub_le_iff_le_add] at h
    rw [sum_insert hg]
    exact h.trans (add_le_add_right ih _)

/-- For finite alteration sets and arbitrary `w, p`, `GreedyRun A w p r S R` means that starting
from `S` with `r` picks left yields `R`: stop at budget zero or with no positive gain; otherwise
insert a fresh gene of largest, positive marginal gain. Ties allow any maximizing gene. -/
inductive GreedyRun : ℕ → Finset G → Finset G → Prop where
  /-- With no picks left, the current set is the output. -/
  | done (S) : GreedyRun 0 S S
  /-- If no fresh gene increases the score, stop at the current set with any remaining budget. -/
  | stop {r S} (h : ∀ g ∉ S, targetWeight A w p (insert g S) ≤ targetWeight A w p S) :
      GreedyRun (r + 1) S S
  /-- With a pick left, choose a fresh gene that improves the score and attains the largest
  score after insertion among fresh genes. Use the output of the remaining `r` picks. -/
  | pick {r S R g} (hg : g ∉ S) (pos : targetWeight A w p S < targetWeight A w p (insert g S))
      (best : ∀ x ∉ S, targetWeight A w p (insert x S) ≤ targetWeight A w p (insert g S))
      (rest : GreedyRun r (insert g S) R) : GreedyRun (r + 1) S R

/-- On a finite gene type, for arbitrary real `w, p`, any initial selection and any remaining
budget have a greedy output, including when there are no fresh genes or no positive gains. -/
theorem exists_greedyRun [Finite G] (r : ℕ) (S : Finset G) : ∃ R, GreedyRun A w p r S R := by
  classical
  induction r generalizing S with
  | zero => exact ⟨S, .done _⟩
  | succ r ih =>
    by_cases pos : ∃ x, x ∉ S ∧ targetWeight A w p S < targetWeight A w p (insert x S)
    · obtain ⟨x, hx, hxpos⟩ := pos
      let F := {g : G // g ∉ S}
      have : Nonempty F := ⟨⟨x, hx⟩⟩
      obtain ⟨g, hmax⟩ := Finite.exists_max (fun z : F => targetWeight A w p (insert z.val S))
      obtain ⟨R, hR⟩ := ih (insert g.val S)
      exact ⟨R, .pick g.property (hxpos.trans_le (hmax ⟨x, hx⟩)) (fun y hy => hmax ⟨y, hy⟩) hR⟩
    · exact ⟨S, .stop fun x hx => le_of_not_gt (fun h => pos ⟨x, hx, h⟩)⟩

private theorem run_spec {r : ℕ} {S R : Finset G} (h : GreedyRun A w p r S R) :
    R.card ≤ S.card + r ∧ targetWeight A w p S ≤ targetWeight A w p R := by
  induction h with
  | done S => simp
  | stop _ => exact ⟨Nat.le_add_right .., le_rfl⟩
  | pick hg pos _ _ ih =>
    rw [card_insert_of_notMem hg] at ih
    exact ⟨by omega, pos.le.trans ih.2⟩

private theorem first_pick_bound {k : ℕ} {R : Finset G}
    (h : GreedyRun A w p (k + 1) ∅ R) (x : G) : targetWeight A w p {x} ≤ targetWeight A w p R := by
  cases h with
  | stop h => simpa only [insert_empty] using h x (notMem_empty _)
  | pick _ _ best rest =>
    exact (by simpa only [insert_empty] using best x (notMem_empty _) :
      targetWeight A w p {x} ≤ _).trans (run_spec A w p rest).2

/-- For a positive budget `k`, if `-w j ≤ p j` at every sample and a greedy run starts empty
and returns `R`, then `R` has at most `k` genes and earns at least `W(T)/k` for every feasible
`T`, in particular for every optimal one (Proposition 1). -/
theorem greedyRun_approximation {k : ℕ} (hk : 0 < k) (hp : ∀ j, -w j ≤ p j) {R : Finset G}
    (h : GreedyRun A w p k ∅ R) : R.card ≤ k ∧ ∀ T : Finset G, T.card ≤ k →
      targetWeight A w p T / k ≤ targetWeight A w p R := by
  obtain ⟨hcard, hnonneg⟩ := run_spec A w p h
  simp only [card_empty, zero_add, targetWeight_empty] at hcard hnonneg
  refine ⟨hcard, fun T hT => (div_le_iff₀ (Nat.cast_pos.mpr hk)).2 ?_⟩
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k =>
    calc
      _ ≤ ∑ g ∈ T, targetWeight A w p {g} := targetWeight_le_sum_singletons A w p hp T
      _ ≤ T.card • targetWeight A w p R :=
        T.sum_le_card_nsmul _ _ fun g _ => first_pick_bound A w p h g
      _ ≤ _ := by
        rw [nsmul_eq_mul, mul_comm (targetWeight A w p R)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hnonneg

/-- For every positive budget `k` there is a finite instance with positive penalties satisfying
`-w j ≤ p j`, an optimal selection of score `k`, and a permitted greedy run of score `1`.
Thus the `1/k` guarantee is tight (Proposition 2), even with strictly positive optimal score. -/
theorem exists_tight_greedyRun (k : ℕ) (hk : 0 < k) :
    ∃ (A : Option (Fin k) → Finset (Option (Fin k))) (w p : Option (Fin k) → ℝ)
      (R O : Finset (Option (Fin k))), (∀ j, 0 < p j ∧ -w j ≤ p j) ∧
      GreedyRun A w p k ∅ R ∧ IsOptimalKSet A w p k O ∧
      targetWeight A w p R = 1 ∧ targetWeight A w p O = k ∧
      targetWeight A w p R = targetWeight A w p O / k := by
  -- Each ordinary gene covers its own sample. The decoy covers all of them and a
  -- balancing sample, so it ties every singleton but leaves no positive second pick.
  let A : Option (Fin k) → Finset (Option (Fin k)) := fun
    | none => univ
    | some i => {some i}
  let w : Option (Fin k) → ℝ := fun
    | none => 1 - k
    | some _ => 1
  let p := fun _ : Option (Fin k) => (k : ℝ)
  let O := (univ : Finset (Fin k)).map Function.Embedding.some
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp (j) : 0 < p j ∧ -w j ≤ p j := by
    refine ⟨hk', ?_⟩
    cases j with
    | none => simp [p, w]
    | some i => exact (neg_nonpos.mpr zero_le_one).trans hk'.le
  have single (g) : targetWeight A w p {g} = 1 := by
    rw [targetWeight_singleton]
    cases g with
    | none => simp [A, Fintype.sum_option, w]
    | some i => simp [A, w]
  have hO : O.card = k := by simp [O]
  have hdisj : (O : Set (Option (Fin k))).PairwiseDisjoint A := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact disjoint_singleton_left.mpr fun hm => hab (mem_singleton.mp hm)
  have value : targetWeight A w p O = k := by
    rw [targetWeight_of_pairwiseDisjoint A w p hdisj]
    simp_rw [← targetWeight_singleton A w p, single]
    simp [hO]
  refine ⟨A, w, p, {none}, O, hp, ?_, ⟨hO.le, ?_⟩, single none, value, ?_⟩
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    conv in GreedyRun _ _ _ k _ _ => arg 4; rw [hr]
    apply GreedyRun.pick (g := none) (notMem_empty _)
    · simpa only [targetWeight_empty, insert_empty, single] using (zero_lt_one : (0 : ℝ) < 1)
    · intro x _
      simp only [insert_empty, single, le_refl]
    · simp only [insert_empty]
      cases r with
      | zero => exact .done _
      | succ r =>
        apply GreedyRun.stop
        intro x hx
        apply le_of_sub_nonpos
        rw [targetWeight_insert_sub_eq_reset A w p hx]
        apply sum_nonpos
        intro j _
        have hj : j ∈ coveredSamples A {none} := by simp [coveredSamples, A]
        simpa only [hj, ite_true, neg_nonpos] using hk'.le
  · intro T hT
    rw [value]
    apply (targetWeight_le_sum_singletons A w p (fun j => (hp j).2) T).trans
    simpa [single] using (Nat.cast_le.mpr hT : (T.card : ℝ) ≤ k)
  · rw [single, value, div_self hk'.ne']

end Cslib.Bioinformatics.Genomics.TargetAssociatedKSet
