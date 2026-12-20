/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UniFrac
import MathlibExt.Probability.WeightLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the UniFrac distances

The test phylogeny is the star with root `0` and leaves `1`, `2`, `3`, with branch lengths `1`,
`3` and `2` on the arcs `0 → 1`, `0 → 2` and `0 → 3`. Sample `a` has abundance `2` at the leaves
`1` and `2`, and sample `b` abundance `1` at the leaf `1` only, so their descendant proportions
on the three arcs are `1/2, 1/2, 0` and `1, 0, 0`; no sample reaches the arc `0 → 3`.

* Below the root, the descendant proportion of `a` is the sum `1/2 + 1/2 + 0 = 1` over the arcs
  leaving the root.
* Unweighted UniFrac is `3/6 = 1/2`: only the arc `0 → 2` is present in exactly one sample. The
  branch shares add up to `1`, and replacing `a` by `a'`, with abundances `5` and `1` at the same
  leaves, leaves the distance unchanged.
* Raw weighted UniFrac is `1 · 1/2 + 3 · 1/2 = 2`, normalized weighted UniFrac is
  `2 / (3/2 + 3/2) = 2/3`, and generalized UniFrac at `α = 1` is the same `2/3`.
* Generalized UniFrac at `α = 0` is `(1/3 + 3) / (1 + 3) = 5/6`: the arc `0 → 3`, with
  `p_a + p_b = 0`, is left out of both sums (counting it would give `5/9`).
* The patristic distance between the leaves `1` and `2` is `1 + 3 = 4`, and the earth mover's
  distance between the normalized leaf abundances `(0, 1/2, 1/2, 0)` and `(0, 1, 0, 0)`, which
  moves the mass `1/2` from leaf `2` to leaf `1`, is `2`, the raw weighted UniFrac distance. For
  the probability measures with these point masses, `2` is also the least transport cost over
  their couplings, and some coupling attains it.
-/

namespace DomainsTest.Biology.Phylogenetics.UniFrac

open Domains.Biology.Phylogenetics.UniFrac
open MathlibExt.Probability.FiniteTransport
open MeasureTheory
open scoped NNReal

/-- The star phylogeny: arcs from the root `0` to each of `1`, `2`, `3`. -/
private def star : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ 0 < v

private instance : DecidableRel star.Adj := fun u v =>
  inferInstanceAs (Decidable (u = 0 ∧ 0 < v))

private theorem star_reach {u v : Fin 4} :
    Relation.ReflTransGen star.Adj u v ↔ u = v ∨ u = 0 := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact Or.inr (ih.elim (fun h => h.trans hbc.1) id)
  · rintro (rfl | rfl)
    · exact .refl
    · rcases Fin.eq_zero_or_eq_succ v with hv | ⟨w, rfl⟩
      · subst hv
        exact .refl
      · exact .single ⟨rfl, Fin.succ_pos w⟩

private theorem star_isRootedTree : star.IsRootedTree 0 :=
  Digraph.isRootedTree_iff.2 ⟨fun _ h => lt_irrefl _ h.2,
    fun _ hv => ⟨0, ⟨rfl, Fin.pos_iff_ne_zero.2 hv⟩, fun _ hu => hu.1⟩,
    fun _ => star_reach.2 (Or.inr rfl)⟩

private theorem star_leaves : star.leaves = {1, 2, 3} := by decide

private theorem star_arcs :
    Finset.univ.filter (fun e : Fin 4 × Fin 4 => star.Adj e.1 e.2) = {(0, 1), (0, 2), (0, 3)} := by
  decide

private theorem sum_star_arcs (f : Fin 4 × Fin 4 → ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin 4 × Fin 4 => star.Adj e.1 e.2), f e =
      f (0, 1) + f (0, 2) + f (0, 3) := by
  rw [star_arcs, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Branch lengths `1`, `3`, `2` on the arcs `0 → 1`, `0 → 2`, `0 → 3`, and `0` elsewhere. -/
private def len (e : Fin 4 × Fin 4) : ℝ :=
  if e = (0, 1) then 1 else if e = (0, 2) then 3 else if e = (0, 3) then 2 else 0

private theorem len_nonneg : ∀ e : Fin 4 × Fin 4, star.Adj e.1 e.2 → 0 ≤ len e := by
  intro e _
  unfold len
  split_ifs <;> norm_num

/-- Sample `a`: abundance `2` at the leaves `1` and `2`. -/
private def sampleA : Fin 4 → ℝ≥0 := ![0, 2, 2, 0]

/-- Sample `a'`: abundances `5` and `1` at the leaves `1` and `2`, the leaves of `a`. -/
private def sampleA' : Fin 4 → ℝ≥0 := ![0, 5, 1, 0]

/-- Sample `b`: abundance `1` at the leaf `1`. -/
private def sampleB : Fin 4 → ℝ≥0 := ![0, 1, 0, 0]

private theorem total_A : ∑ x ∈ star.leaves, (sampleA x : ℝ) = 4 := by
  rw [star_leaves]
  simp [sampleA]
  norm_num

private theorem total_B : ∑ x ∈ star.leaves, (sampleB x : ℝ) = 1 := by
  rw [star_leaves]
  simp [sampleB]

private theorem mem_leaves_of_ne {k : Fin 4} (hk : k ≠ 0) : k ∈ star.leaves := by
  rw [star_leaves]
  fin_cases k <;> simp_all

private theorem propA (k : Fin 4) (hk : k ≠ 0) :
    descendantProportion star sampleA (0, k) = sampleA k / 4 := by
  rw [descendantProportion_of_mem_leaves _ (mem_leaves_of_ne hk), total_A]

private theorem propB (k : Fin 4) (hk : k ≠ 0) :
    descendantProportion star sampleB (0, k) = sampleB k := by
  rw [descendantProportion_of_mem_leaves _ (mem_leaves_of_ne hk), total_B, div_one]

private theorem pA1 : descendantProportion star sampleA (0, 1) = 1 / 2 := by
  rw [propA 1 (by decide)]
  norm_num [sampleA]

private theorem pA2 : descendantProportion star sampleA (0, 2) = 1 / 2 := by
  rw [propA 2 (by decide)]
  norm_num [sampleA]

private theorem pA3 : descendantProportion star sampleA (0, 3) = 0 := by
  rw [propA 3 (by decide)]
  norm_num [sampleA]

private theorem pB1 : descendantProportion star sampleB (0, 1) = 1 := by
  rw [propB 1 (by decide)]
  norm_num [sampleB]

private theorem pB2 : descendantProportion star sampleB (0, 2) = 0 := by
  rw [propB 2 (by decide)]
  norm_num [sampleB]

private theorem pB3 : descendantProportion star sampleB (0, 3) = 0 := by
  rw [propB 3 (by decide)]
  norm_num [sampleB]

/-- Below the root, the descendant proportion of sample `a` is the sum over the three arcs leaving
the root: `1/2 + 1/2 + 0 = 1`. -/
example : descendantProportion star sampleA (0, 0) = 1 := by
  have hroot : (0 : Fin 4) ∉ star.leaves := by
    rw [star_leaves]
    decide
  have hchildren : Finset.univ.filter (star.Adj 0) = {1, 2, 3} := by
    decide
  rw [descendantProportion_eq_sum_children star_isRootedTree sampleA hroot, hchildren,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), pA1, pA2, pA3]
  norm_num

private theorem unweighted_AB : unweightedUniFrac star len sampleA sampleB = 1 / 2 := by
  unfold unweightedUniFrac
  simp only [sum_star_arcs, pA1, pA2, pA3, pB1, pB2, pB3]
  norm_num [len]

/-- Unweighted UniFrac of the two samples: only the arc `0 → 2`, of length `3`, is present in
exactly one sample, out of a total length `6`. -/
example : unweightedUniFrac star len sampleA sampleB = 1 / 2 := unweighted_AB

/-- The distance lies in `[0, 1]`, as it must for nonnegative lengths. -/
example : unweightedUniFrac star len sampleA sampleB ∈ Set.Icc 0 1 :=
  unweightedUniFrac_mem_Icc star len_nonneg sampleA sampleB

/-- Unweighted UniFrac sees only which leaves carry abundance: `a'` has the leaves of `a`. -/
example : unweightedUniFrac star len sampleA' sampleB = 1 / 2 := by
  rw [← unweighted_AB]
  refine unweightedUniFrac_congr star len (fun x _ => ?_) (fun _ _ => Iff.rfl)
  fin_cases x <;> simp [sampleA, sampleA']

/-- The branch shares of the nonzero unweighted UniFrac distance add up to `1`. -/
example : ∑ e ∈ Finset.univ.filter (fun e : Fin 4 × Fin 4 => star.Adj e.1 e.2),
    unweightedUniFracShare star len sampleA sampleB e = 1 :=
  sum_unweightedUniFracShare star len (by rw [unweighted_AB]; norm_num)

private theorem weighted_AB : weightedUniFrac star len sampleA sampleB = 2 := by
  unfold weightedUniFrac
  simp only [sum_star_arcs, pA1, pA2, pA3, pB1, pB2, pB3]
  norm_num [len]

/-- Raw weighted UniFrac: `1 · |1/2 - 1| + 3 · |1/2 - 0| + 2 · 0 = 2`. -/
example : weightedUniFrac star len sampleA sampleB = 2 := weighted_AB

private theorem normalized_AB : normalizedWeightedUniFrac star len sampleA sampleB = 2 / 3 := by
  unfold normalizedWeightedUniFrac
  simp only [sum_star_arcs, pA1, pA2, pA3, pB1, pB2, pB3]
  norm_num [len]

/-- Normalized weighted UniFrac: `2 / (1 · 3/2 + 3 · 1/2 + 2 · 0) = 2/3`. -/
example : normalizedWeightedUniFrac star len sampleA sampleB = 2 / 3 := normalized_AB

/-- Generalized UniFrac at `α = 1` is normalized weighted UniFrac. -/
example : generalizedUniFrac star len 1 sampleA sampleB = 2 / 3 := by
  rw [generalizedUniFrac_one, normalized_AB]

/-- Generalized UniFrac at `α = 0`: the arc `0 → 3`, which neither sample reaches, is left out of
both sums, so the value is `(1/3 + 3) / (1 + 3) = 5/6`. -/
example : generalizedUniFrac star len 0 sampleA sampleB = 5 / 6 := by
  unfold generalizedUniFrac
  have hfilter : (Finset.univ.filter (fun e : Fin 4 × Fin 4 => star.Adj e.1 e.2)).filter
      (fun e => descendantProportion star sampleA e + descendantProportion star sampleB e ≠ 0) =
      {(0, 1), (0, 2)} := by
    rw [star_arcs, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp only [pA1, pA2, pA3, pB1, pB2, pB3]
    norm_num
  rw [hfilter, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [pA1, pA2, pB1, pB2, Real.rpow_zero]
  norm_num [len]

/-- The patristic distance between the leaves `1` and `2` is `1 + 3 = 4`. -/
example : patristicDistance star len 1 2 = 4 := by
  unfold patristicDistance
  simp only [sum_star_arcs, star_reach]
  norm_num [len]

/-- The root and the leaf `2` are at patristic distance the length `3` of the arc `0 → 2`. -/
example : patristicDistance star len 0 2 = 3 := by
  rw [patristicDistance_of_adj star_isRootedTree len ⟨rfl, by decide⟩]
  norm_num [len]

/-- The normalized leaf abundances of sample `a`. -/
private noncomputable def distA : {p : Fin 4 → ℝ // IsDist p} :=
  ⟨![0, 1 / 2, 1 / 2, 0], ⟨fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_four]
    norm_num⟩⟩

/-- The normalized leaf abundances of sample `b`. -/
private noncomputable def distB : {p : Fin 4 → ℝ // IsDist p} :=
  ⟨![0, 1, 0, 0], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_four]⟩⟩

/-- The earth mover's distance between the normalized leaf abundances, with the patristic distance
as cost, is the raw weighted UniFrac distance `2`. -/
example : earthmover (patristicDistance star len) distA distB = 2 := by
  rw [earthmover_patristicDistance_eq_weightedUniFrac star_isRootedTree len_nonneg sampleA sampleB
    distA distB (fun x => ?_) (fun x => ?_), weighted_AB]
  · rw [total_A, star_leaves]
    fin_cases x <;> norm_num [distA, sampleA]
  · rw [total_B, star_leaves]
    fin_cases x <;> norm_num [distB, sampleB]

/-- The probability measure on the vertices with the point masses of `distA`. -/
private noncomputable def lawA : ProbabilityMeasure (Fin 4) :=
  ⟨MathlibExt.Probability.weightLaw distA.1,
    MathlibExt.Probability.isProbabilityMeasure_weightLaw _ distA.2.1 distA.2.2⟩

/-- The probability measure on the vertices with the point masses of `distB`. -/
private noncomputable def lawB : ProbabilityMeasure (Fin 4) :=
  ⟨MathlibExt.Probability.weightLaw distB.1,
    MathlibExt.Probability.isProbabilityMeasure_weightLaw _ distB.2.1 distB.2.2⟩

/-- Among the transport costs, for the patristic distance, of the couplings of the two leaf
distributions as probability measures, the least is the raw weighted UniFrac distance `2`, and some
coupling attains it. -/
example : IsLeast (MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.primalValues
    lawA lawB fun z => patristicDistance star len z.1 z.2) 2 := by
  rw [← weighted_AB]
  refine isLeast_primalValues_patristicDistance star_isRootedTree len_nonneg sampleA sampleB
    lawA lawB (fun x => ?_) (fun x => ?_)
  · rw [show ((lawA : Measure (Fin 4))) = MathlibExt.Probability.weightLaw distA.1 from rfl,
      MathlibExt.Probability.measureReal_weightLaw_singleton distA.2.1, total_A, star_leaves]
    fin_cases x <;> norm_num [distA, sampleA]
  · rw [show ((lawB : Measure (Fin 4))) = MathlibExt.Probability.weightLaw distB.1 from rfl,
      MathlibExt.Probability.measureReal_weightLaw_singleton distB.2.1, total_B, star_leaves]
    fin_cases x <;> norm_num [distB, sampleB]

end DomainsTest.Biology.Phylogenetics.UniFrac
