/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Finite symmetric Lovász Local Lemma

This file proves the finite symmetric Lovász Local Lemma: given a finite
probability space with a finite family of bad events whose dependency graph
has maximum degree at most `d`, if each bad event has probability at most `p`
and `Real.exp 1 * p * (d + 1) ≤ 1`, then with strictly positive probability
none of the bad events occur.

Reference for the exact `Real.exp 1 * p * (d + 1) ≤ 1` criterion: N. Alon and
J. H. Spencer, The Probabilistic Method, third edition, John Wiley & Sons, 2008,
Corollary 5.1.2 (“The Local Lemma; Symmetric Case”). The original local lemma is due to
P. Erdős and L. Lovász, “Problems and results on 3-chromatic hypergraphs and some related
questions,” Infinite and Finite Sets, Colloq. Math. Soc. János Bolyai 10 (1975), 609–627,
whose Lemma 2 gives the earlier weaker `4 * p * d ≤ 1` symmetric estimate.

## Main result

- `MathlibExt.Probability.Combinatorics.LovaszLocalLemma.lovasz_local_lemma_symmetric_finite`:
  the finite symmetric Lovász Local Lemma.
-/

open Finset SimpleGraph
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace MathlibExt.Probability.Combinatorics.LovaszLocalLemma

variable {Ω : Type*} {I : Type*}

/-- Probability of a set: sum of pmf over members. -/
private noncomputable def prob [Fintype Ω] (pmf : Ω → ℝ) (E : Set Ω) : ℝ :=
  ∑ ω : Ω, (if ω ∈ E then pmf ω else 0)

/-- Good set: no bad events in S occur. -/
private def goodSet (A : I → Set Ω) (S : Finset I) : Set Ω :=
  {ω | ∀ j ∈ S, ω ∉ A j}

/-- All set: all bad events in S occur. -/
private def allSet (A : I → Set Ω) (S : Finset I) : Set Ω :=
  {ω | ∀ j ∈ S, ω ∈ A j}

private theorem prob_nonneg [Fintype Ω] (pmf : Ω → ℝ) (hpmf_nonneg : ∀ ω, 0 ≤ pmf ω)
    (E : Set Ω) :
    0 ≤ prob pmf E := by
  rw [prob, ← Finset.sum_filter]
  exact Finset.sum_nonneg fun ω _ => hpmf_nonneg ω

private theorem prob_mono [Fintype Ω] (pmf : Ω → ℝ) (hpmf_nonneg : ∀ ω, 0 ≤ pmf ω)
    {E F : Set Ω} (hEF : E ⊆ F) : prob pmf E ≤ prob pmf F := by
  simp only [prob, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h => hEF h) (fun ω _ _ => hpmf_nonneg ω)

private theorem prob_univ [Fintype Ω] (pmf : Ω → ℝ) (hpmf_sum : ∑ ω : Ω, pmf ω = 1) :
    prob pmf Set.univ = 1 := by
  unfold prob
  simp only [Set.mem_univ, ite_true]
  exact hpmf_sum

private theorem prob_compl_inter [Fintype Ω] (pmf : Ω → ℝ) (A : I → Set Ω) (i : I) (X :
    Set Ω) :
    prob pmf ((A i)ᶜ ∩ X) = prob pmf X - prob pmf (A i ∩ X) := by
  unfold prob
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hX : ω ∈ X <;> by_cases hA : ω ∈ A i <;>
    simp [Set.mem_inter_iff, Set.mem_compl_iff, hX, hA]

private theorem goodSet_empty (A : I → Set Ω) : goodSet A ∅ = Set.univ := by
  ext ω
  simp [goodSet]

private theorem goodSet_insert [DecidableEq I] (A : I → Set Ω) (i : I) (S : Finset I) :
    goodSet A (insert i S) = (A i)ᶜ ∩ goodSet A S := by
  ext ω
  simp [goodSet, Set.mem_inter_iff, Set.mem_compl_iff]

/-- Inclusion–exclusion for avoiding the events indexed by `N` within an event `E`. -/
private theorem prob_inter_goodSet [Fintype Ω] (pmf : Ω → ℝ) (A : I → Set Ω) (E : Set Ω)
    (N : Finset I) :
    prob pmf (E ∩ goodSet A N) =
      ∑ T ∈ N.powerset, (-1 : ℤ) ^ T.card • prob pmf (E ∩ allSet A T) := by
  classical
  have h := Finset.inclusion_exclusion_sum_inf_compl N (fun j => (A j).toFinset)
    (fun ω => if ω ∈ E then pmf ω else 0)
  simpa only [← Finset.sum_ite_mem_eq (Finset.inf _ _), Finset.mem_inf, Finset.mem_compl,
    Set.mem_toFinset, ← ite_and, prob, Set.mem_inter_iff, goodSet, allSet, Set.mem_ofPred_eq,
    and_comm] using h

/-- Step 0 (complement independence): for N avoiding i and its neighbors,
the joint with goodSet factors. -/
private theorem compl_indep [Fintype Ω] [Fintype I] [DecidableEq I] (pmf : Ω → ℝ)
    (A : I → Set Ω) (G : SimpleGraph I)
    (hDep : ∀ (i : I) (S : Finset I), (∀ j ∈ S, j ∉ insert i (G.neighborSet i)) →
      ∑ ω : Ω, (if ω ∈ A i ∧ ∀ j ∈ S, ω ∈ A j then pmf ω else 0) =
      (∑ ω : Ω, (if ω ∈ A i then pmf ω else 0)) *
      (∑ ω : Ω, (if ∀ j ∈ S, ω ∈ A j then pmf ω else 0)))
    (i : I) (N : Finset I) (hi : i ∉ N) (hN : ∀ j ∈ N, j ∉ G.neighborSet i) :
    prob pmf (A i ∩ goodSet A N) = prob pmf (A i) * prob pmf (goodSet A N) := by
  have hRHS := prob_inter_goodSet pmf A Set.univ N
  simp only [Set.univ_inter] at hRHS
  rw [prob_inter_goodSet, hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have h_avoid : ∀ j ∈ T, j ∉ insert i (G.neighborSet i) := by
    intro j hj
    have hjN := Finset.mem_powerset.mp hT hj
    have hne : j ≠ i := fun e => hi (e ▸ hjN)
    simp [hne, hN j hjN]
  have hFac : prob pmf (A i ∩ allSet A T) = prob pmf (A i) * prob pmf (allSet A T) := by
    unfold prob
    convert! hDep i T h_avoid using 1 <;> congr!
  rw [hFac, mul_smul_comm]

private theorem main_induction [Fintype Ω] [Fintype I] (pmf : Ω → ℝ)
    (hpmf_nonneg : ∀ ω, 0 ≤ pmf ω)
    (hpmf_sum : ∑ ω : Ω, pmf ω = 1) (A : I → Set Ω) (G : SimpleGraph I) [DecidableRel G.Adj]
    (p : ℝ) (d : ℕ) (hp_nonneg : 0 ≤ p) (hmaxDeg : G.maxDegree ≤ d)
    (hp_le : ∀ i : I, prob pmf (A i) ≤ p)
    (hIndep : ∀ (i : I) (N : Finset I), i ∉ N → (∀ j ∈ N, j ∉ G.neighborSet i) →
      prob pmf (A i ∩ goodSet A N) = prob pmf (A i) * prob pmf (goodSet A N))
    (hPos : 0 < 1 - Real.exp 1 * p)
    (hPow : (1 : ℝ) / Real.exp 1 ≤ (1 - Real.exp 1 * p) ^ d) (S : Finset I) :
    (1 - Real.exp 1 * p) ^ S.card ≤ prob pmf (goodSet A S) ∧
      (∀ i₀ : I, i₀ ∉ S → prob pmf (A i₀ ∩ goodSet A S) / prob pmf (goodSet A S)
          ≤ Real.exp 1 * p) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    -- Start with the events in N already avoided, then adjoin the events in D one at a time.
    have telescope (D N : Finset I) (hsub : D ∪ N ⊆ S) (hDisj : Disjoint D N) :
        (1 - Real.exp 1 * p) ^ D.card * prob pmf (goodSet A N) ≤
          prob pmf (goodSet A (D ∪ N)) := by
      induction D using Finset.induction with
      | empty => simp
      | insert j E hj ihE =>
        rw [Finset.insert_union, Finset.insert_subset_iff] at hsub
        rw [Finset.disjoint_insert_left] at hDisj
        have hj' : j ∉ E ∪ N := by simp [hj, hDisj.1]
        have hlt : E ∪ N ⊂ S :=
          (Finset.ssubset_iff_of_subset hsub.2).mpr ⟨j, hsub.1, hj'⟩
        obtain ⟨hprob, hcond⟩ := ih (E ∪ N) hlt
        have hpos := (pow_pos hPos _).trans_le hprob
        have hstep := (div_le_iff₀ hpos).mp (hcond j hj')
        rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc, Finset.insert_union,
          goodSet_insert, prob_compl_inter]
        refine (mul_le_mul_of_nonneg_left (ihE hsub.2 hDisj.2) hPos.le).trans ?_
        rw [sub_mul, one_mul]
        exact sub_le_sub_left hstep _
    have h_uncond : (1 - Real.exp 1 * p) ^ S.card ≤ prob pmf (goodSet A S) := by
      simpa only [Finset.union_empty, goodSet_empty, prob_univ pmf hpmf_sum, mul_one]
        using telescope S ∅ (by simp) (by simp)
    refine ⟨h_uncond, ?_⟩
    intro i₀ hi₀
    let D := S.filter (fun j => j ∈ G.neighborSet i₀)
    let N := S \ D
    have h_union : D ∪ N = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hD_le_d : D.card ≤ d := by
      have hD_sub_nf : D ⊆ G.neighborFinset i₀ := by
        intro j hj
        exact (G.mem_neighborFinset i₀ j).mpr (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card hD_sub_nf).trans ((G.degree_le_maxDegree i₀).trans hmaxDeg)
    have hN_avoid : ∀ j ∈ N, j ∉ G.neighborSet i₀ := by
      intro j hj
      obtain ⟨hjS, hjD⟩ := Finset.mem_sdiff.mp hj
      exact fun hadj => hjD (Finset.mem_filter.mpr ⟨hjS, hadj⟩)
    have h_good_sub : goodSet A S ⊆ goodSet A N :=
      fun _ hω j hj => hω j (Finset.sdiff_subset hj)
    have hPN_nonneg := prob_nonneg pmf hpmf_nonneg (goodSet A N)
    have hep := mul_nonneg (Real.exp_pos 1).le hp_nonneg
    have h_pow_le : 1 / Real.exp 1 ≤ (1 - Real.exp 1 * p) ^ D.card :=
      hPow.trans (pow_le_pow_of_le_one hPos.le (sub_le_self _ hep) hD_le_d)
    have h_tel := telescope D N h_union.subset Finset.disjoint_sdiff
    rw [h_union] at h_tel
    have h_bound : prob pmf (goodSet A N) ≤ Real.exp 1 * prob pmf (goodSet A S) := by
      simpa only [div_mul_eq_mul_div, one_mul, div_le_iff₀' (Real.exp_pos 1)] using
        (mul_le_mul_of_nonneg_right h_pow_le hPN_nonneg).trans h_tel
    apply (div_le_iff₀ ((pow_pos hPos _).trans_le h_uncond)).mpr
    calc
      _ ≤ prob pmf (A i₀ ∩ goodSet A N) :=
        prob_mono pmf hpmf_nonneg (Set.inter_subset_inter_right _ h_good_sub)
      _ = prob pmf (A i₀) * prob pmf (goodSet A N) :=
        hIndep i₀ N (fun hi => hi₀ (Finset.sdiff_subset hi)) hN_avoid
      _ ≤ p * (Real.exp 1 * prob pmf (goodSet A S)) :=
        mul_le_mul (hp_le i₀) h_bound hPN_nonneg hp_nonneg
      _ = Real.exp 1 * p * prob pmf (goodSet A S) := by rw [mul_left_comm, mul_assoc]

private theorem exp_pow_le (p : ℝ) (d : ℕ) (hd : 0 < d)
    (hExp : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < 1 - Real.exp 1 * p ∧ (1 : ℝ) / Real.exp 1 ≤ (1 - Real.exp 1 * p) ^ d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 1 / (1 + (d : ℝ)⁻¹) ≤ 1 - Real.exp 1 * p := by
    field_simp
    linarith only [hExp]
  refine ⟨lt_of_lt_of_le (by positivity) hx, ?_⟩
  calc
    _ ≤ 1 / (1 + (d : ℝ)⁻¹) ^ d :=
      one_div_le_one_div_of_le (by positivity) Real.one_add_inv_pow_le_exp
    _ = (1 / (1 + (d : ℝ)⁻¹)) ^ d := by rw [div_pow, one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hx d

-- When the graph has no edges, each new event contributes a positive factor.
private theorem special_case [Fintype Ω] [Fintype I] (pmf : Ω → ℝ)
    (hpmf_sum : ∑ ω : Ω, pmf ω = 1) (A : I → Set Ω) (hsmall : ∀ i, prob pmf (A i) < 1)
    (hIndep : ∀ (i : I) (S : Finset I), i ∉ S →
      prob pmf (A i ∩ goodSet A S) = prob pmf (A i) * prob pmf (goodSet A S)) :
    0 < prob pmf (goodSet A Finset.univ) := by
  classical
  suffices ∀ S : Finset I, 0 < prob pmf (goodSet A S) from this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [goodSet_empty, prob_univ pmf hpmf_sum]
    exact zero_lt_one
  | insert i S' hi ih =>
    rw [goodSet_insert, prob_compl_inter, hIndep i S' hi, ← one_sub_mul]
    exact mul_pos (sub_pos.mpr (hsmall i)) ih

/--
**Symmetric Lovász Local Lemma.** Let $\Omega$ be a finite set with a probability mass function
$P$, that is, $P(\omega) \ge 0$ for every $\omega \in \Omega$ and
$\sum_{\omega \in \Omega} P(\omega) = 1$, and write $\Pr[E] = \sum_{\omega \in E} P(\omega)$ for
$E \subseteq \Omega$. Let $(A_i)_{i \in I}$ be a family of events indexed by a finite set $I$,
let $G$ be a simple graph on $I$ whose maximum degree is at most a natural number $d$, and let
$p \ge 0$ be a real number. Suppose that $\Pr[A_i] \le p$ for every $i \in I$, and that for every
$i \in I$ and every set $S \subseteq I$ containing neither $i$ nor any neighbour of $i$ in $G$,
$\Pr[A_i \cap \bigcap_{j \in S} A_j] = \Pr[A_i] \cdot \Pr[\bigcap_{j \in S} A_j]$.
If $e \cdot p \cdot (d + 1) \le 1$, then $\Pr[\bigcap_{i \in I} (\Omega \setminus A_i)] > 0$,
that is, with positive probability none of the events $A_i$ occurs.

The independence hypothesis, taken over all such $S$ (including $S = \emptyset$), says that
each $A_i$ is mutually independent of the family of events $A_j$ with $j$ neither $i$ nor a
neighbour of $i$.

Source: N. Alon and J. H. Spencer, The Probabilistic Method, third edition, Wiley, 2008,
Corollary 5.1.2, for the criterion $e p (d + 1) \le 1$; the original local lemma of P. Erdős
and L. Lovász (1975) gives the earlier weaker criterion $4 p d \le 1$.
-/
theorem lovasz_local_lemma_symmetric_finite
    [Fintype Ω] [Fintype I] [DecidableEq I]
    (pmf : Ω → ℝ)
    (hpmf_nonneg : ∀ ω, 0 ≤ pmf ω)
    (hpmf_sum : ∑ ω : Ω, pmf ω = 1)
    (A : I → Set Ω)
    (G : SimpleGraph I) [DecidableRel G.Adj]
    (p : ℝ) (d : ℕ)
    (hp_nonneg : 0 ≤ p)
    (hmaxDeg : G.maxDegree ≤ d)
    (hp_le : ∀ i : I,
      ∑ ω : Ω, (if ω ∈ A i then pmf ω else 0) ≤ p)
    (hDep : ∀ (i : I) (S : Finset I),
      (∀ j ∈ S, j ∉ insert i (G.neighborSet i)) →
      ∑ ω : Ω,
        (if ω ∈ A i ∧ ∀ j ∈ S, ω ∈ A j then pmf ω else 0) =
      (∑ ω : Ω, (if ω ∈ A i then pmf ω else 0)) *
      (∑ ω : Ω, (if ∀ j ∈ S, ω ∈ A j then pmf ω else 0)))
    (hExp : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < ∑ ω : Ω, (if ∀ i : I, ω ∉ A i then pmf ω else 0) := by
  suffices h : 0 < prob pmf (goodSet A Finset.univ) by
    simpa only [prob, goodSet, Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff] using h
  have hIndep := compl_indep pmf A G hDep
  rcases d.eq_zero_or_pos with rfl | hd
  · have hG : G = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hmaxDeg)
    have hep : Real.exp 1 * p ≤ 1 := by simpa using hExp
    have hp_lt1 : p < 1 := by
      apply lt_of_mul_lt_mul_left _ (Real.exp_pos 1).le
      rw [mul_one]
      exact hep.trans_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
    exact special_case pmf hpmf_sum A (fun i => (hp_le i).trans_lt hp_lt1)
      (fun i S hi => hIndep i S hi (by simp [hG]))
  · obtain ⟨hPos, hPow⟩ := exp_pow_le p d hd hExp
    have hmain := main_induction pmf hpmf_nonneg hpmf_sum A G p d hp_nonneg hmaxDeg hp_le
      hIndep hPos hPow Finset.univ
    exact (pow_pos hPos _).trans_le hmain.1

end MathlibExt.Probability.Combinatorics.LovaszLocalLemma
