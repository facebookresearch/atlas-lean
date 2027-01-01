/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
public import CSLibExt.Algorithms.Lean.Approximation.SetCover

/-! # Coverage of greedy satisfiable selections -/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation.Instance

open Finset Relation Cslib.Algorithms.Lean.TimeM

variable {ρ κ α : Type*} (I : Instance ρ κ α) [DecidableEq κ]
  (p : ℕ) (G : SimpleGraph κ) [DecidableRel G.Adj]

/-- Other candidates sharing a conflict hyperedge with `u`. -/
def conflictNeighbors (u : κ) : Finset κ :=
  I.clusters.filter fun v => v ≠ u ∧ ∃ e ∈ conflictHypergraph p G I.clusters, u ∈ e ∧ v ∈ e

/-- The largest conflict neighborhood, with value zero for an empty candidate set. -/
def conflictDegree : ℕ := I.clusters.sup fun u => (I.conflictNeighbors p G u).card

/-- Unselected candidates that preserve satisfiability, including those with no new reads. -/
def extensions (S : Finset κ) : Finset κ :=
  I.clusters.filter fun v => v ∉ S ∧ I.IsSatisfiable p G (insert v S)

private theorem blocked {S : Finset κ} {u v : κ} (hu : u ∈ I.extensions p G S)
    (hv : v ∈ I.extensions p G S) (hne : v ≠ u)
    (h : v ∉ I.extensions p G (insert u S)) : v ∈ I.conflictNeighbors p G u := by
  obtain ⟨_, _, hus⟩ := mem_filter.mp hu
  obtain ⟨hvc, hvS, hvs⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hvc, hne, ?_⟩
  by_contra hnone
  apply h
  refine mem_filter.mpr ⟨hvc, by simp [hne, hvS], insert_subset hvc hus.1, ?_⟩
  intro e he hsub
  apply hnone
  refine ⟨e, he, ?_, ?_⟩
  · by_contra hnu
    apply hvs.2 e he
    intro w hw
    rcases mem_insert.mp (hsub hw) with rfl | h'
    · exact mem_insert_self ..
    exact mem_insert.mpr (.inr ((mem_insert.mp h').resolve_left fun hwu => hnu (hwu ▸ hw)))
  · by_contra hnv
    exact hus.2 e he fun w hw => (mem_insert.mp (hsub hw)).resolve_left fun hwv => hnv (hwv ▸ hw)

variable [DecidableEq ρ] [DecidableEq α]

/-- Reads of the instance covered by at least one cluster in `S`. -/
def coveredReads (S : Finset κ) : Finset ρ :=
  S.biUnion fun u => I.reads.filter (I.Covers u)

/-- Reads covered by `u` but not yet by the selection `S`. -/
def newReads (S : Finset κ) (u : κ) : Finset ρ :=
  I.reads.filter (I.Covers u) \ I.coveredReads S

/-- A step inserts any candidate of maximum gain among the current options. -/
def GreedyStep (options : Finset κ → Finset κ) (S T : Finset κ) : Prop :=
  ∃ u ∈ options S, T = insert u S ∧
    ∀ v ∈ options S, (I.newReads S v).card ≤ (I.newReads S u).card

/-- A finite run from the empty selection, ending when no option remains. -/
def GreedyRun (options : Finset κ → Finset κ) (T : Finset κ) : Prop :=
  ReflTransGen (I.GreedyStep options) ∅ T ∧ options T = ∅

/-- Phase two considers the members of `A` that still cover a new read. -/
def coverOptions (A S : Finset κ) : Finset κ :=
  (A \ S).filter fun u => (I.newReads S u).Nonempty

private theorem run_exists (C : Finset κ) (V : Finset κ → Finset κ) (hV : ∀ S, V S ⊆ C \ S) :
    ∃ T, I.GreedyRun V T := by
  classical
  let reachable := C.powerset.filter fun S => ReflTransGen (I.GreedyStep V) ∅ S
  have h0 : ∅ ∈ reachable := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .refl⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image reachable card ⟨∅, h0⟩
  obtain ⟨hSC, hr⟩ := mem_filter.mp hS
  refine ⟨S, hr, ?_⟩
  by_contra h
  obtain ⟨u, hu, hbest⟩ := exists_max_image (V S) (fun v => (I.newReads S v).card)
    (nonempty_iff_ne_empty.mpr h)
  obtain ⟨huC, hnu⟩ := mem_sdiff.mp (hV S hu)
  have hn : insert u S ∈ reachable := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset huC (mem_powerset.mp hSC)), hr.tail ⟨u, hu, rfl, hbest⟩⟩
  exact (Nat.lt_succ_self S.card).not_ge (by simpa [card_insert_of_notMem hnu] using hmax _ hn)

private theorem covered_step (S : Finset κ) (u : κ) :
    (I.coveredReads (insert u S)).card = (I.newReads S u).card + (I.coveredReads S).card := by
  rw [newReads, card_sdiff_add_card, coveredReads, coveredReads, biUnion_insert]

private def possible (S : Finset κ) : Finset ρ :=
  (I.extensions p G S).biUnion (I.newReads S)

private theorem loss_bound {S : Finset κ} {u : κ} (hu : u ∈ I.extensions p G S)
    (hbest : ∀ v ∈ I.extensions p G S, (I.newReads S v).card ≤ (I.newReads S u).card) :
    (I.possible p G S).card ≤ (I.possible p G (insert u S)).card +
      (I.conflictDegree p G + 1) * (I.newReads S u).card := by
  let D := insert u (I.conflictNeighbors p G u) ∩ I.extensions p G S
  have hsub : I.possible p G S ⊆ I.possible p G (insert u S) ∪ D.biUnion (I.newReads S) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hx
    by_cases hxu : x ∈ I.newReads S u
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_inter.mpr ⟨mem_insert_self .., hu⟩, hxu⟩)
    by_cases hnext : v ∈ I.extensions p G (insert u S)
    · obtain ⟨hcov, hnot⟩ := mem_sdiff.mp hxv
      apply mem_union_left
      refine mem_biUnion.mpr ⟨v, hnext, mem_sdiff.mpr ⟨hcov, ?_⟩⟩
      rw [coveredReads, biUnion_insert]
      exact fun h => hxu (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_right hnot, hnot⟩)
    have hne : v ≠ u := by rintro rfl; exact hxu hxv
    have hb := I.blocked p G hu hv hne hnext
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨v, mem_inter.mpr ⟨mem_insert_of_mem hb, hv⟩, hxv⟩)
  have hd : D.card ≤ I.conflictDegree p G + 1 :=
    (card_le_card inter_subset_left).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (le_sup (f := fun v => (I.conflictNeighbors p G v).card)
        (mem_filter.mp hu).1) 1))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_biUnion_le_card_mul D (I.newReads S) _ fun v hv => hbest v (mem_inter.mp hv).2).trans
      (Nat.mul_le_mul_right _ hd)) _))

private theorem first_bound (hp : 0 < p)
    (hall : ∀ r ∈ I.reads, ∃ v ∈ I.clusters, I.Covers v r)
    {A : Finset κ} (hrun : I.GreedyRun (I.extensions p G) A) :
    I.IsSatisfiable p G A ∧
      I.reads.card ≤ (I.conflictDegree p G + 1) * (I.coveredReads A).card := by
  have small (S : Finset κ) (hs : S ⊆ I.clusters) (hc : S.card ≤ 1) : I.IsSatisfiable p G S := by
    refine ⟨hs, fun e he hsub => ?_⟩
    have hec := (mem_powersetCard.mp (mem_filter.mp he).1).2
    have := (card_le_card hsub).trans hc
    omega
  obtain ⟨hr, hend⟩ := hrun
  have hinv : I.IsSatisfiable p G A ∧ I.reads.card ≤
      (I.possible p G A).card + (I.conflictDegree p G + 1) * (I.coveredReads A).card := by
    clear hend
    induction hr with
    | refl =>
      refine ⟨small ∅ (empty_subset _) (by simp), le_add_right (card_le_card ?_)⟩
      intro x hx
      obtain ⟨v, hv, hcov⟩ := hall x hx
      refine mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hv, by simp,
        small _ (by simpa) (by simp)⟩, ?_⟩
      simp [newReads, coveredReads, hx, hcov]
    | @tail S T _ step ih =>
      obtain ⟨u, hu, rfl, hbest⟩ := step
      refine ⟨(mem_filter.mp hu).2.2, ih.2.trans ?_⟩
      rw [I.covered_step, Nat.mul_add, ← Nat.add_assoc]
      exact Nat.add_le_add_right (I.loss_bound p G hu hbest) _
  exact ⟨hinv.1, by simpa [possible, hend] using hinv.2⟩

private theorem harmonic_step {n g d : ℕ} (hg : 0 < g) (hgn : g ≤ n) (h : n ≤ d * g) :
    1 + (d : ℚ) * harmonic (n - g) ≤ d * harmonic n := by
  have hn : 0 < (n : ℚ) := by exact_mod_cast hg.trans_le hgn
  have hratio : (1 : ℚ) ≤ d * ((g : ℚ) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn, one_mul]
    exact_mod_cast h
  have hdrop := mul_le_mul_of_nonneg_left (div_le_harmonic_sub hgn le_rfl) (Nat.cast_nonneg d)
  rw [mul_sub] at hdrop
  exact le_sub_iff_add_le.mp (hratio.trans hdrop)

private theorem cover_invariant {A B D : Finset κ} (hd : D ⊆ A)
    (heq : I.coveredReads D = I.coveredReads A)
    (hr : ReflTransGen (I.GreedyStep (I.coverOptions A)) ∅ B) :
    B ⊆ A ∧ (B.card : ℚ) + D.card * harmonic (I.coveredReads A \ I.coveredReads B).card ≤
      D.card * harmonic (I.coveredReads A).card := by
  induction hr with
  | refl => simp [coveredReads]
  | @tail S T _ step ih =>
    obtain ⟨u, hu, rfl, hbest⟩ := step
    obtain ⟨huA, hg⟩ := mem_filter.mp hu
    obtain ⟨huA, huS⟩ := mem_sdiff.mp huA
    have hs := insert_subset huA ih.1
    refine ⟨hs, ?_⟩
    let U := I.coveredReads A \ I.coveredReads S
    have hsub : U ⊆ D.biUnion (I.newReads S) := by
      intro r hr
      obtain ⟨hcov, hn⟩ := mem_sdiff.mp hr
      rw [← heq] at hcov
      obtain ⟨v, hv, hvx⟩ := mem_biUnion.mp hcov
      exact mem_biUnion.mpr ⟨v, hv, mem_sdiff.mpr ⟨hvx, hn⟩⟩
    have hcount : U.card ≤ D.card * (I.newReads S u).card := by
      refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun v hv => ?_)
      rcases (I.newReads S v).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
      · simp [h0]
      have hvS : v ∉ S := fun h => (mem_sdiff.mp hr).2
        (mem_biUnion.mpr ⟨v, h, (mem_sdiff.mp hr).1⟩)
      exact hbest v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd hv, hvS⟩, r, hr⟩)
    have hbefore := card_sdiff_add_card_eq_card
      (show I.coveredReads S ⊆ I.coveredReads A from biUnion_subset_biUnion_of_subset_left _ ih.1)
    have hafter := card_sdiff_add_card_eq_card
      (show I.coveredReads (insert u S) ⊆ I.coveredReads A from
        biUnion_subset_biUnion_of_subset_left _ hs)
    rw [I.covered_step] at hafter
    change U.card + _ = _ at hbefore
    have drop := harmonic_step (card_pos.mpr hg) (by omega) hcount
    rw [show (I.coveredReads A \ I.coveredReads (insert u S)).card =
      U.card - (I.newReads S u).card by omega, card_insert_of_notMem huS, Nat.cast_add,
      Nat.cast_one, add_assoc]
    exact (add_le_add_right drop _).trans ih.2

/-- **Read coverage of greedy maximal satisfiable cluster selection.** For a positive number
`p` of haplotypes assume each read has a covering candidate. In the unit-weight problem the
first phase repeatedly inserts a satisfiable extension of maximum new coverage, even if zero.
A terminal selection exists. Every such `A` is satisfiable and covers at least the number of
reads divided by one plus the maximum number of other candidates sharing a conflict hyperedge.
The inequality is written without division, with maximum zero for no candidates.

The second phase greedily selects from `A` while there is a positive gain. A terminal selection
exists and every result `B` is a satisfiable subset of `A` with the same coverage. Its size is
at most the size of any subcover `D` in `A` times the harmonic number of the covered read count
(zero for no reads), hence at most `1 + log` of that count times the comparison size, with
`log 0 = 0`. Both phases allow arbitrary ties. The weights enter neither choice rule.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler
and S. C. Sahinalp, *Next-generation VariationHunter: combinatorial algorithms for transposon
insertion discovery*, Bioinformatics 26 (2010), i350–i357, Section 4.3 and Theorem 4.2
(not read; unverified). The harmonic form of the second bound is derived here. -/
theorem greedyReadCoverage (hp : 0 < p) (hall : ∀ r ∈ I.reads, ∃ v ∈ I.clusters, I.Covers v r) :
    (∃ A, I.GreedyRun (I.extensions p G) A) ∧
    ∀ A, I.GreedyRun (I.extensions p G) A → I.IsSatisfiable p G A ∧
      I.reads.card ≤ (I.conflictDegree p G + 1) * (I.coveredReads A).card ∧
      (∃ B, I.GreedyRun (I.coverOptions A) B) ∧
      ∀ B, I.GreedyRun (I.coverOptions A) B → B ⊆ A ∧ I.IsSatisfiable p G B ∧
        I.coveredReads B = I.coveredReads A ∧
        ∀ D ⊆ A, I.coveredReads D = I.coveredReads A →
          (B.card : ℚ) ≤ D.card * harmonic (I.coveredReads A).card ∧
          (B.card : ℝ) ≤ D.card * (1 + Real.log (I.coveredReads A).card) := by
  refine ⟨I.run_exists I.clusters _ ?_, ?_⟩
  · intro S u hu
    obtain ⟨h, hn, _⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨h, hn⟩
  intro A hr
  obtain ⟨hs, hbound⟩ := I.first_bound p G hp hall hr
  refine ⟨hs, hbound, I.run_exists A _ (fun _ => filter_subset _ _), ?_⟩
  intro B hB
  have hb := (I.cover_invariant (Subset.refl A) rfl hB.1).1
  have he : I.coveredReads B = I.coveredReads A := by
    refine Subset.antisymm (biUnion_subset_biUnion_of_subset_left _ hb) ?_
    intro r hr
    obtain ⟨u, hu, hru⟩ := mem_biUnion.mp hr
    by_contra hn
    have huB : u ∉ B := fun h => hn (mem_biUnion.mpr ⟨u, h, hru⟩)
    have : u ∈ I.coverOptions A B := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hu, huB⟩, r, mem_sdiff.mpr ⟨hru, hn⟩⟩
    simp [hB.2] at this
  refine ⟨hb, ⟨hb.trans hs.1, SetFamily.isIndependent_of_subset hs.2 hb⟩, he, ?_⟩
  intro D hd hD
  have h : (B.card : ℚ) ≤ D.card * harmonic (I.coveredReads A).card := by
    simpa [he] using (I.cover_invariant hd hD hB.1).2
  have hreal : (B.card : ℝ) ≤ D.card * (harmonic (I.coveredReads A).card : ℝ) := by
    exact_mod_cast h
  exact ⟨h, hreal.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _)
    (Nat.cast_nonneg _))⟩

end Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation.Instance
