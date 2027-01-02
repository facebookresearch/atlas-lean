/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SupportTreeRanking
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the linear-delay ranking of support trees

Two networks with two support trees each are ranked: one whose choice lies on a path of four arcs,
and one whose choice lies on a cycle of four arcs. On both, the program of the theorem prints the
heavier tree first and then the other one, within the stated number of steps. On the path network with equal weights,
it prints them in the order of their local ranking numbers.
-/

namespace DomainsTest.Biology.Phylogenetics.SupportTreeRanking

open WantedExt.Biology.SupportTreeRankingWanted

section General

variable {n m : ℕ} {a : Fin m → Fin (n + 1) × Fin (n + 1)}

/-- Arc arrays whose arcs all increase the vertex number are acyclic. -/
private theorem acyclic_of_lt (h : ∀ i, (a i).1 < (a i).2) : (networkGraph a).IsAcyclic := by
  have key : ∀ u v, Relation.TransGen (networkGraph a).Adj u v → u < v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨i, -, hi⟩ := h1; simpa [hi] using h i
    | tail _ h1 ih => obtain ⟨i, -, hi⟩ := h1; exact ih.trans (by simpa [hi] using h i)
  exact fun v hv => lt_irrefl v (key v v hv)

/-- A decidable form of being a support tree, for increasing arc arrays with root `0`. -/
private def Check (a : Fin m → Fin (n + 1) × Fin (n + 1)) (S : Finset (Fin m)) : Prop :=
  (∀ v, v ≠ 0 → ∃ i ∈ S, (a i).2 = v) ∧
    (∀ i ∈ S, ∀ j ∈ S, (a i).2 = (a j).2 → (a i).1 = (a j).1) ∧ ∀ i, ∃ j ∈ S, (a j).1 = (a i).1

private instance (S : Finset (Fin m)) : Decidable (Check a S) := by unfold Check; infer_instance

private theorem support_iff_check (h : ∀ i, (a i).1 < (a i).2) (S : Finset (Fin m)) :
    IsSupportTree a 0 S ↔ Check a S := by
  constructor
  · rintro ⟨⟨-, -, htree, -⟩, hleaf⟩
    refine ⟨fun v hv => ?_, fun i hi j hj hij => ?_, fun i => ?_⟩
    · obtain ⟨u, ⟨i, hi, hiu⟩, -⟩ := htree v hv
      exact ⟨i, hi, by rw [hiu]⟩
    · have h0 : (a i).2 ≠ 0 := (Fin.pos_of_ne_zero (h i).ne_bot).ne'
      exact (htree (a i).2 h0).unique ⟨i, hi, rfl⟩ ⟨j, hj, by rw [hij]⟩
    · by_contra hc
      push Not at hc
      have h1 : (a i).1 ∈ (arcGraph a S).leaves := by
        rw [Digraph.mem_leaves]
        rintro w ⟨j, hj, hjw⟩
        exact hc j hj (by rw [hjw])
      rw [hleaf, Digraph.mem_leaves] at h1
      exact h1 (a i).2 ⟨i, Finset.mem_univ i, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Digraph.isRootedTree_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro u ⟨i, -, hi⟩
      have := h i
      rw [hi] at this
      exact absurd this (Fin.not_lt_zero u)
    · intro v hv
      obtain ⟨i, hi, hiv⟩ := h1 v hv
      refine ⟨(a i).1, ⟨i, hi, by rw [← hiv]⟩, ?_⟩
      rintro u ⟨j, hj, hju⟩
      have := h2 j hj i hi (by rw [hju, hiv])
      rwa [hju] at this
    · intro v
      induction v using WellFoundedLT.induction with
      | _ v ih =>
        by_cases hv : v = 0
        · rw [hv]
        · obtain ⟨i, hi, hiv⟩ := h1 v hv
          exact (ih (a i).1 (hiv ▸ h i)).tail ⟨i, hi, by rw [← hiv]⟩
    · ext v
      rw [Digraph.mem_leaves, Digraph.mem_leaves]
      constructor
      · rintro h4 w ⟨i, -, hi⟩
        obtain ⟨j, hj, hji⟩ := h3 i
        have hjv : (a j).1 = v := by rw [hji, hi]
        exact h4 (a j).2 ⟨j, hj, by rw [← hjv]⟩
      · rintro h4 w ⟨i, -, hi⟩
        exact h4 w ⟨i, Finset.mem_univ i, hi⟩

variable {r : Fin (n + 1)} {w : Fin m → ℝ} {S T : Finset (Fin m)}

/-- With exactly two support trees of different likelihoods, the ranking is forced. -/
private theorem topTwo_eq (hST : ∀ U, IsSupportTree a r U ↔ U = S ∨ U = T)
    (hlt : likelihood w T < likelihood w S) {L : List (Finset (Fin m))}
    (hL : IsTopK a r w 2 L) : L = [S, T] := by
  obtain ⟨hlen, ⟨hnd, htree⟩, hpw, -⟩ := hL
  match L, hlen with
  | [U, V], _ =>
    have hUV : U ≠ V := by simpa using hnd
    have hr : RanksBefore a r w U V := by simpa using hpw
    rcases (hST U).1 (htree U (by simp)) with rfl | rfl <;>
      rcases (hST V).1 (htree V (by simp)) with rfl | rfl
    · exact absurd rfl hUV
    · rfl
    · rcases hr with hr | ⟨hr, -⟩
      · exact absurd hr hlt.le.not_gt
      · exact absurd hr hlt.ne
    · exact absurd rfl hUV

/-- The first of two support trees of different likelihoods is the heavier one. -/
private theorem topOne_eq (hST : ∀ U, IsSupportTree a r U ↔ U = S ∨ U = T)
    (hlt : likelihood w T < likelihood w S) {L : List (Finset (Fin m))}
    (hL : IsTopK a r w 1 L) : L = [S] := by
  obtain ⟨hlen, ⟨-, htree⟩, -, hrest⟩ := hL
  match L, hlen with
  | [U], _ =>
    rcases (hST U).1 (htree U (by simp)) with rfl | rfl
    · rfl
    · have hne : S ≠ U := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      rcases hrest U (by simp) S ((hST S).2 (Or.inl rfl)) (by simpa using hne) with hr | ⟨hr, -⟩
      · exact absurd hr hlt.le.not_gt
      · exact absurd hr hlt.ne

private theorem card_supportTrees (hST : ∀ U, IsSupportTree a r U ↔ U = S ∨ U = T) (hne : S ≠ T) :
    (supportTrees a r).card = 2 := by
  have : supportTrees a r = {S, T} := by
    ext U
    simp [supportTrees, hST]
  rw [this, Finset.card_pair hne]

/-- The tokens printed for a tree, read off a sorted list of its arcs. -/
private theorem tokens_eq {l l' : List (Fin m)} (hS : l.toFinset = S) (hT : l'.toFinset = T)
    (hl : l.Nodup ∧ l.Pairwise (· ≤ ·)) (hl' : l'.Nodup ∧ l'.Pairwise (· ≤ ·)) :
    outputTokens [S, T] =
      l.map (fun i => some i.val) ++ [none] ++ (l'.map (fun i => some i.val) ++ [none]) := by
  subst hS hT
  simp [outputTokens, (List.toFinset_sort (· ≤ ·) hl.1).2 hl.2,
    (List.toFinset_sort (· ≤ ·) hl'.1).2 hl'.2]

/-- Uniform specification for two-tree networks: `(P, C)` prints both trees in order, the first
within `C * m` steps and the second within a further `C * m` steps, with `2 * m ≤ C * t`. -/
private def IsUniformTwoRanker (P : List RankingInstr) (C : ℕ) : Prop :=
  0 < C ∧
    ∀ (n m x : ℕ) (a : Fin m → Fin (n + 1) × Fin (n + 1)) (r : Fin (n + 1))
      (label : Fin x → Fin (n + 1)) (S T : Finset (Fin m)) (w : Fin m → ℝ),
      IsBinaryNetwork a r label → (∀ U, IsSupportTree a r U ↔ U = S ∨ U = T) →
      (∀ i, 0 < w i ∧ w i ≤ 1) → likelihood w T < likelihood w S →
      ∃ s t, s ≤ C * m ∧ s < t ∧ t ≤ s + C * m ∧ 2 * m ≤ C * t ∧
        (rankingRun P (networkInput a r) w s).outputRev.reverse = outputTokens [S] ∧
        (rankingRun P (networkInput a r) w t).outputRev.reverse = outputTokens [S, T]

/-- One uniform program ranks every two-tree network, printing the first tree within `C * m`
steps and the second within a further `C * m` steps, while needing at least `2 * m / C` steps. -/
private theorem prints_two : ∃ (P : List RankingInstr) (C : ℕ), IsUniformTwoRanker P C := by
  obtain ⟨P, _, C, hC, h⟩ := exists_linearDelay_supportTreeRanking
  refine ⟨P, C, hC, ?_⟩
  intro n m x a r label S T w hN hST hw hlt
  have hne : S ≠ T := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨-, h2⟩ := h (n + 1) m x a r label hN ⟨S, (hST S).2 (Or.inl rfl)⟩ w hw
  obtain ⟨⟨L, hL, time, hc, -, hd⟩, -, hlow⟩ := h2 2 (card_supportTrees hST hne).ge
  obtain rfl := topTwo_eq hST hlt hL
  obtain ⟨h0, hmono, hout, -, -⟩ := hc
  have hd0 := hd 0
  have hd1 := hd 1
  refine ⟨time 1, time 2, ?_, hmono (show (1 : Fin 3) < 2 by decide), hd1, ?_, hout 1, hout 2⟩
  · have e : time (Fin.castSucc 0) = 0 := h0
    rw [e, Nat.zero_add] at hd0
    exact hd0
  · exact hlow P (time 2) [S, T] hL.2.1 rfl (hout 2)

end General

section Path

/-- A network with one reticulation: the arcs `3, 2, 4, 5` form a zig-zag path along which one of
the arcs `2` and `4` into the reticulation `3` is left out. -/
private def pathArcs : Fin 7 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6)]

private theorem pathArcs_binary : IsBinaryNetwork pathArcs 0 ![4, 5, 6] :=
  ⟨by decide, acyclic_of_lt (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem pathArcs_support (U : Finset (Fin 7)) :
    IsSupportTree pathArcs 0 U ↔ U = {0, 1, 2, 3, 5, 6} ∨ U = {0, 1, 3, 4, 5, 6} := by
  rw [support_iff_check (by decide)]
  revert U
  decide +kernel

/-- Weights that prefer the arc `2` to the arc `4`. -/
private noncomputable def pathWeight : Fin 7 → ℝ := ![1, 1 / 2, 1 / 2, 1, 1 / 3, 1, 1]

private theorem pathWeight_mem (i : Fin 7) : 0 < pathWeight i ∧ pathWeight i ≤ 1 := by
  fin_cases i <;> norm_num [pathWeight]

private theorem pathWeight_lt :
    likelihood pathWeight {0, 1, 3, 4, 5, 6} < likelihood pathWeight {0, 1, 2, 3, 5, 6} := by
  norm_num [likelihood, pathWeight, Finset.prod_insert]

/-- The tree with the arc `2` ranks first. -/
example {L : List (Finset (Fin 7))} (hL : IsTopK pathArcs 0 pathWeight 1 L) :
    L = [{0, 1, 2, 3, 5, 6}] :=
  topOne_eq pathArcs_support pathWeight_lt hL

/-- A uniform ranking program prints the arcs of the two path trees one after the other. -/
example : ∃ (P : List RankingInstr) (C t : ℕ),
    IsUniformTwoRanker P C ∧ t ≤ 2 * (C * 7) ∧ 2 * 7 ≤ C * t ∧
    (rankingRun P (networkInput pathArcs 0) pathWeight t).outputRev.reverse =
      [some 0, some 1, some 2, some 3, some 5, some 6, none,
        some 0, some 1, some 3, some 4, some 5, some 6, none] := by
  obtain ⟨P, C, hU⟩ := prints_two
  obtain ⟨s, t, h1, -, h3, h4, -, h6⟩ := hU.2 6 7 3 pathArcs 0 _ _ _ pathWeight pathArcs_binary
    pathArcs_support pathWeight_mem pathWeight_lt
  refine ⟨P, C, t, hU, by omega, h4, h6.trans ?_⟩
  exact tokens_eq (l := [0, 1, 2, 3, 5, 6]) (l' := [0, 1, 3, 4, 5, 6]) (by decide) (by decide)
    (by decide) (by decide)

/-- With equal weights the likelihoods tie. The program still prints both trees, in the order that
the local ranking numbers give. -/
example : ∃ (P : List RankingInstr) (C t : ℕ) (U V : Finset (Fin 7)), t ≤ C * 2 * 7 ∧
    ((U = {0, 1, 2, 3, 5, 6} ∧ V = {0, 1, 3, 4, 5, 6}) ∨
      (U = {0, 1, 3, 4, 5, 6} ∧ V = {0, 1, 2, 3, 5, 6})) ∧
    List.Lex (· < ·) (localRankVector pathArcs 0 (fun _ => 1) U)
      (localRankVector pathArcs 0 (fun _ => 1) V) ∧
    (rankingRun P (networkInput pathArcs 0) (fun _ : Fin 7 => (1 : ℝ)) t).outputRev.reverse =
      outputTokens [U, V] := by
  obtain ⟨P, _, C, -, h⟩ := exists_linearDelay_supportTreeRanking
  obtain ⟨-, h2⟩ := h 7 7 3 pathArcs 0 _ pathArcs_binary
    ⟨_, (pathArcs_support _).2 (Or.inl rfl)⟩ (fun _ => 1) (by norm_num)
  obtain ⟨⟨L, ⟨hlen, ⟨hnd, htree⟩, hpw, -⟩, time, hc, ht, -⟩, -⟩ :=
    h2 2 (card_supportTrees pathArcs_support (by decide)).ge
  match L, hlen with
  | [U, V], _ =>
    have hUV : U ≠ V := by simpa using hnd
    have hr : RanksBefore pathArcs 0 (fun _ => 1) U V := by simpa using hpw
    have hlex := (hr.resolve_left (by simp [likelihood])).2
    refine ⟨P, C, time (Fin.last _), U, V, ht, ?_, hlex, ?_⟩
    · rcases (pathArcs_support U).1 (htree U (by simp)) with hU | hU <;>
        rcases (pathArcs_support V).1 (htree V (by simp)) with hV | hV
      · exact absurd (hU.trans hV.symm) hUV
      · exact Or.inl ⟨hU, hV⟩
      · exact Or.inr ⟨hU, hV⟩
      · exact absurd (hU.trans hV.symm) hUV
    · have := hc.2.2.1 (Fin.last _)
      rwa [Fin.val_last, List.take_length] at this

end Path

section Cycle

/-- A network with two reticulations that have the same two parents: the arcs `2, 3, 5, 4` form a
zig-zag cycle, on which a support tree contains every second arc. -/
private def cycleArcs : Fin 8 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 6)]

private theorem cycleArcs_binary : IsBinaryNetwork cycleArcs 0 ![5, 6] :=
  ⟨by decide, acyclic_of_lt (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem cycleArcs_support (U : Finset (Fin 8)) :
    IsSupportTree cycleArcs 0 U ↔ U = {0, 1, 3, 4, 6, 7} ∨ U = {0, 1, 2, 5, 6, 7} := by
  rw [support_iff_check (by decide)]
  revert U
  decide +kernel

/-- Weights that prefer the arcs `3` and `4` to the arcs `2` and `5`. -/
private noncomputable def cycleWeight : Fin 8 → ℝ := ![1, 1, 1, 1 / 2, 1 / 2, 1 / 5, 1, 1]

private theorem cycleWeight_mem (i : Fin 8) : 0 < cycleWeight i ∧ cycleWeight i ≤ 1 := by
  fin_cases i <;> norm_num [cycleWeight]

private theorem cycleWeight_lt :
    likelihood cycleWeight {0, 1, 2, 5, 6, 7} < likelihood cycleWeight {0, 1, 3, 4, 6, 7} := by
  norm_num [likelihood, cycleWeight, Finset.prod_insert]

/-- A uniform ranking program prints the arcs of the two cycle trees one after the other. -/
example : ∃ (P : List RankingInstr) (C t : ℕ),
    IsUniformTwoRanker P C ∧ t ≤ 2 * (C * 8) ∧ 2 * 8 ≤ C * t ∧
    (rankingRun P (networkInput cycleArcs 0) cycleWeight t).outputRev.reverse =
      [some 0, some 1, some 3, some 4, some 6, some 7, none,
        some 0, some 1, some 2, some 5, some 6, some 7, none] := by
  obtain ⟨P, C, hU⟩ := prints_two
  obtain ⟨s, t, h1, -, h3, h4, -, h6⟩ := hU.2 6 8 2 cycleArcs 0 _ _ _ cycleWeight cycleArcs_binary
    cycleArcs_support cycleWeight_mem cycleWeight_lt
  refine ⟨P, C, t, hU, by omega, h4, h6.trans ?_⟩
  exact tokens_eq (l := [0, 1, 3, 4, 6, 7]) (l' := [0, 1, 2, 5, 6, 7]) (by decide) (by decide)
    (by decide) (by decide)

/-- Without a ranking, both support trees are also listed in a number of steps linear in the
output, and every support tree of this network contains a fixed fraction of its eight arcs. -/
example : ∃ (P : List RankingInstr) (C : ℕ), (∀ U, IsSupportTree cycleArcs 0 U → 8 ≤ C * U.card) ∧
    ∃ (L : List (Finset (Fin 8))) (t : ℕ), L.length = 2 ∧ IsListing cycleArcs 0 L ∧
      t ≤ C * 2 * 8 ∧
      (rankingRun P (networkInput cycleArcs 0) cycleWeight t).outputRev.reverse =
        outputTokens L := by
  obtain ⟨_, P, C, -, h⟩ := exists_linearDelay_supportTreeRanking
  obtain ⟨h1, h2⟩ := h 7 8 2 cycleArcs 0 _ cycleArcs_binary
    ⟨_, (cycleArcs_support _).2 (Or.inl rfl)⟩ cycleWeight cycleWeight_mem
  obtain ⟨-, ⟨L, hL, hlist, time, hc, ht⟩, -⟩ :=
    h2 2 (card_supportTrees cycleArcs_support (by decide)).ge
  refine ⟨P, C, h1, L, time (Fin.last _), hL, hlist, ht, ?_⟩
  have := hc.2.2.1 (Fin.last _)
  rwa [Fin.val_last, List.take_length] at this

end Cycle

end DomainsTest.Biology.Phylogenetics.SupportTreeRanking
