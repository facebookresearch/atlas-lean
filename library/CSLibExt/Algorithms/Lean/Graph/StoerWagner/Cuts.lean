/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MaximumAdjacencyOrdering
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weighted cuts and Stoer–Wagner contraction -/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.Graph.StoerWagner

/-- An undirected weighted multigraph is represented by a symmetric natural-number matrix.
Parallel edge weights are added in each entry, and diagonal entries do not cross cuts.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2.

The integer matrix representation is derived here for word-RAM inputs. -/
structure WeightedGraph (V : Type*) where
  weight : V → V → ℕ
  symmetric (a b : V) : weight a b = weight b a

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- A nontrivial cut is a nonempty side with a nonempty complement.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §1. -/
def IsCut (S : Finset V) : Prop := S.Nonempty ∧ (univ \ S).Nonempty

/-- Each edge across the cut is counted once, from its endpoint in `S` to its endpoint outside.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §1. -/
def cutWeight (G : WeightedGraph V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ univ \ S, G.weight u v

/-- A minimum-cut witness is a nontrivial side of weight at most every other nontrivial cut.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §1. -/
def IsGlobalMin (G : WeightedGraph V) (S : Finset V) : Prop :=
  IsCut S ∧ ∀ T, IsCut T → cutWeight G S ≤ cutWeight G T

/-- Passing to real weights gives the pinned cut-capacity definition without changing values.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §§1–2.

Derived here by casting the finite sums. -/
theorem cast_cutWeight (G : WeightedGraph V) (S : Finset V) :
    (cutWeight G S : ℝ) = MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity
      (fun u v => (G.weight u v : ℝ)) S := by
  simp only [cutWeight, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity,
    Nat.cast_sum]

/-- The two sides of an undirected cut have the same weight.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §1. -/
theorem cutWeight_compl (G : WeightedGraph V) (S : Finset V) :
    cutWeight G S = cutWeight G (univ \ S) := by
  exact_mod_cast (show (cutWeight G S : ℝ) = (cutWeight G (univ \ S) : ℝ) by
    rw [cast_cutWeight, cast_cutWeight]
    exact MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity_compl_of_symmetric
      (fun u v => congrArg (fun k : ℕ => (k : ℝ)) (G.symmetric u v)) S)

/-- The original side represented by a cut on the super-vertices of `π`.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1.

Derived here as the finite preimage. -/
def liftCut (π : V → U) (S : Finset U) : Finset V := univ.filter (fun u => π u ∈ S)

private theorem liftCut_compl (π : V → U) (S : Finset U) :
    liftCut π (univ \ S) = univ \ liftCut π S := by
  ext u
  simp [liftCut]

/-- A surjective assignment of original vertices to super-vertices lifts every nontrivial
super-vertex cut to a nontrivial original cut.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1.

Derived here from surjectivity on both sides. -/
theorem isCut_liftCut_iff {π : V → U} (hπ : Function.Surjective π) (S : Finset U) :
    IsCut (liftCut π S) ↔ IsCut S := by
  have h (T : Finset U) : (liftCut π T).Nonempty ↔ T.Nonempty := by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨π u, by simpa [liftCut] using hu⟩
    · rintro ⟨j, hj⟩
      obtain ⟨u, rfl⟩ := hπ j
      exact ⟨u, by simpa [liftCut] using hj⟩
  unfold IsCut
  rw [← liftCut_compl, h, h]

/-- Aggregate every weight between a pair of super-vertices by summing over its two fibers.
The internal weight, if stored on the resulting diagonal, is ignored by cuts.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2.

Derived here for an arbitrary map of vertices. -/
def quotientWeights (G : WeightedGraph V) (π : V → U) : WeightedGraph U where
  weight i j := ∑ u ∈ univ.filter (fun u => π u = i),
    ∑ v ∈ univ.filter (fun v => π v = j), G.weight u v
  symmetric i j := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => G.symmetric u v

/-- Contracting and adding parallel weights preserves the weight of every lifted cut.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1.

Derived here by grouping the two sides by their super-vertex fibers. -/
theorem cutWeight_quotientWeights (G : WeightedGraph V) (π : V → U) (S : Finset U) :
    cutWeight (quotientWeights G π) S = cutWeight G (liftCut π S) := by
  have hf (T : Finset U) (f : V → ℕ) :
      (∑ i ∈ T, ∑ u ∈ univ.filter (fun u => π u = i), f u) = ∑ u ∈ liftCut π T, f u :=
    sum_fiberwise_eq_sum_filter univ T π f
  simp only [cutWeight, quotientWeights, ← liftCut_compl]
  calc
    _ = ∑ i ∈ S, ∑ u ∈ univ.filter (fun u => π u = i),
        ∑ j ∈ univ \ S, ∑ v ∈ univ.filter (fun v => π v = j), G.weight u v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ S, ∑ u ∈ univ.filter (fun u => π u = i),
        ∑ v ∈ liftCut π (univ \ S), G.weight u v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun u _ => hf _ (G.weight u)
    _ = _ := hf _ _

/-- Merge `t` into `s`, keeping the labels of all vertices other than `t`.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2.

Derived here as a map to a subtype with one fewer vertex. -/
def mergeMap (s t : V) (hne : s ≠ t) (x : V) : {v : V // v ≠ t} :=
  if h : x = t then ⟨s, hne⟩ else ⟨x, h⟩

omit [Fintype V] in
private theorem mergeMap_surjective {s t : V} (hne : s ≠ t) :
    Function.Surjective (mergeMap s t hne) := by
  intro v
  refine ⟨v.val, ?_⟩
  apply Subtype.ext
  simp [mergeMap, v.property]

/-- A cut that does not separate the merged vertices is exactly the lift of its restriction
outside `t`. This is the other case in the Stoer–Wagner recurrence.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1. -/
theorem exists_liftCut_eq_of_same_side {s t : V} (hne : s ≠ t) {C : Finset V}
    (hC : IsCut C) (hsame : s ∈ C ↔ t ∈ C) :
    ∃ S : Finset {v : V // v ≠ t}, IsCut S ∧ liftCut (mergeMap s t hne) S = C := by
  let S : Finset {v : V // v ≠ t} := univ.filter (fun v => v.val ∈ C)
  have h : liftCut (mergeMap s t hne) S = C := by
    ext u
    by_cases hu : u = t
    · subst u
      simpa [liftCut, S, mergeMap] using hsame
    · simp [liftCut, S, mergeMap, hu]
  exact ⟨S, (isCut_liftCut_iff (mergeMap_surjective hne) S).mp (h.symm ▸ hC), h⟩

/-- For a maximum-adjacency ordering, the last singleton has weight at most every cut
separating the last two vertices, in either orientation. This reuses the pinned pendent-pair
lemma rather than reproving it for integer weights.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §3, Lemma 3.1. -/
theorem phaseCut_le_of_separates {k : ℕ} (G : WeightedGraph V) (order : Fin (k + 2) ≃ V)
    (s t : V) (hMA : IsMaximumAdjacencyOrdering
      (MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity
        (fun u v => (G.weight u v : ℝ))) order (s, t)) :
    s ≠ t ∧ ∀ S : Finset V, ¬ (s ∈ S ↔ t ∈ S) → cutWeight G {t} ≤ cutWeight G S := by
  have hp := isMaximumAdjacencyOrdering_pendentPair _ order (s, t) hMA
  refine ⟨hp.1, fun S hsep => ?_⟩
  have hcut (T : Finset V) (ht : t ∈ T) (hs : s ∉ T) : cutWeight G {t} ≤ cutWeight G T := by
    have h := hp.2 T ht hs
    rw [← cast_cutWeight, ← cast_cutWeight] at h
    exact_mod_cast h
  by_cases ht : t ∈ S
  · exact hcut S ht (fun hs => hsep ⟨fun _ => ht, fun _ => hs⟩)
  · have hs : s ∈ S := Classical.byContradiction (fun hs =>
        hsep ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩)
    rw [cutWeight_compl G S]
    exact hcut _ (by simp [ht]) (by simp [hs])

/-- One phase solves the global minimization recurrence: every original cut is no lighter
than the phase cut, or is represented exactly in the graph obtained by contracting the pair.
The latter disjunct carries a nontrivial cut, including when the original graph is disconnected.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1,
and §3, Lemma 3.1. -/
theorem phase_or_contracted {k : ℕ} (G : WeightedGraph V) (order : Fin (k + 2) ≃ V)
    (s t : V) (hne : s ≠ t) (hMA : IsMaximumAdjacencyOrdering
      (MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity
        (fun u v => (G.weight u v : ℝ))) order (s, t))
    {C : Finset V} (hC : IsCut C) :
    cutWeight G {t} ≤ cutWeight G C ∨ ∃ S : Finset {v : V // v ≠ t},
      IsCut S ∧ cutWeight (quotientWeights G (mergeMap s t hne)) S = cutWeight G C := by
  by_cases h : s ∈ C ↔ t ∈ C
  · obtain ⟨S, hS, he⟩ := exists_liftCut_eq_of_same_side hne hC h
    exact Or.inr ⟨S, hS, by rw [cutWeight_quotientWeights, he]⟩
  · exact Or.inl ((phaseCut_le_of_separates G order s t hMA).2 C h)

/-- Choose the lighter of the phase's last super-vertex and a stored cut of the contracted
instance, lifting the latter to the original vertices. At two vertices there is no contracted
nontrivial cut, so only the phase candidate remains. Ties keep the phase candidate.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2.

Derived here as one recursive return step. -/
def finishPhase (G : WeightedGraph V) (s t : V) (hne : s ≠ t)
    (rec : Option (Finset {v : V // v ≠ t})) : Finset V :=
  match rec with
  | none => {t}
  | some C =>
    let D := liftCut (mergeMap s t hne) C
    if cutWeight G {t} ≤ cutWeight G D then {t} else D

/-- The recursive return step yields an original minimum cut, provided the contracted answer
is a minimum cut or the contracted graph has no nontrivial cut. This is the full correctness
recurrence for cut witnesses, but does not construct the maximum-adjacency ordering.

Source: M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*, JACM 44(4), 1997, §2, Theorem 2.1,
and §3, Lemma 3.1. -/
theorem isGlobalMin_finishPhase {k : ℕ} (G : WeightedGraph V) (order : Fin (k + 2) ≃ V)
    (s t : V) (hne : s ≠ t) (hMA : IsMaximumAdjacencyOrdering
      (MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity
        (fun u v => (G.weight u v : ℝ))) order (s, t))
    (rec : Option (Finset {v : V // v ≠ t}))
    (hrec : match rec with
      | none => ∀ C : Finset {v : V // v ≠ t}, ¬ IsCut C
      | some C => IsGlobalMin (quotientWeights G (mergeMap s t hne)) C) :
    IsGlobalMin G (finishPhase G s t hne rec) := by
  have ht : IsCut ({t} : Finset V) := ⟨⟨t, by simp⟩, ⟨s, by simp [hne]⟩⟩
  cases rec with
  | none =>
    refine ⟨ht, fun C hC => ?_⟩
    rcases phase_or_contracted G order s t hne hMA hC with h | ⟨D, hD, _⟩
    · exact h
    · exact (hrec D hD).elim
  | some D =>
    let S := liftCut (mergeMap s t hne) D
    have hD : IsGlobalMin (quotientWeights G (mergeMap s t hne)) D := hrec
    have hS : IsCut S := (isCut_liftCut_iff (mergeMap_surjective hne) D).mpr hD.1
    have hcover (C : Finset V) (hC : IsCut C) :
        cutWeight G {t} ≤ cutWeight G C ∨ cutWeight G S ≤ cutWeight G C := by
      rcases phase_or_contracted G order s t hne hMA hC with h | ⟨C', hC', hval⟩
      · exact Or.inl h
      · have hl := hD.2 C' hC'
        rw [cutWeight_quotientWeights, hval] at hl
        exact Or.inr hl
    change IsGlobalMin G (if cutWeight G {t} ≤ cutWeight G S then {t} else S)
    split
    · rename_i h
      refine ⟨ht, fun C hC => ?_⟩
      rcases hcover C hC with h' | h'
      · exact h'
      · exact h.trans h'
    · rename_i h
      refine ⟨hS, fun C hC => ?_⟩
      rcases hcover C hC with h' | h'
      · exact (le_of_not_ge h).trans h'
      · exact h'

end Cslib.Algorithms.Lean.Graph.StoerWagner
