/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1026.lean` (google-deepmind/formal-conjectures, commit
d84b4526a3216805f21a76456e93d47badb13a00):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1026
-/
module

public import MathlibExt.Combinatorics.ErdosProblem1026Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hanani's monotone partition bound

This module proves `MathlibExt.Combinatorics.ErdosProblem1026Wanted.hananiPartition_holds`.
The finite argument uses longest-subsequence lengths and a triangular induction bound.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

section Helpers

variable {n : ℕ}

-- All increasing subsequences whose last index and value are bounded by those at `i`.
private noncomputable def prefixes (x : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact s.powerset.filter fun A => MonotoneOn x ↑A ∧ ∀ a ∈ A, a ≤ i ∧ x a ≤ x i

private noncomputable def rank (x : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  (prefixes x s i).sup Finset.card

private theorem prefix_mem (x : Fin n → ℝ) (s : Finset (Fin n))
    (i : Fin n) (A : Finset (Fin n)) :
    A ∈ prefixes x s i ↔ A ⊆ s ∧ MonotoneOn x ↑A ∧ ∀ a ∈ A, a ≤ i ∧ x a ≤ x i := by
  classical
  simp [prefixes]

private theorem rank_attained (x : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) :
    ∃ A : Finset (Fin n), A ⊆ s ∧ MonotoneOn x ↑A ∧
      (∀ a ∈ A, a ≤ i ∧ x a ≤ x i) ∧ A.card = rank x s i := by
  classical
  have hne : (prefixes x s i).Nonempty :=
    ⟨∅, (prefix_mem x s i ∅).mpr ⟨Finset.empty_subset _, by simp [MonotoneOn], by simp⟩⟩
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup (prefixes x s i) hne Finset.card
  obtain ⟨hAs, hmono, hend⟩ := (prefix_mem x s i A).mp hA
  exact ⟨A, hAs, hmono, hend, he.symm⟩

private theorem rank_pos (x : Fin n → ℝ) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∈ s) : 0 < rank x s i := by
  classical
  have hm : {i} ∈ prefixes x s i := by
    apply (prefix_mem x s i {i}).mpr
    exact ⟨by simpa, by simp [MonotoneOn], by simp⟩
  have h := Finset.le_sup (f := Finset.card) hm
  simpa only [Finset.card_singleton, rank] using (Nat.lt_of_lt_of_le Nat.zero_lt_one h)

private theorem rank_lt (x : Fin n → ℝ) (s : Finset (Fin n))
    (i j : Fin n) (hj : j ∈ s) (hij : i < j) (hx : x i ≤ x j) :
    rank x s i < rank x s j := by
  classical
  obtain ⟨A, hAs, hA, hend, hcard⟩ := rank_attained x s i
  have hjA : j ∉ A := fun h => (not_le_of_gt hij) (hend j h).1
  have hmono : MonotoneOn x ↑(insert j A) := by
    intro a ha b hb hab
    obtain rfl | haA := Finset.mem_insert.mp ha
    · obtain rfl | hbA := Finset.mem_insert.mp hb
      · exact le_rfl
      · exact False.elim ((not_le_of_gt hij) (hab.trans (hend b hbA).1))
    · obtain rfl | hbA := Finset.mem_insert.mp hb
      · exact (hend a haA).2.trans hx
      · exact hA haA hbA hab
  have hm : insert j A ∈ prefixes x s j := by
    apply (prefix_mem x s j (insert j A)).mpr
    refine ⟨Finset.insert_subset hj hAs, hmono, ?_⟩
    intro a ha
    obtain rfl | ha := Finset.mem_insert.mp ha
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(hend a ha).1.trans hij.le, (hend a ha).2.trans hx⟩
  have h := Finset.le_sup (f := Finset.card) hm
  rw [Finset.card_insert_of_notMem hjA, hcard] at h
  exact h

-- Equal longest-subsequence lengths give decreasing blocks.
private theorem increasing_or_cover (x : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ) :
    (∃ A : Finset (Fin n), A ⊆ s ∧ MonotoneOn x ↑A ∧ k < A.card) ∨
      ∃ C : Finset (Finset (Fin n)),
        (∀ A ∈ C, A ⊆ s ∧ AntitoneOn x ↑A) ∧
        (∀ i ∈ s, ∃ A ∈ C, i ∈ A) ∧ C.card ≤ k := by
  classical
  by_cases hlarge : ∃ A : Finset (Fin n), A ⊆ s ∧ MonotoneOn x ↑A ∧ k < A.card
  · exact Or.inl hlarge
  have hbound (i : Fin n) : rank x s i ≤ k := by
    obtain ⟨A, hAs, hA, _, hc⟩ := rank_attained x s i
    by_contra! h
    exact hlarge ⟨A, hAs, hA, hc ▸ h⟩
  let B (r : ℕ) := s.filter fun i => rank x s i = r + 1
  refine Or.inr ⟨(Finset.range k).image B, ?_, ?_, Finset.card_image_le.trans ?_⟩
  · intro A hA
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro i hi j hj hij
    obtain ⟨his, hir⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hjr⟩ := Finset.mem_filter.mp hj
    by_cases he : i = j
    · subst j
      exact le_rfl
    by_contra! hx
    have h := rank_lt x s i j hjs (lt_of_le_of_ne hij he) hx.le
    omega
  · intro i hi
    have hp := rank_pos x s i hi
    refine ⟨B (rank x s i - 1), Finset.mem_image.mpr ⟨rank x s i - 1, ?_, rfl⟩, ?_⟩
    · apply Finset.mem_range.mpr
      have := hbound i
      omega
    · apply Finset.mem_filter.mpr
      exact ⟨hi, by omega⟩
  · exact (Finset.card_range k).le

private theorem finite_cover (x : Fin n → ℝ) (k : ℕ) :
    ∀ s : Finset (Fin n), 2 * s.card < (k + 1) * (k + 2) →
      ∃ C : Finset (Finset (Fin n)),
        (∀ A ∈ C, A ⊆ s ∧ (MonotoneOn x ↑A ∨ AntitoneOn x ↑A)) ∧
        (∀ i ∈ s, ∃ A ∈ C, i ∈ A) ∧ C.card ≤ k := by
  classical
  induction k with
  | zero =>
    intro s hs
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro s hs
    obtain ⟨A, hAs, hA, hsize⟩ | ⟨C, hC, hcov, hcard⟩ :=
      increasing_or_cover x s (k + 1)
    · have hrem : 2 * (s \ A).card < (k + 1) * (k + 2) := by
        have hc := Finset.card_sdiff_add_card_eq_card hAs
        nlinarith
      obtain ⟨C, hC, hcov, hcard⟩ := ih (s \ A) hrem
      refine ⟨insert A C, ?_, ?_, Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ hcard)⟩
      · intro B hB
        obtain rfl | hB := Finset.mem_insert.mp hB
        · exact ⟨hAs, Or.inl hA⟩
        · exact ⟨(hC B hB).1.trans Finset.sdiff_subset, (hC B hB).2⟩
      · intro i hi
        by_cases hiA : i ∈ A
        · exact ⟨A, Finset.mem_insert_self _ _, hiA⟩
        obtain ⟨B, hB, hiB⟩ := hcov i (Finset.mem_sdiff.mpr ⟨hi, hiA⟩)
        exact ⟨B, Finset.mem_insert_of_mem hB, hiB⟩
    · exact ⟨C, fun A hA => ⟨(hC A hA).1, Or.inr (hC A hA).2⟩, hcov, hcard⟩

private theorem partition_of_cover (x : Fin n → ℝ)
    (C : Finset (Finset (Fin n)))
    (hC : ∀ A ∈ C, MonotoneOn x ↑A ∨ AntitoneOn x ↑A)
    (hcov : ∀ i : Fin n, ∃ A ∈ C, i ∈ A) :
    ∃ I : Fin C.card → Finset (Fin n),
      (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
      (Pairwise fun j k => Disjoint (I j) (I k)) ∧
      (Finset.univ : Finset (Fin C.card)).biUnion I = Finset.univ := by
  classical
  choose block hblock hmem using hcov
  let label (i : Fin n) : Fin C.card := C.equivFin ⟨block i, hblock i⟩
  let I (j : Fin C.card) := Finset.univ.filter fun i => label i = j
  have hsub (j : Fin C.card) : (I j : Set (Fin n)) ⊆
      ((C.equivFin.symm j).val : Set (Fin n)) := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hb : block i = (C.equivFin.symm j).val :=
      congrArg Subtype.val (C.equivFin.injective (he.trans (C.equivFin.apply_symm_apply j).symm))
    exact hb ▸ hmem i
  refine ⟨I, ?_, ?_, ?_⟩
  · intro j
    obtain h | h := hC _ (C.equivFin.symm j).property
    · exact Or.inl (h.mono (hsub j))
    · exact Or.inr (h.mono (hsub j))
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro i hij hik
    exact hjk ((Finset.mem_filter.mp hij).2.symm.trans (Finset.mem_filter.mp hik).2)
  · apply Finset.eq_univ_iff_forall.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨label i, Finset.mem_univ _, by simp [I]⟩

end Helpers

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target hananiPartition holds. All
five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of sum >= 1/k). It
gives 1 admissible for all n by padding to the next square with tiny distinct trailing terms
(1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by downward closure
(also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly equal increasing
values have every monotone subsequence sum ~1/k, so no c>1 is admissible. hananiPartition is
Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches upstream verbatim.
Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
public theorem hananiPartition_holds : hananiPartition
    := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro n x _
  let k := Nat.sqrt (2 * n)
  have hk : 2 * (Finset.univ : Finset (Fin n)).card < (k + 1) * (k + 2) := by
    have h := Nat.lt_succ_sqrt (2 * n)
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp [k]
    nlinarith
  obtain ⟨C, hC, hcov, hcard⟩ := finite_cover x k Finset.univ hk
  obtain ⟨I, hmono, hdisj, hunion⟩ := partition_of_cover x C
    (fun A hA => (hC A hA).2) (fun i => hcov i (Finset.mem_univ i))
  refine ⟨C.card, I, hmono, hdisj, hunion, ?_⟩
  calc
    (C.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
    _ ≤ Real.sqrt ((2 * n : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity)]
    _ ≤ (Real.sqrt 2 + ε) * Real.sqrt (n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
