/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedy
public import Mathlib.Data.Finset.Sort
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

open Submodule Module

variable {p : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] (row : ι → Fin p → ℝ)

/-- **Row labels in order of sparsity.** For a family of real $p$-vectors indexed by a finite
linearly ordered type, list all labels in increasing order of the number of nonzero coordinates
of their rows. Break ties by the order on labels. -/
noncomputable def erSpudRowOrder : List ι :=
  let key : ι → ℕ ×ₗ ι := fun x => toLex (hammingNorm (row x), x)
  let _ : LinearOrder ι := LinearOrder.lift' key (fun _ _ h => congrArg (fun k => (ofLex k).2) h)
  (Finset.univ : Finset ι).sort (· ≤ ·)

/-- For a finite linearly ordered set of labels with a real $p$-vector at each label, a list
is the ER-SpUD candidate order exactly when it lists each label once and the pairs
(number of nonzero coordinates, label) are in lexicographic order. -/
theorem erSpudRowOrder_eq_iff (l : List ι) :
    erSpudRowOrder row = l ↔ l.Nodup ∧ (∀ x, x ∈ l) ∧
      l.Pairwise (fun x y => toLex (hammingNorm (row x), x) ≤ toLex (hammingNorm (row y), y)) := by
  let key : ι → ℕ ×ₗ ι := fun x => toLex (hammingNorm (row x), x)
  let _ : LinearOrder ι := LinearOrder.lift' key (fun _ _ h => congrArg (fun k => (ofLex k).2) h)
  constructor
  · rintro rfl
    exact ⟨Finset.sort_nodup _ (· ≤ ·), fun x => (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_univ x), Finset.pairwise_sort _ (· ≤ ·)⟩
  · rintro ⟨hl, hall, hsorted⟩
    have hu : l.toFinset = Finset.univ := by
      ext x
      simp [hall]
    have h := List.toFinset_sort (· ≤ ·) hl
    rw [hu] at h
    exact h.mpr hsorted

variable (S : Finset (Fin p → ℝ)) [LinearOrder S]

open Classical in
/-- **Greedy selection of independent ER-SpUD candidates.** Given a finite set $S$ of real
$p$-vectors, a strict total tie order on $S$ and a target count $n$, start with an empty list.
While fewer than $n$ rows have been selected and candidates remain, remove a row with the fewest
nonzero coordinates, taking the least in the tie order. Append it exactly when it is outside
the real span of the selected rows. The empty list spans $\{0\}$.

Return the rows in append order. The fold leaves the list unchanged once its length reaches
$n$. The definition also accepts inputs of insufficient rank.

Source: D. A. Spielman, H. Wang, and J. Wright,
[Exact Recovery of Sparsely-Used Dictionaries](https://proceedings.mlr.press/v23/spielman12.html),
Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published
proceedings version, Section 5.2, algorithm Greedy, steps 1–2, p. 37.7 (not read; unverified). -/
noncomputable def erSpudGreedyRows (n : ℕ) : List (Fin p → ℝ) :=
  ((erSpudRowOrder (fun x : S => x.val)).map Subtype.val).foldl (fun a x =>
    if a.length < n ∧ x ∉ span ℝ (a.toFinset : Set (Fin p → ℝ)) then a ++ [x] else a) []

open Classical in
/-- **ER-SpUD as a matroid greedy scan.** For any finite set $S$ of real $p$-vectors, tie
order on $S$ and target count $n$, scan the candidates in order of sparsity with ties resolved
by that order. Start with the empty set and accept an enlarged set exactly when it is linearly
independent over the reals and has at most $n$ elements. Filtering the candidate list by the
returned set gives the ER-SpUD output in its original append order. -/
theorem erSpudGreedyRows_eq_filter_matroidGreedyScan (n : ℕ) :
    let q := (erSpudRowOrder (fun x : S => x.val)).map Subtype.val
    let oracle := fun t : Finset (Fin p → ℝ) =>
      decide (t.card ≤ n ∧ LinearIndepOn ℝ id (t : Set (Fin p → ℝ)))
    erSpudGreedyRows S n = q.filter (fun x => x ∈ (matroidGreedyScan oracle ∅ q).ret) := by
  intro q oracle
  let step := fun (a : List (Fin p → ℝ)) (x : Fin p → ℝ) =>
    if a.length < n ∧ x ∉ span ℝ (a.toFinset : Set (Fin p → ℝ)) then a ++ [x] else a
  suffices ∀ l a : List (Fin p → ℝ), (a ++ l).Nodup →
      LinearIndepOn ℝ id (a.toFinset : Set (Fin p → ℝ)) →
      l.foldl step a = a ++ l.filter (fun x => x ∈ (matroidGreedyScan oracle a.toFinset l).ret) by
    have hq : q.Nodup := List.Nodup.map Subtype.val_injective
      ((erSpudRowOrder_eq_iff (fun x : S => x.val) _).mp rfl).1
    simpa [erSpudGreedyRows, q, step] using this q [] (by simpa) (by simp)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro a hd hi
    have ⟨hx, hd'⟩ := List.nodup_cons.mp (List.nodup_middle.mp hd)
    have ⟨ha, hl⟩ := not_or.mp (mt List.mem_append.mpr hx)
    have hx' : x ∉ a.toFinset := by simpa using ha
    -- The next candidate is fresh, so an insertion increases the cardinality by one.
    have test : oracle (insert x a.toFinset) = true ↔
        a.length < n ∧ x ∉ span ℝ (a.toFinset : Set (Fin p → ℝ)) := by
      simp only [oracle, decide_eq_true_eq, Finset.card_insert_of_notMem hx',
        List.toFinset_card_of_nodup hd.of_append_left, Finset.coe_insert,
        linearIndepOn_id_insert (show x ∉ (a.toFinset : Set (Fin p → ℝ)) from hx'), hi, true_and]
      rfl
    rw [List.foldl_cons, matroidGreedyScan, ret_bind]
    by_cases h : oracle (insert x a.toFinset) = true
    · have hkeep := subset_matroidGreedyScan oracle (insert x a.toFinset) l
        (Finset.mem_insert_self x _)
      have hi' := hi.id_insert (test.mp h).2
      have ih' := ih (a ++ [x]) (by simpa using hd) (by simpa using hi')
      simp only [step, ite_eq_left (test.mp h), ite_eq_left h, List.filter_cons, decide_eq_true_eq,
        ite_eq_left hkeep]
      simpa [step] using ih'
    · have hdrop : x ∉ (matroidGreedyScan oracle a.toFinset l).ret := by
        intro hmem
        exact (mem_matroidGreedyScan oracle a.toFinset l hmem).elim hx' hl
      simp only [step, ite_eq_right (mt test.mpr h), ite_eq_right h, List.filter_cons,
        decide_eq_true_eq, ite_eq_right hdrop]
      exact ih a hd' hi

/-- **ER-SpUD selects a full list of independent rows.** Let $n, p \in \mathbb{N}$ and let $S$ be
a finite set of real $p$-vectors whose real span has dimension at least $n$ (which already forces
$n \le p$). For any strict total tie order on $S$, the greedy output has length $n$, has no
repetitions, and is linearly independent over the reals (at $n = 0$ the output is `[]`). The cited
algorithm assumes $1 \le n \le p$; the span-dimension bound alone suffices.

Source: D. A. Spielman, H. Wang, and J. Wright,
[Exact Recovery of Sparsely-Used Dictionaries](https://proceedings.mlr.press/v23/spielman12.html),
Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published
proceedings version, Section 5.2, algorithm Greedy, steps 1–2, p. 37.7 (not read; unverified). -/
theorem erSpudGreedyRows_spec (n : ℕ)
    (hrank : n ≤ finrank ℝ (span ℝ (S : Set (Fin p → ℝ)))) :
    let rows := erSpudGreedyRows S n
    rows.length = n ∧ rows.Nodup ∧ LinearIndepOn ℝ id (rows.toFinset : Set (Fin p → ℝ)) := by
  classical
  let step := fun (a : List (Fin p → ℝ)) (x : Fin p → ℝ) =>
    if a.length < n ∧ x ∉ span ℝ (a.toFinset : Set (Fin p → ℝ)) then a ++ [x] else a
  -- Until the cutoff, each candidate is either still pending or spanned by the current list.
  suffices ∀ l a : List (Fin p → ℝ), a.length ≤ n → a.Nodup →
      LinearIndepOn ℝ id (a.toFinset : Set (Fin p → ℝ)) →
      (a.length < n → ∀ v ∈ S, v ∈ l ∨ v ∈ span ℝ (a.toFinset : Set (Fin p → ℝ))) →
      let out := l.foldl step a
      out.length = n ∧ out.Nodup ∧ LinearIndepOn ℝ id (out.toFinset : Set (Fin p → ℝ)) by
    refine this ((erSpudRowOrder (fun x : S => x.val)).map Subtype.val) [] (by simp)
      (by simp) (by simp) ?_
    intro _ v hv
    have hall := ((erSpudRowOrder_eq_iff (fun x : S => x.val) _).mp rfl).2.1
    exact Or.inl (List.mem_map.mpr ⟨⟨v, hv⟩, hall _, rfl⟩)
  intro l
  induction l with
  | nil =>
    intro a hlen hd hi hcover
    refine ⟨le_antisymm hlen ?_, hd, hi⟩
    by_contra! h
    have sub : span ℝ (S : Set (Fin p → ℝ)) ≤ span ℝ (a.toFinset : Set (Fin p → ℝ)) :=
      span_le.mpr fun v hv => (hcover h v hv).resolve_left (by simp)
    apply h.not_ge
    calc
      n ≤ finrank ℝ (span ℝ (S : Set (Fin p → ℝ))) := hrank
      _ ≤ finrank ℝ (span ℝ (a.toFinset : Set (Fin p → ℝ))) := finrank_mono sub
      _ ≤ a.toFinset.card := finrank_span_finset_le_card _
      _ = a.length := List.toFinset_card_of_nodup hd
  | cons x l ih =>
    intro a hlen hd hi hcover
    rw [List.foldl_cons]
    by_cases h : a.length < n ∧ x ∉ span ℝ (a.toFinset : Set (Fin p → ℝ))
    · simp only [step, ite_eq_left h]
      have hx : x ∉ a := fun hx => h.2 (subset_span (List.mem_toFinset.mpr hx))
      refine ih (a ++ [x]) (by simpa using h.1) ?_ (by simpa using hi.id_insert h.2) ?_
      · rw [List.nodup_append_comm]
        simpa using And.intro hx hd
      intro _ v hv
      rcases hcover h.1 v hv with hmem | hspan
      · rcases List.mem_cons.mp hmem with rfl | hl
        · exact Or.inr (subset_span (by simp))
        · exact Or.inl hl
      · exact Or.inr (span_mono (by simp) hspan)
    · simp only [step, ite_eq_right h]
      refine ih a hlen hd hi ?_
      intro hlt v hv
      rcases hcover hlt v hv with hmem | hspan
      · rcases List.mem_cons.mp hmem with rfl | hl
        · exact Or.inr (by_contra fun hx => h ⟨hlt, hx⟩)
        · exact Or.inl hl
      · exact Or.inr hspan

end Cslib.Algorithms.Lean.TimeM
