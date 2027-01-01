/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.PositionalIndex
public import CSLibExt.InformationRetrieval.ProximityQueryMatch
public import CSLibExt.InformationRetrieval.SortedPostingsIntersection
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile

/-!
# Positional merge for proximity queries

The positional merge answers a proximity query on two terms from their postings in a positional
index. It intersects the two document lists with the two-pointer merge `intersectPostings`. In
each common document it then goes through the positions of the first term, keeping a window of
the positions of the second term that are within the query's distance.

## Main declarations

* `proximityWindows`: the scan of two position lists that computes the windows.
* `proximityMerge`: the merge of two lists of positional postings.
* `proximityTriples`, `proximityDocuments`: the two outputs read off from the merge.
* `TermListCollection.positionalMerge_answers_proximityQueries`: both outputs are correct on the
  postings of a positional index.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

/-- Scan of two lists of positions with distance `m`. The three list arguments are, in order, the
positions `p` still to handle, the current window, and the entries not yet appended to the
window. Before `p` is handled, the longest prefix of the last list with all entries at most
`p + m` moves to the end of the window. Then the longest prefix of the window with all entries
`q` satisfying `q + m < p`, that is `q < p - m` over the integers, is dropped. The output pairs
each `p`, in the given order, with its window. -/
def proximityWindows (m : ℕ) : List ℕ → List ℕ → List ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | p :: ps, window, rest =>
    let window' := (window ++ rest.takeWhile (· ≤ p + m)).dropWhile (· + m < p)
    (p, window') :: proximityWindows m ps window' (rest.dropWhile (· ≤ p + m))

/-- Positional merge with distance `m` of two lists of positional postings, whose entries pair a
document number with a list of positions. The two document lists are intersected by
`intersectPostings`. Each document `d` of the result is paired with the output of
`proximityWindows` on the positions of `d` in `P₁` and in `P₂`, starting from an empty window.
The positions of `d` are read from the first entry for `d`; they are empty if there is none. -/
def proximityMerge (m : ℕ) (P₁ P₂ : List (ℕ × List ℕ)) : List (ℕ × List (ℕ × List ℕ)) :=
  (intersectPostings (P₁.map Prod.fst) (P₂.map Prod.fst)).ret.map fun d =>
    (d, proximityWindows m ((P₁.lookup d).getD []) [] ((P₂.lookup d).getD []))

/-- The triples `(d, p, q)` output by the positional merge of `P₁` and `P₂` with distance `m`:
one for each document `d` of the merge, each position `p` handled in `d` and each entry `q` of
the window of `p`, in the order of the merge. -/
def proximityTriples (m : ℕ) (P₁ P₂ : List (ℕ × List ℕ)) : List (ℕ × ℕ × ℕ) :=
  (proximityMerge m P₁ P₂).flatMap fun (d, windows) =>
    windows.flatMap fun (p, window) => window.map fun q => (d, p, q)

/-- The documents output by the positional merge of `P₁` and `P₂` with distance `m`: those with
at least one nonempty window, in the order of the merge. -/
def proximityDocuments (m : ℕ) (P₁ P₂ : List (ℕ × List ℕ)) : List ℕ :=
  ((proximityMerge m P₁ P₂).filter fun (_, windows) =>
    windows.any fun (_, window) => !window.isEmpty).map Prod.fst

/-- If every entry of `l` that satisfies `r` is preceded only by entries satisfying `r`, then no
entry of `l.dropWhile r` satisfies `r`. -/
private theorem not_of_mem_dropWhile {α : Type*} {r : α → Bool} {l : List α}
    (h : l.Pairwise fun a b => r b → r a) : ∀ b ∈ l.dropWhile r, ¬ r b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : r a
    · simpa [ha] using ih h.2
    · simpa [ha] using fun b hb => mt (h.1 b hb) ha

/-- Invariant of the scan. If `ps` is nondecreasing, the window followed by the entries not yet
appended is nondecreasing, and every entry of the window is at most `p + m` for every `p` in
`ps`, then the scan pairs each `p` in `ps` with the entries of the window and of `rest` at
distance at most `m` from `p`, in order. -/
private theorem proximityWindows_eq {m : ℕ} {ps window rest : List ℕ}
    (hps : ps.Pairwise (· ≤ ·)) (hqs : (window ++ rest).Pairwise (· ≤ ·))
    (hw : ∀ p ∈ ps, ∀ q ∈ window, q ≤ p + m) :
    proximityWindows m ps window rest =
      ps.map fun p => (p, (window ++ rest).filter fun q => Nat.dist p q ≤ m) := by
  induction ps generalizing window rest with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.pairwise_cons.mp hps
    have hdist (p q : ℕ) : Nat.dist p q ≤ m ↔ p ≤ q + m ∧ q ≤ p + m := by
      unfold Nat.dist
      omega
    simp only [proximityWindows, List.map_cons]
    have hrest : ∀ q ∈ rest.dropWhile (· ≤ p + m), p + m < q := fun q hq => by
      simpa using not_of_mem_dropWhile ((List.pairwise_append.mp hqs).2.1.imp
        fun hab => by simpa using hab.trans) q hq
    set A := window ++ rest.takeWhile (· ≤ p + m)
    -- `A` splits into the dropped entries and the window of `p`.
    have hsplit : window ++ rest = A.takeWhile (· + m < p) ++
        (A.dropWhile (· + m < p) ++ rest.dropWhile (· ≤ p + m)) := by
      rw [← List.append_assoc, List.takeWhile_append_dropWhile, List.append_assoc,
        List.takeWhile_append_dropWhile]
    have hwin : ∀ q ∈ A.dropWhile (· + m < p), p ≤ q + m ∧ q ≤ p + m := fun q hq =>
      ⟨by simpa using not_of_mem_dropWhile ((hqs.sublist
        ((List.takeWhile_sublist _).append_left _)).imp fun hab => by simp; omega) q hq,
      (List.mem_append.mp (List.dropWhile_subset _ hq)).elim (hw p (by simp) q)
        fun hq => by simpa using List.mem_takeWhile_imp hq⟩
    have hold (p' : ℕ) (hp' : p ≤ p') :
        (A.takeWhile (· + m < p)).filter (Nat.dist p' · ≤ m) = [] :=
      List.filter_eq_nil_iff.mpr fun q hq => by
        have : q + m < p := by simpa using List.mem_takeWhile_imp hq
        rw [decide_eq_true_eq, hdist]
        omega
    rw [hsplit] at hqs ⊢
    rw [ih hps (List.pairwise_append.mp hqs).2.1 fun p' hp' q hq =>
      (hwin q hq).2.trans (Nat.add_le_add_right (hp p' hp') m)]
    simp only [List.filter_append _ (_ ++ _)]
    congr 1
    · rw [hold p le_rfl, List.nil_append, List.filter_append, List.filter_eq_self.mpr,
        List.filter_eq_nil_iff.mpr, List.append_nil]
      · exact fun q hq => by simp [hdist, hrest q hq]
      · exact fun q hq => by simp [hdist, hwin q hq]
    · refine List.map_congr_left fun p' hp' => ?_
      rw [hold p' (hp p' hp'), List.nil_append]

/-- For a term type with decidable equality, the positions that the merge reads for document
`d + 1` from the postings of `t` in the positional index of `D` are the one-based positions of
`t` in `D d`, also when `t` does not occur in `D d`. -/
private theorem lookup_positionalIndex {N : ℕ} {α : Type*} [DecidableEq α]
    (D : TermListCollection N α) (t : α) (d : Fin N) :
    ((D.positionalIndex t).lookup (d.val + 1)).getD [] = (D d).findIdxs (· == t) 1 := by
  have hlookup (ds : List (Fin N)) (hd : d ∈ ds) :
      (ds.map fun d => (d.val + 1, (D d).findIdxs (· == t) 1)).lookup (d.val + 1) =
        some ((D d).findIdxs (· == t) 1) := by
    induction ds with grind
  by_cases ht : t ∈ D d
  · rw [TermListCollection.positionalIndex, hlookup _ (by
      simpa [postings, TermListCollection.toCorpus] using ht), Option.getD_some]
  · rw [List.lookup_eq_none_iff.mpr, Option.getD_none, eq_comm, List.findIdxs_eq_nil_iff]
    · exact fun x hx => by simpa using ne_of_mem_of_not_mem hx ht
    · simp only [TermListCollection.positionalIndex, postings, TermListCollection.toCorpus,
        List.mem_map, List.mem_filter, Multiset.mem_coe, decide_eq_true_eq]
      rintro _ ⟨d', ⟨-, hd'⟩, rfl⟩
      simpa [Fin.val_inj] using fun h : d = d' => ht (h ▸ hd')

/-- Closed form of the positional merge on a positional index, for a term type with decidable
equality: it lists the documents containing both terms in increasing order, and pairs each
position of `t₁` with the positions of `t₂` at distance at most `m`. -/
private theorem proximityMerge_positionalIndex {N : ℕ} {α : Type*} [DecidableEq α]
    (D : TermListCollection N α) (t₁ t₂ : α) (m : ℕ) :
    proximityMerge m (D.positionalIndex t₁) (D.positionalIndex t₂) =
      ((List.finRange N).filter fun d => t₁ ∈ D d ∧ t₂ ∈ D d).map fun d =>
        (d.val + 1, ((D d).findIdxs (· == t₁) 1).map fun p =>
          (p, ((D d).findIdxs (· == t₂) 1).filter fun q => Nat.dist p q ≤ m)) := by
  have hpost (t : α) : ((D.positionalIndex t).map Prod.fst).Pairwise (· < ·) := by
    simpa [TermListCollection.positionalIndex, List.pairwise_map] using
      postings_pairwise_lt D.toCorpus t
  have hdocs : (intersectPostings ((D.positionalIndex t₁).map Prod.fst)
      ((D.positionalIndex t₂).map Prod.fst)).ret =
      ((List.finRange N).filter fun d => t₁ ∈ D d ∧ t₂ ∈ D d).map fun d => d.val + 1 := by
    refine (intersectPostings_pairwise_lt (hpost t₁)).eq_of_mem_iff ?_ fun n => ?_
    · rw [List.pairwise_map]
      exact ((List.pairwise_lt_finRange N).filter _).imp fun h => by simpa using h
    · rw [mem_intersectPostings ((hpost t₁).imp le_of_lt) ((hpost t₂).imp le_of_lt)]
      simp only [TermListCollection.positionalIndex, postings, TermListCollection.toCorpus,
        List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, Multiset.mem_coe,
        Function.comp_apply, decide_eq_true_eq, true_and]
      constructor
      · rintro ⟨⟨d, h₁, rfl⟩, d', h₂, h⟩
        obtain rfl : d' = d := Fin.ext (Nat.succ.inj h)
        exact ⟨d', ⟨h₁, h₂⟩, rfl⟩
      · rintro ⟨d, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨⟨d, h₁, rfl⟩, d, h₂, rfl⟩
  rw [proximityMerge, hdocs, List.map_map]
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, lookup_positionalIndex]
  rw [proximityWindows_eq (List.pairwise_findIdxs.imp le_of_lt)
    (List.pairwise_findIdxs.imp le_of_lt) (by simp), List.nil_append]

/-- **Positional merge answers proximity queries.** Let `D` be a collection of `N` term lists
over a term type with decidable equality, let `t₁` and `t₂` be terms, not necessarily distinct,
and let `m` be a positive integer. Run the positional merge with distance `m` on the postings of
`t₁` and `t₂` in the positional index of `D`. Documents and positions are numbered from one:
`D d` has number `d.val + 1`, and `(D d).findIdxs (· == t) 1` lists the positions of `t` in it.

* The triples output by the merge are exactly the `(n, p, q)` for which `n` is the number of a
  document, `p` is a position of `t₁` in it, `q` is a position of `t₂` in it, and
  $\lvert p - q \rvert \le m$. Each triple is listed once.
* The documents output by the merge are exactly the numbers of the documents that match the
  proximity query $t_1 \mathbin{/m} t_2$, in strictly increasing order.

Source: The proof of correctness is derived here. The method is from
[C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(Cambridge University Press, 2008, §2.4.2, Figure 2.12)][manning2008irproximity]
(not read; unverified). -/
theorem TermListCollection.positionalMerge_answers_proximityQueries {N : ℕ} {α : Type*}
    [DecidableEq α] (D : TermListCollection N α) (t₁ t₂ : α) (m : ℕ+) :
    ((proximityTriples m (D.positionalIndex t₁) (D.positionalIndex t₂)).Nodup ∧
      ∀ n p q : ℕ,
        (n, p, q) ∈ proximityTriples m (D.positionalIndex t₁) (D.positionalIndex t₂) ↔
          ∃ d : Fin N, n = d.val + 1 ∧ p ∈ (D d).findIdxs (· == t₁) 1 ∧
            q ∈ (D d).findIdxs (· == t₂) 1 ∧ Nat.dist p q ≤ m) ∧
    (proximityDocuments m (D.positionalIndex t₁) (D.positionalIndex t₂)).Pairwise (· < ·) ∧
      ∀ n : ℕ, n ∈ proximityDocuments m (D.positionalIndex t₁) (D.positionalIndex t₂) ↔
        ∃ d : Fin N, n = d.val + 1 ∧ D.matchesProximityQuery t₁ t₂ m d := by
  simp only [proximityTriples, proximityDocuments, proximityMerge_positionalIndex,
    List.flatMap_map, List.filter_map]
  refine ⟨⟨?_, fun n p q => ?_⟩, ?_, fun n => ?_⟩
  · simp only [List.nodup_flatMap]
    refine ⟨fun d _ => ⟨fun p _ => (List.nodup_findIdxs.filter _).map fun _ _ => by simp, ?_⟩, ?_⟩
    · refine List.nodup_findIdxs.imp fun hne => List.disjoint_left.mpr fun _ h h' => hne ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, -, h⟩ := List.mem_map.mp h'
      exact (congrArg (·.2.1) h).symm
    · refine ((List.nodup_finRange N).filter _).imp fun hne =>
        List.disjoint_left.mpr fun _ h h' => hne ?_
      obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, -, h'⟩ := List.mem_flatMap.mp h'
      obtain ⟨_, -, h⟩ := List.mem_map.mp h'
      exact Fin.ext (Nat.succ.inj (congrArg Prod.fst h)).symm
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and, Prod.mk.injEq, List.mem_findIdxs_iff_getElem_sub_pos, beq_iff_eq]
    constructor
    · rintro ⟨d, -, p, hp, q, ⟨hq, h⟩, rfl, rfl, rfl⟩
      exact ⟨d, rfl, hp, hq, h⟩
    · rintro ⟨d, rfl, hp, hq, h⟩
      exact ⟨d, ⟨hp.2.choose_spec ▸ List.getElem_mem _, hq.2.choose_spec ▸ List.getElem_mem _⟩,
        p, hp, q, ⟨hq, h⟩, rfl, rfl, rfl⟩
  · simp only [List.pairwise_map]
    exact (((List.pairwise_lt_finRange N).filter _).filter _).imp fun h => by simpa using h
  · simp only [List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, Function.comp_apply,
      List.any_map, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
      decide_eq_true_eq, true_and, List.mem_findIdxs_iff_getElem_sub_pos, beq_iff_eq,
      matchesProximityQuery]
    constructor
    · rintro ⟨d, ⟨-, p, ⟨hp, hp', h₁⟩, q, ⟨hq, hq', h₂⟩, h⟩, rfl⟩
      refine ⟨d, rfl, ⟨p - 1, hp'⟩, ⟨q - 1, hq'⟩, h₁, h₂, ?_⟩
      simpa only [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq] using h
    · rintro ⟨d, rfl, p, q, h₁, h₂, h⟩
      exact ⟨d, ⟨⟨h₁ ▸ List.get_mem _ _, h₂ ▸ List.get_mem _ _⟩, p + 1, ⟨by simp, p.isLt, h₁⟩,
        q + 1, ⟨by simp, q.isLt, h₂⟩, h⟩, rfl⟩

end Cslib.InformationRetrieval
