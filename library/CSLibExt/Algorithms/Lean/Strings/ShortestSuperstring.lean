/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.StringOverlap
public import CSLibExt.Bioinformatics.Assembly.SuperstringRepeats
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sort

/-!
# Shortest common superstrings from maximum-overlap orderings

For finite words over an alphabet with decidable equality, remove duplicate and contained
constraints. A permutation of the survivors spells a common superstring by saving the
longest suffix/prefix overlap at each consecutive pair. Ordering occurrences in an
arbitrary competitor gives the converse length bound. Optimization is over a path:
there is no last-to-first overlap, and reversal is not a permitted word operation.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ShortestSuperstring

open Cslib.Bioinformatics.Assembly.StringOverlap
open Cslib.Bioinformatics.Assembly.SuperstringRepeats

variable {α : Type*} [DecidableEq α]

/-- **Substring-maximal constraints.** Keep one copy of each input word that is not a
contiguous substring of a strictly longer input word. Multiplicities do not encode a
requirement to appear at different positions.

Source: Englert, Matsakis and Veselý, [§2, p. 2](https://arxiv.org/pdf/2111.03968v1#page=2),
for substring elimination on a set of at least two strings. The list formulation also removes
duplicates and covers empty and singleton inputs. -/
def reduced (input : List (List α)) : List (List α) :=
  input.dedup.filter fun x => !(input.any fun y => decide (x <:+: y ∧ x.length < y.length))

private theorem mem_reduced {x : List α} {input : List (List α)} : x ∈ reduced input ↔
    x ∈ input ∧ ∀ y ∈ input, x <:+: y → y.length ≤ x.length := by
  simp [reduced, ← Bool.not_eq_true, List.any_eq_true]

private theorem dominates {x : List α} {input : List (List α)} (hx : x ∈ input) :
    ∃ y ∈ reduced input, x <:+: y := by
  let cand := input.filter (fun y => decide (x <:+: y))
  have self : x ∈ cand := List.mem_filter.mpr ⟨hx,by simp⟩
  have non := List.ne_nil_of_mem self
  let y := cand.maxOn List.length non
  obtain ⟨original,sub⟩ := List.mem_filter.mp (show y ∈ cand from List.maxOn_mem)
  have xy : x <:+: y := of_decide_eq_true sub
  refine ⟨y,mem_reduced.mpr ⟨original,?_⟩,xy⟩
  intro z hz yz; exact List.le_apply_maxOn_of_mem (f := List.length)
    (List.mem_filter.mpr ⟨hz,decide_eq_true (xy.trans yz)⟩ : z ∈ cand)

/-- **Pruning preserves every common superstring.** A word covers the original input
exactly when it covers all substring-maximal survivors. This includes the empty word
and an empty input list.

Source: Englert, Matsakis and Veselý, [§2, p. 2](https://arxiv.org/pdf/2111.03968v1#page=2). -/
theorem common_reduced_iff (input : List (List α)) (w : List α) :
    IsCommonSuperstring (reduced input).toFinset w ↔ IsCommonSuperstring input.toFinset w := by
  constructor
  · intro h x hx; obtain ⟨y,hy,sub⟩ := dominates (List.mem_toFinset.mp hx)
    exact sub.trans (h _ (List.mem_toFinset.mpr hy))
  · intro h x hx; exact h _ (List.mem_toFinset.mpr (mem_reduced.mp (List.mem_toFinset.mp hx)).1)

private theorem noncontain {x y : List α} {input : List (List α)} (hx : x ∈ reduced input)
    (hy : y ∈ reduced input) (ne : x ≠ y) : ¬ x <:+: y := by
  intro inf
  have same := le_antisymm inf.length_le ((mem_reduced.mp hx).2 _ (mem_reduced.mp hy).1 inf)
  obtain ⟨a,b,eq⟩ := inf; have len := congrArg List.length eq
  simp only [List.length_append] at len
  obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
  obtain rfl : b = [] := List.length_eq_zero_iff.mp (by omega)
  exact ne (by simpa using eq)

/-- **Overlap weight of a word ordering.** Sum the greatest suffix/prefix overlap of
each word with its immediate successor. Equal adjacent words save their full length here.
The empty and singleton orders have weight zero.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3),
for directed overlaps of distinct words. The paper uses a proper self-overlap; that convention
does not enter a permutation of the distinct survivors. -/
def score : List (List α) → ℕ
  | a :: b :: rest => overlap a b + score (b :: rest)
  | _ => 0

/-- **Spell an ordering along consecutive maximum overlaps.** Before the next word,
write only the prefix of the current word outside their overlap; write the last word
in full. The overlap is directed and is computed by `StringOverlap.overlap`.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3),
for spelling a simple directed path. On an arbitrary list, adjacent equal words here overlap
fully rather than by the source’s proper self-overlap. -/
def spell : List (List α) → List α
  | [] => []
  | [a] => a
  | a :: b :: rest => a.take (a.length - overlap a b) ++ spell (b :: rest)

private theorem prefix_spell (a : List α) (l : List (List α)) : a <+: spell (a :: l) := by
  induction l generalizing a with
  | nil => exact List.prefix_rfl
  | cons b l ih =>
    obtain ⟨tail,eq⟩ := ih b
    let k := overlap a b
    have join : a.take (a.length - k) ++ b = merge a b := by
      unfold merge; nth_rw 1 [← List.take_append_drop k b]; rw [← List.append_assoc,
        ← (overlap_match a b).2.2, List.take_append_drop]
    have pre : a <+: merge a b := ⟨b.drop (overlap a b), rfl⟩
    obtain ⟨endPart, val⟩ := pre
    refine ⟨endPart ++ tail, ?_⟩
    rw [spell,← eq]
    simpa only [List.append_assoc] using congrArg (· ++ tail) (val.trans join.symm)

private theorem contains_spell (l : List (List α)) (x : List α) (h : x ∈ l) : x <:+: spell l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (prefix_spell x l).isInfix
    · cases l with
      | nil => simp at h
      | cons b t => exact (ih h).trans (List.suffix_append _ _).isInfix

/-- **Length plus savings equals total input length for a fixed path.** Each adjacent
pair contributes its overlap to the savings, and all remaining characters occur in the
spelled word. This identity allows repeated words, using full overlap for equal neighbors.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3). -/
theorem length_add_score (l : List (List α)) :
    (spell l).length + score l = (l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [spell,score]
    | cons b rest =>
      have le := overlap_le_left a b
      simp only [spell,score,List.length_append,List.length_take,List.map_cons,List.sum_cons] at *
      omega

-- The occurrence lower bound: in any superstring, consecutive starts of distinct
-- reduced constraints must be separated by at least the length of the first
-- word's nonoverlapping prefix.
private abbrev AtPos (w x : List α) (i : ℕ) :=
  i + x.length ≤ w.length ∧ ∀ m, m < x.length → w[i + m]? = x[m]?

omit [DecidableEq α] in
private theorem occurrence {x w : List α} (h : x <:+: w) : ∃ i, AtPos w x i := by
  obtain ⟨i,bound,get⟩ := List.infix_iff_getElem?.mp h
  refine ⟨i,by omega,fun m hm => ?_⟩
  rw [Nat.add_comm, get m hm, List.getElem?_eq_getElem hm]

private theorem gap {w x y : List α} {i j : ℕ} (hx : AtPos w x i) (hy : AtPos w y j)
    (start : i ≤ j) (distinct : ¬y <:+: x) : x.length - overlap x y ≤ j - i := by
  let d := j - i
  have shift : i + d = j := by dsimp [d]; omega
  by_cases separate : x.length ≤ d
  · omega
  have endOrder : x.length - d ≤ y.length := by
    by_contra! short
    apply distinct; apply List.infix_iff_getElem?.mpr
    refine ⟨d,by omega, fun k hk => ?_⟩
    have kx : d + k < x.length := by omega
    have readX := hx.2 (d + k) kx
    have readY := hy.2 k hk
    rw [← Nat.add_assoc,shift] at readX
    simpa only [Nat.add_comm k d, List.getElem?_eq_getElem hk] using readX.symm.trans readY
  let k := x.length - d
  have kd : x.length - k = d := by dsimp [k]; omega
  have matchLen : OverlapMatch x y k := by
    refine ⟨Nat.sub_le ..,endOrder,?_⟩
    rw [kd]; apply List.ext_getElem?; intro m
    by_cases hm : m < k
    · have inside : d + m < x.length := by dsimp [k] at hm; omega
      have readX := hx.2 (d + m) inside; rw [← Nat.add_assoc,shift] at readX
      have readY := hy.2 m (hm.trans_le endOrder)
      simp only [List.getElem?_drop, List.getElem?_take, hm, ↓reduceIte]
      exact readX.symm.trans readY
    · have past : x.length ≤ d + m := by dsimp [k] at hm; omega
      simp [List.getElem?_drop,hm,List.getElem?_eq_none past]
  have bound := overlap_ge_of_match x y k matchLen; dsimp [k,d] at *; omega

private theorem ordered_bound {w a : List α} (p : List α → ℕ) (rest : List (List α))
    (placed : ∀ x ∈ a :: rest, AtPos w x (p x))
    (ordered : (a :: rest).Pairwise fun x y => p x ≤ p y)
    (free : (a :: rest).Pairwise fun x y => ¬y <:+: x) :
    p a + (spell (a :: rest)).length ≤ w.length := by
  induction rest generalizing a with
  | nil => exact (placed a List.mem_cons_self).1
  | cons b l ih =>
    have tail {x} (h : x ∈ b :: l) := List.mem_cons_of_mem a h
    have g := gap (placed a List.mem_cons_self) (placed b (tail List.mem_cons_self))
      ((List.pairwise_cons.mp ordered).1 _ List.mem_cons_self)
      ((List.pairwise_cons.mp free).1 _ List.mem_cons_self)
    have step := (List.pairwise_cons.mp ordered).1 _ List.mem_cons_self
    have bound := ih (a := b) (fun x h => placed x (tail h)) (List.pairwise_cons.mp ordered).2
      (List.pairwise_cons.mp free).2
    change p a + (a.take (a.length - overlap a b) ++ spell (b :: l)).length ≤ _
    rw [List.length_append,List.length_take]; omega

/-- **A competing superstring yields an ordering at least as short.** For any word containing
every input as a contiguous substring, some permutation of the reduced input spells a word
no longer than that competitor. The competitor itself need not be a path spelling.

Source: Englert, Matsakis and Veselý, [§2, pp. 2–3](https://arxiv.org/pdf/2111.03968v1#page=3),
for the substring-free overlap-path representation. The occurrence bound is proved here. -/
theorem exists_order_le {input : List (List α)} {w : List α}
    (common : IsCommonSuperstring input.toFinset w) :
    ∃ l, l.Perm (reduced input) ∧ (spell l).length ≤ w.length := by
  classical
  let R := reduced input
  have occurrences (x : List α) : ∃ i, x ∈ R → AtPos w x i := by
    by_cases h : x ∈ R
    · have sub := ((common_reduced_iff input w).mpr common) _ (List.mem_toFinset.mpr h)
      obtain ⟨i,hi⟩ := occurrence sub
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hx => (h hx).elim⟩
  choose pos good using occurrences
  let cmp (x y : List α) := decide (pos x ≤ pos y)
  let l := R.mergeSort cmp
  have perm : l.Perm R := List.mergeSort_perm _ _
  have sorted : l.Pairwise fun x y => pos x ≤ pos y := by
    have law := List.pairwise_mergeSort (le := cmp)
      (fun x y z h₁ h₂ => by
        simpa [cmp] using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
      (fun x y => by simpa [cmp] using le_total (pos x) (pos y)) R
    simpa [l,cmp] using law
  have nd : l.Nodup := perm.nodup_iff.mpr (List.Nodup.filter _ (List.nodup_dedup _))
  have free : l.Pairwise fun x y => ¬y <:+: x := nd.imp_of_mem fun hx hy ne =>
    noncontain (perm.mem_iff.mp hy) (perm.mem_iff.mp hx) ne.symm
  have placed (x) (hx : x ∈ l) := good x (perm.mem_iff.mp hx)
  refine ⟨l,perm,?_⟩
  cases hl : l with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    rw [hl] at sorted free placed
    exact (Nat.le_add_left ..).trans (ordered_bound pos rest placed sorted free)

/-- **Choose an order maximizing consecutive overlap.** Enumerate all permutations of
the reduced input and return an actual maximizing permutation. This is an exact finite
search, not the greedy algorithm that repeatedly merges a best pair.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3),
for the directed overlap graph; exhaustive optimization is used here. -/
def bestOrder (input : List (List α)) : List (List α) :=
  (reduced input).permutations.maxOn score (List.ne_nil_of_mem (List.mem_permutations.mpr
    (List.Perm.refl (reduced input))))

/-- **Overlap optimality certificate.** The chosen ordering visits exactly the surviving
words once and has score at least that of every permutation of them.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3),
for overlap-weighted paths through the input words. -/
theorem bestOrder_spec (input : List (List α)) : (bestOrder input).Perm (reduced input) ∧
    ∀ l, l.Perm (reduced input) → score l ≤ score (bestOrder input) := by
  refine ⟨List.mem_permutations.mp List.maxOn_mem,?_⟩
  intro l h; exact List.le_apply_maxOn_of_mem (List.mem_permutations.mpr h)

-- Extending the accumulated prefix cannot produce an overlap longer than `a`:
-- otherwise the full word `a` would be inside `b`. Thus the pairwise and accumulator
-- overlaps coincide on the orders considered by the optimizer.
private theorem overlap_suffix (p a b : List α) (free : ¬a <:+: b) :
    overlap (p ++ a) b = overlap a b := by
  have trim (k : ℕ) (hk : k ≤ a.length) :
      (p ++ a).drop ((p ++ a).length - k) = a.drop (a.length - k) := by
    rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp only [List.nil_append]; congr 1; omega
  let k := overlap (p ++ a) b
  obtain ⟨_,kb,matchK⟩ := overlap_match (p ++ a) b
  have limit : k ≤ a.length := by
    by_contra! larger
    have le : (p ++ a).length - k ≤ p.length := by rw [List.length_append]; omega
    change (p ++ a).drop ((p ++ a).length - k) = b.take k at matchK
    rw [List.drop_append_of_le_length le] at matchK
    exact free ((List.suffix_append _ a).isInfix.trans
      (matchK.symm ▸ (List.take_prefix k b).isInfix))
  have orig := overlap_match a b
  apply le_antisymm
  · exact overlap_ge_of_match a b k ⟨limit,kb,(trim k limit).symm.trans matchK⟩
  · apply overlap_ge_of_match (p ++ a) b
    exact ⟨by simp only [List.length_append]; exact orig.1.trans (Nat.le_add_left ..),
      orig.2.1,(trim _ orig.1).trans orig.2.2⟩

private theorem fold_spell (p a : List α) (l : List (List α))
    (free : (a :: l).Pairwise fun x y => ¬x <:+: y) :
    l.foldl merge (p ++ a) = p ++ spell (a :: l) := by
  induction l generalizing p a with
  | nil => rfl
  | cons b l ih =>
    let k := overlap a b
    have first : merge (p ++ a) b = (p ++ a.take (a.length - k)) ++ b := by
      rw [merge,overlap_suffix p a b ((List.pairwise_cons.mp free).1 _ List.mem_cons_self)]
      change (p ++ a) ++ b.drop k = _
      calc (p ++ a) ++ b.drop k = (p ++ a.take (a.length - k)) ++
            (a.drop (a.length - k) ++ b.drop k) := by
              simp only [List.append_assoc]; congr 1
              rw [← List.append_assoc, List.take_append_drop]
           _ = _ := by rw [(overlap_match a b).2.2, List.take_append_drop]
    rw [List.foldl_cons, first, ih _ _ (List.pairwise_cons.mp free).2, spell, List.append_assoc]

/-- **The existing fixed-order merge fold spells the same reduced path.** On a
permutation of the substring-maximal words, overlapping the accumulator with the next
word saves exactly the overlap with its last word. This conclusion does not require
that the order be optimal.

Source: Englert, Matsakis and Veselý, [§2, p. 3](https://arxiv.org/pdf/2111.03968v1#page=3),
for the pairwise spelling. Agreement with `StringOverlap.mergeAll` is proved here. -/
theorem mergeAll_eq_spell {input l : List (List α)} (perm : l.Perm (reduced input)) :
    mergeAll l = spell l := by
  have nd : l.Nodup := perm.nodup_iff.mpr (List.Nodup.filter _ (List.nodup_dedup _))
  have free : l.Pairwise fun x y => ¬x <:+: y := nd.imp_of_mem fun hx hy ne =>
    noncontain (perm.mem_iff.mp hx) (perm.mem_iff.mp hy) ne
  cases l with
  | nil => rfl
  | cons a l =>
    have eq : merge [] a = a := by
      have zero : overlap ([] : List α) a ≤ 0 := overlap_le_left [] a
      simp [merge, show overlap ([] : List α) a = 0 by omega]
    rw [mergeAll,List.foldl_cons,eq]; simpa only [List.nil_append] using fold_spell [] a l free

/-- **An executable shortest common superstring.** Spell a maximum-overlap ordering of
the substring-maximal constraints, covering all original words as contiguous substrings.
No insertions into a word, reversals or cyclic wraparound are permitted.

Source: Englert, Matsakis and Veselý, [§2, pp. 2–3](https://arxiv.org/pdf/2111.03968v1#page=3). -/
def shortest (input : List (List α)) : List α := mergeAll (bestOrder input)

/-- **Any maximum-overlap permutation of the reduced input gives a globally shortest word.**
All maximizing ties are allowed. The resulting spelling is no longer than any common
superstring of the original input, not only other spellings of reduced permutations.

Source: Englert, Matsakis and Veselý, [§2, pp. 2–3](https://arxiv.org/pdf/2111.03968v1#page=3),
for the equivalence of the shortest superstring and maximum-overlap path objectives. -/
theorem shortest_of_best {input l : List (List α)} (perm : l.Perm (reduced input))
    (best : ∀ q, q.Perm (reduced input) → score q ≤ score l) :
    IsShortestCommonSuperstring input.toFinset (spell l) := by
  refine ⟨(common_reduced_iff ..).mp (fun x hx => contains_spell _ _
    (perm.mem_iff.mpr (List.mem_toFinset.mp hx))),?_⟩
  intro w hw; obtain ⟨q,hq,le⟩ := exists_order_le hw
  have total := ((perm.trans hq.symm).map List.length).sum_eq
  have vl := length_add_score l; have vq := length_add_score q; have cmp := best q hq; omega

/-- **Optimal fixed-order folds are precisely the maximum-overlap orderings.** For a
permutation of the reduced constraints, the word returned by `StringOverlap.mergeAll`
is globally shortest if and only if no other ordering has a larger path score.

Source: Englert, Matsakis and Veselý, [§2, pp. 2–3](https://arxiv.org/pdf/2111.03968v1#page=3),
for the overlap-path formulation. The equivalence uses the existing merge fold. -/
theorem mergeAll_shortest_iff {input l : List (List α)} (perm : l.Perm (reduced input)) :
    IsShortestCommonSuperstring input.toFinset (mergeAll l) ↔
      ∀ q, q.Perm (reduced input) → score q ≤ score l := by
  rw [mergeAll_eq_spell perm]
  refine ⟨?_, shortest_of_best perm⟩
  intro opt q pq
  have cover : IsCommonSuperstring input.toFinset (spell q) :=
    (common_reduced_iff ..).mp (fun x hx => contains_spell q x
      (pq.mem_iff.mpr (List.mem_toFinset.mp hx)))
  have le := opt.2 _ cover
  have same := ((perm.trans pq.symm).map List.length).sum_eq
  have left := length_add_score l; have right := length_add_score q; omega

/-- **Exact shortest length after removing redundant constraints.** The returned word
is globally shortest, and its length equals the sum of the reduced word lengths minus
the maximum possible total consecutive overlap. The sum is *not* over the unpruned
input when duplicates or contained words are present.

Source: Englert, Matsakis and Veselý, [§2, pp. 2–3](https://arxiv.org/pdf/2111.03968v1#page=3). -/
theorem shortest_spec (input : List (List α)) :
    IsShortestCommonSuperstring input.toFinset (shortest input) ∧
      (shortest input).length =
        ((reduced input).map List.length).sum - score (bestOrder input) := by
  obtain ⟨perm,best⟩ := bestOrder_spec input
  unfold shortest; rw [mergeAll_eq_spell perm]
  refine ⟨shortest_of_best perm best,?_⟩
  have eq := length_add_score (bestOrder input); rw [(perm.map List.length).sum_eq] at eq
  change (spell (bestOrder input)).length = _; omega

end Cslib.Algorithms.Lean.ShortestSuperstring
