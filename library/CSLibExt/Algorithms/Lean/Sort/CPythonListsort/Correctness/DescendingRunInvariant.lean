/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.Order
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.DescendingRunNormalization

@[expose] public section

/-!
# Stable-order invariant for `count_run`'s descending phase

This file contains only pure list/order algebra.  The executable count-run
proof instantiates it with the range read from the transcribed machine.
-/

namespace CPythonListsort

universe u

namespace DescendingRunSpec

/-- Pairwise relation corresponding to ascending `Sorted` order on occurrence
lists: a later occurrence must not compare strictly before an earlier one. -/
def SortedRelation {α} (lt : BoolComparator α) :
    Occurrence α → Occurrence α → Prop :=
  fun earlier later => occurrenceComparator lt later earlier = false

/-- Pairwise occurrence-stability relation shared with
`StableOccurrencePermutation`. -/
def StableRelation {α} (lt : BoolComparator α) :
    Occurrence α → Occurrence α → Prop :=
  fun earlier later =>
    ComparatorEquivalent lt earlier.value later.value →
      earlier.origin < later.origin

@[simp]
private theorem normalize_length {α} (xs : List α) (tailLength : Nat) :
    (normalize xs tailLength).length = xs.length := by
  simp [normalize]

private theorem pairwise_insert_middle {α}
    {R : α → α → Prop} {pre suf : List α} {x : α}
    (hpair : (pre ++ suf).Pairwise R)
    (hleft : ∀ a ∈ pre, R a x)
    (hright : ∀ b ∈ suf, R x b) :
    (pre ++ [x] ++ suf).Pairwise R := by
  have hparts := List.pairwise_append.mp hpair
  apply List.pairwise_append.mpr
  refine ⟨?_, hparts.2.1, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨hparts.1, List.pairwise_singleton R x, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hleft a ha
  · intro a ha b hb
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hparts.2.2 a ha b hb
    · simp only [List.mem_singleton] at ha
      subst a
      exact hright b hb

/-- When the final equivalence block is the whole nonempty scanned prefix,
normalization leaves that prefix unchanged. -/
@[simp]
theorem normalize_full {α} (xs : List α) :
    normalize xs xs.length = xs := by
  simp [normalize]

/-- Appending an untouched suffix preserves stability when the canonical whole
sequence already supplies the prefix-to-suffix origin ordering. -/
theorem stableOccurrencePermutation_append_untouched_suffix {α}
    {lt : BoolComparator α}
    {canonicalPrefix outputPrefix suffix : List (Occurrence α)}
    (hprefix : StableOccurrencePermutation lt canonicalPrefix outputPrefix)
    (hcanonical : (canonicalPrefix ++ suffix).Pairwise
      (StableRelation lt)) :
    StableOccurrencePermutation lt (canonicalPrefix ++ suffix)
      (outputPrefix ++ suffix) := by
  refine ⟨hprefix.1.append_right suffix, ?_⟩
  have hparts := List.pairwise_append.mp hcanonical
  apply List.pairwise_append.mpr
  refine ⟨hprefix.2, hparts.2.1, ?_⟩
  intro a ha b hb
  exact hparts.2.2 a (hprefix.1.mem_iff.mp ha) b hb

private theorem perm_insert_middle {α} {pre suf canonical : List α} (x : α)
    (hperm : (pre ++ suf).Perm canonical) :
    (pre ++ [x] ++ suf).Perm (canonical ++ [x]) := by
  rw [List.append_assoc, List.singleton_append]
  exact (List.perm_cons_append_cons x hperm.symm).symm.trans
    (List.perm_append_singleton x canonical).symm

/-- Moving a newly appended element to any insertion point preserves the
permutation of the extended canonical sequence. -/
theorem normalize_append_equivalent_perm {α}
    (current canonical : List α) (x : α) (tailLength : Nat)
    (htail : tailLength ≤ current.length)
    (hperm : (normalize current tailLength).Perm canonical) :
    (normalize (current ++ [x]) (tailLength + 1)).Perm
      (canonical ++ [x]) := by
  rw [normalize_append_equivalent current x tailLength htail]
  apply perm_insert_middle
  rwa [List.take_append_drop]

/-- The strict-smaller branch prepends the new normalized element while the
canonical sequence appends it; those sequences are permutations. -/
theorem normalize_after_strict_perm {α}
    (current canonical : List α) (x : α) (tailLength : Nat)
    (hperm : (normalize current tailLength).Perm canonical) :
    (normalize (reverseSuffix current tailLength ++ [x]) 1).Perm
      (canonical ++ [x]) := by
  rw [normalize_after_strict]
  exact perm_insert_middle (pre := []) (suf := normalize current tailLength) x hperm

/-- The semantic state carried through `count_run`'s descending scan.

`normalize current tailLength` is the stable ascending sequence that would be
obtained by closing the current equality block and reversing the whole scanned
prefix. -/
structure Invariant {α} (lt : BoolComparator α)
    (canonical current : List (Occurrence α)) (tailLength : Nat) : Prop where
  current_ne : current ≠ []
  tail_pos : 0 < tailLength
  tail_le : tailLength ≤ current.length
  sorted : (normalize current tailLength).Pairwise (SortedRelation lt)
  stable : StableOccurrencePermutation lt canonical
    (normalize current tailLength)
  tail_equiv :
    ∀ x ∈ (normalize current tailLength).take tailLength,
      ComparatorEquivalent lt x.value (current.getLast current_ne).value
  rest_greater :
    ∀ x ∈ (normalize current tailLength).drop tailLength,
      lt (current.getLast current_ne).value x.value = true

private theorem strict_reverse_false {α}
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {a b : α} (hab : lt a b = true) : lt b a = false := by
  apply Bool.eq_false_iff.mpr
  intro hba
  exact horder.irrefl a (horder.trans a b a hab hba)

namespace Invariant

/-- A nonempty already-sorted stable equivalence block initializes the
descending invariant with the complete list as its final block. -/
theorem of_equivalent_block {α}
    {lt : BoolComparator α} {current : List (Occurrence α)}
    (hne : current ≠ [])
    (hsorted : current.Pairwise (SortedRelation lt))
    (hstable : current.Pairwise (StableRelation lt))
    (hall : ∀ x ∈ current,
      ComparatorEquivalent lt x.value (current.getLast hne).value) :
    Invariant lt current current current.length := by
  refine
    { current_ne := hne
      tail_pos := List.length_pos_of_ne_nil hne
      tail_le := le_rfl
      sorted := by simpa using hsorted
      stable := ⟨by simp, by
        unfold StableRelation at hstable
        simpa only [normalize_full] using hstable⟩
      tail_equiv := ?_
      rest_greater := ?_ }
  · intro x hx
    simpa using hall x (by simpa using hx)
  · intro x hx
    simp at hx

/-- Every single occurrence inhabits the descending-run invariant.  This is
the public seed consumed by the first successful `count_run` read. -/
theorem singleton {α}
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    (x : Occurrence α) : Invariant lt [x] [x] 1 := by
  refine of_equivalent_block (by simp) (by simp) (by simp) ?_
  intro y hy
  simp only [List.mem_singleton] at hy
  subst y
  exact horder.comparatorEquivalent_equivalence.refl x.value

-- Both scan steps insert after a block of earlier equivalent occurrences.
-- A strict comparison starts a new block, so the prefix is empty in that case.
private theorem extend_at_split {α}
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {canonical current : List (Occurrence α)} {tailLength : Nat}
    (h : Invariant lt canonical current tailLength)
    {pre suf scanned : List (Occurrence α)} {x : Occurrence α} {n : Nat}
    (hsplit : pre ++ suf = normalize current tailLength)
    (hlen : pre.length = n)
    (hnorm : normalize (scanned ++ [x]) (n + 1) = pre ++ [x] ++ suf)
    (hpre : ∀ y ∈ pre, ComparatorEquivalent lt y.value x.value ∧ y.origin < x.origin)
    (hsuf : ∀ y ∈ suf, lt x.value y.value = true) :
    Invariant lt (canonical ++ [x]) (scanned ++ [x]) (n + 1) := by
  have hinsert : (normalize (scanned ++ [x]) (n + 1)).Pairwise
      (fun a b => SortedRelation lt a b ∧ StableRelation lt a b) := by
    rw [hnorm]
    apply pairwise_insert_middle
    · rw [hsplit]
      exact h.sorted.and h.stable.2
    · intro y hy
      obtain ⟨hequiv, horigin⟩ := hpre y hy
      exact ⟨hequiv.2, fun _ => horigin⟩
    · intro y hy
      have hlt := hsuf y hy
      refine ⟨strict_reverse_false horder hlt, ?_⟩
      intro hequiv
      simp [hequiv.1] at hlt
  obtain ⟨hsorted, hstable⟩ := List.pairwise_and_iff.mp hinsert
  have hblock : (pre ++ [x]).length = n + 1 := by simp [hlen]
  refine
    { current_ne := by simp
      tail_pos := Nat.succ_pos _
      tail_le := ?_
      sorted := hsorted
      stable := ⟨?_, hstable⟩
      tail_equiv := ?_
      rest_greater := ?_ }
  · rw [← normalize_length _ (n + 1), hnorm, List.length_append, hblock]
    exact Nat.le_add_right ..
  · rw [hnorm]
    apply perm_insert_middle
    rw [hsplit]
    exact h.stable.1
  · intro y hy
    rw [List.getLast_append_singleton]
    rw [hnorm, ← hblock, List.take_left, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (hpre y hy).1
    · exact horder.comparatorEquivalent_equivalence.refl _
  · rw [hnorm, ← hblock, List.drop_left, List.getLast_append_singleton]
    exact hsuf

/-- Extending the final comparator-equivalence block preserves the semantic
descending-run invariant.  The origin premise is exactly the stability fact
needed for the newly appended occurrence against the canonical prefix. -/
theorem extend_equivalent {α}
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {canonical current : List (Occurrence α)} {tailLength : Nat}
    (h : Invariant lt canonical current tailLength)
    (x : Occurrence α)
    (hequivalent : ComparatorEquivalent lt x.value
      (current.getLast h.current_ne).value)
    (horigin : ∀ y ∈ canonical,
      ComparatorEquivalent lt y.value x.value → y.origin < x.origin) :
    Invariant lt (canonical ++ [x]) (current ++ [x])
      (tailLength + 1) := by
  refine h.extend_at_split horder (List.take_append_drop tailLength _)
    (by simp [h.tail_le]) (normalize_append_equivalent current x tailLength h.tail_le) ?_ ?_
  · intro y hy
    have hequivRel := horder.comparatorEquivalent_equivalence
    have hyx := hequivRel.trans (h.tail_equiv y hy) (hequivRel.symm hequivalent)
    exact ⟨hyx, horigin y (h.stable.1.mem_iff.mp (List.mem_of_mem_take hy)) hyx⟩
  · intro y hy
    exact horder.strict_of_not_reverse_of_strict hequivalent.2 (h.rest_greater y hy)

/-- Appending a strictly smaller occurrence closes and reverses the previous
equivalence block, then starts a singleton final block. -/
theorem extend_strict {α}
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {canonical current : List (Occurrence α)} {tailLength : Nat}
    (h : Invariant lt canonical current tailLength)
    (x : Occurrence α)
    (hstrict : lt x.value (current.getLast h.current_ne).value = true) :
    Invariant lt (canonical ++ [x])
      (reverseSuffix current tailLength ++ [x]) 1 := by
  refine h.extend_at_split horder (pre := []) (suf := normalize current tailLength)
    rfl rfl (normalize_after_strict current x tailLength) (by simp) ?_
  intro y hy
  rw [← List.take_append_drop tailLength (normalize current tailLength), List.mem_append] at hy
  rcases hy with hy | hy
  · exact horder.strict_of_strict_of_not_reverse hstrict (h.tail_equiv y hy).1
  · exact horder.trans _ _ _ hstrict (h.rest_greater y hy)

end Invariant

/-! ## Inhabited regression -/

set_option backward.privateInPublic true in
private def descendingInvariantRegressionLt : BoolComparator Nat :=
  fun left right => decide (left < right)

private theorem descendingInvariantRegressionOrder :
    BoolStrictWeakOrder descendingInvariantRegressionLt := by
  constructor
  let hstrict : IsStrictOrder Nat
      (fun left right => descendingInvariantRegressionLt left right = true) :=
    { irrefl := by simp [descendingInvariantRegressionLt]
      trans := by
        intro a b c hab hbc
        simp [descendingInvariantRegressionLt] at hab hbc ⊢
        omega }
  exact @IsStrictWeakOrder.mk Nat
    (fun left right => descendingInvariantRegressionLt left right = true)
    hstrict (by
      intro a b c hab hbc
      simp [descendingInvariantRegressionLt] at hab hbc ⊢
      omega)

set_option backward.privateInPublic true in
private def descendingInvariantThree : Occurrence Nat :=
  { value := 3, origin := 0 }

set_option backward.privateInPublic true in
private def descendingInvariantTwoOne : Occurrence Nat :=
  { value := 2, origin := 1 }

set_option backward.privateInPublic true in
private def descendingInvariantTwoTwo : Occurrence Nat :=
  { value := 2, origin := 2 }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Concrete strict-then-equivalent regression: the descending scan
`[3@0, 2@1, 2@2]` has an inhabited invariant, and normalization produces the
stable ascending sequence `[2@1, 2@2, 3@0]`.  The proof exercises both public
extension theorems rather than unfolding `Invariant` directly. -/
theorem descendingRunInvariant_strict_equivalent_regression :
    Invariant descendingInvariantRegressionLt
        [descendingInvariantThree, descendingInvariantTwoOne,
          descendingInvariantTwoTwo]
        [descendingInvariantThree, descendingInvariantTwoOne,
          descendingInvariantTwoTwo] 2 ∧
      normalize
        [descendingInvariantThree, descendingInvariantTwoOne,
          descendingInvariantTwoTwo] 2 =
        [descendingInvariantTwoOne, descendingInvariantTwoTwo,
          descendingInvariantThree] := by
  have hseed := Invariant.singleton descendingInvariantRegressionOrder
    descendingInvariantThree
  have hstrict := hseed.extend_strict descendingInvariantRegressionOrder
    descendingInvariantTwoOne (by
      norm_num [descendingInvariantRegressionLt,
        descendingInvariantThree, descendingInvariantTwoOne])
  have hequivalent :
      ComparatorEquivalent descendingInvariantRegressionLt
        descendingInvariantTwoTwo.value
        ((reverseSuffix [descendingInvariantThree] 1 ++
          [descendingInvariantTwoOne]).getLast (by simp)).value := by
    norm_num [ComparatorEquivalent, descendingInvariantRegressionLt,
      reverseSuffix, descendingInvariantThree, descendingInvariantTwoOne,
      descendingInvariantTwoTwo]
  have horigin :
      ∀ y ∈ [descendingInvariantThree, descendingInvariantTwoOne],
        ComparatorEquivalent descendingInvariantRegressionLt y.value
          descendingInvariantTwoTwo.value →
          y.origin < descendingInvariantTwoTwo.origin := by
    intro y hy hequiv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · norm_num [ComparatorEquivalent, descendingInvariantRegressionLt,
        descendingInvariantThree, descendingInvariantTwoTwo] at hequiv
    · norm_num [descendingInvariantTwoOne, descendingInvariantTwoTwo]
  have hextended := hstrict.extend_equivalent
    descendingInvariantRegressionOrder descendingInvariantTwoTwo
    hequivalent horigin
  constructor
  · simpa [reverseSuffix] using hextended
  · norm_num [normalize, descendingInvariantThree,
      descendingInvariantTwoOne, descendingInvariantTwoTwo]

end DescendingRunSpec

end CPythonListsort
