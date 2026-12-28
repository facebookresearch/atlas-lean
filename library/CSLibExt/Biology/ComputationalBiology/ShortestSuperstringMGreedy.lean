/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.ModEq

/-!
# MGREEDY is a 4-approximation

For a substring-free input without repetitions, concatenating the finished strings of MGREEDY
in any order gives a common superstring of length at most four times the optimum. The bound
`mgreedy_le_four_opt_of_nodup` includes the empty input.

## References

* [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
  superstrings* (Section 2, Lemma 7; Section 3, Theorems 8 and 10 and Lemma 9)][blum1994linear]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

open Cslib.Bioinformatics.Assembly.StringOverlap

/-! ### Proper overlaps -/

private theorem overlap_le_sub_one {α : Type*} [DecidableEq α] (s t : List α) :
    overlap s t ≤ min s.length t.length - 1 :=
  overlapAux_le s t _

/-- The suffix realizing the proper overlap is the matching prefix of the second string. -/
public theorem drop_overlap {α : Type*} [DecidableEq α] (s t : List α) :
    s.drop (s.length - overlap s t) = t.take (overlap s t) :=
  (overlapAux_match s t _ (Nat.sub_le _ _)).2.2

/-- A matching suffix and prefix of admissible length bound the proper overlap from below. -/
public theorem le_overlap {α : Type*} [DecidableEq α] {s t : List α} {k : ℕ}
    (hk : k ≤ min s.length t.length - 1) (h : s.drop (s.length - k) = t.take k) :
    k ≤ overlap s t :=
  overlapAux_ge s t _ k ⟨by omega, by omega, h⟩ hk (Nat.sub_le _ _)

/-- A witnessed proper overlap bounds `overlap` from below. -/
public theorem le_overlap_append {α : Type*} [DecidableEq α] {a v b : List α}
    (ha : a ≠ []) (hb : b ≠ []) : v.length ≤ overlap (a ++ v) (v ++ b) := by
  have := List.length_pos_of_ne_nil ha
  have := List.length_pos_of_ne_nil hb
  apply le_overlap
  · simp only [List.length_append]
    omega
  · simp

/-- The empty string has zero overlap with any successor. -/
public theorem overlap_nil_left {α : Type*} [DecidableEq α] (t : List α) :
    overlap [] t = 0 := by
  simp [overlap, overlapAux]

/-- Every string has zero overlap with the empty string. -/
public theorem overlap_nil_right {α : Type*} [DecidableEq α] (s : List α) :
    overlap s [] = 0 := by
  simp [overlap, overlapAux]

/-- A proper overlap uses fewer than all the letters of a nonempty first string. -/
public theorem overlap_lt_left {α : Type*} [DecidableEq α] {s : List α} (t : List α)
    (hs : s ≠ []) : overlap s t < s.length := by
  have := List.length_pos_of_ne_nil hs
  have := overlap_le_sub_one s t
  omega

private theorem overlap_lt_right {α : Type*} [DecidableEq α] (s : List α) {t : List α}
    (ht : t ≠ []) : overlap s t < t.length := by
  have := List.length_pos_of_ne_nil ht
  have := overlap_le_sub_one s t
  omega

/-- A proper overlap never exceeds the length of its first string. -/
public theorem overlap_le_left {α : Type*} [DecidableEq α] (s t : List α) :
    overlap s t ≤ s.length := by
  have := overlap_le_sub_one s t
  omega

private theorem overlap_le_right {α : Type*} [DecidableEq α] (s t : List α) :
    overlap s t ≤ t.length := by
  have := overlap_le_sub_one s t
  omega

/-- The overlap of two nonempty strings as a decomposition `s = a v`, `t = v b`. -/
public theorem overlap_decomp {α : Type*} [DecidableEq α] {s t : List α} (hs : s ≠ [])
    (ht : t ≠ []) : ∃ a v b, a ≠ [] ∧ b ≠ [] ∧ s = a ++ v ∧ t = v ++ b ∧
      v.length = overlap s t := by
  have h1 := overlap_lt_left t hs
  have h2 := overlap_lt_right s ht
  refine ⟨s.take (s.length - overlap s t), t.take (overlap s t), t.drop (overlap s t),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hs⟩
  · simp only [ne_eq, List.drop_eq_nil_iff, not_le]
    exact h2
  · rw [← drop_overlap, List.take_append_drop]
  · rw [List.take_append_drop]
  · simp only [List.length_take]
    omega

/-! ### Merges -/

/-- The merge appends the part of the second string beyond the overlap to the first string. -/
public theorem mergeStr_eq {α : Type*} [DecidableEq α] (s t : List α) :
    mergeStr s t = s ++ t.drop (overlap s t) := by
  have h := List.take_append_drop (s.length - overlap s t) s
  rw [drop_overlap] at h
  calc mergeStr s t
      = s.take (s.length - overlap s t) ++ (t.take (overlap s t) ++ t.drop (overlap s t)) := by
        rw [List.take_append_drop]; rfl
    _ = s ++ t.drop (overlap s t) := by rw [← List.append_assoc, h]

/-- A merge begins with its first argument. -/
private theorem prefix_mergeStr {α : Type*} [DecidableEq α] (s t : List α) :
    s <+: mergeStr s t := by
  rw [mergeStr_eq]
  exact List.prefix_append _ _

/-- A merge ends with its second argument. -/
private theorem suffix_mergeStr {α : Type*} [DecidableEq α] (s t : List α) :
    t <:+ mergeStr s t :=
  List.suffix_append _ _

/-- The length saved by merging two strings equals their overlap. -/
public theorem length_mergeStr {α : Type*} [DecidableEq α] (s t : List α) :
    (mergeStr s t).length + overlap s t = s.length + t.length := by
  have := overlap_le_left s t
  simp only [mergeStr, List.length_append, List.length_take]
  omega

/-! ### Positions in the working list -/

/-- Removing two distinct positions leaves precisely the other entries, up to permutation. -/
public theorem perm_eraseTwo {α : Type*} (L : List (List α)) {i j : Fin L.length}
    (hij : i ≠ j) : L.Perm (L.get i :: L.get j :: eraseTwo L i j) := by
  have hp : (List.finRange L.length).Perm
      (i :: j :: (List.finRange L.length).filter (fun k => k ≠ i ∧ k ≠ j)) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _)]
    · intro a
      simp only [List.mem_finRange, List.mem_cons, List.mem_filter, true_and,
        decide_eq_true_eq, true_iff]
      tauto
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (List.nodup_finRange _).filter _⟩⟩
      · simp [hij]
      · simp
  have := hp.map L.get
  rw [List.map_get_finRange] at this
  exact this

/-- Every input string of a run of GREEDY is a factor of its result. -/
public theorem greedy_infix {α : Type*} [DecidableEq α] {L : List (List α)} {r : List α}
    (h : GreedyReaches L r) : ∀ z ∈ L, z <:+: r := by
  induction h with
  | single s =>
    intro z hz
    rw [List.mem_singleton.mp hz]
  | step L i j hij hmax r h ih =>
    intro z hz
    rcases List.mem_cons.mp ((perm_eraseTwo L hij).subset hz) with hz | hz
    · rw [hz]
      exact (prefix_mergeStr _ _).isInfix.trans (ih _ List.mem_cons_self)
    rcases List.mem_cons.mp hz with hz | hz
    · rw [hz]
      exact (suffix_mergeStr _ _).isInfix.trans (ih _ List.mem_cons_self)
    · exact ih z (List.mem_cons_of_mem _ hz)

/-- Moving the entry at `i` to the front and retaining the other entries gives a permutation. -/
private theorem perm_eraseIdx {α : Type*} (L : List (List α)) (i : Fin L.length) :
    L.Perm (L.get i :: L.eraseIdx i) := by
  simpa using (List.getElem_cons_eraseIdx_perm i.2).symm

/-- An overlap bound for every pair of indices holds for every pair of entries. -/
public theorem forall_mem_of_forall_get {α : Type*} [DecidableEq α] {L : List (List α)}
    {c : ℕ} (h : ∀ i' j' : Fin L.length, overlap (L.get i') (L.get j') ≤ c) :
    ∀ a ∈ L, ∀ b ∈ L, overlap a b ≤ c := by
  intro a ha b hb
  obtain ⟨i', rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j', rfl⟩ := List.mem_iff_get.mp hb
  exact h i' j'

private theorem substringFree_of_subset {α : Type*} {L L' : List (List α)}
    (h : SubstringFree L) (hsub : L' ⊆ L) : SubstringFree L' :=
  fun s hs t ht hst => h s (hsub hs) t (hsub ht) hst

/-- In a substring-free list, one of two distinct entries cannot occur inside the other. -/
public theorem not_infix_of_ne {α : Type*} {L : List (List α)} (hfree : SubstringFree L)
    {a b : List α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : ¬ a <:+: b :=
  fun h => hab (hfree a ha b hb h)

/-! ### Overlaps with merged strings -/

/-- Extending `x` to the right does not change its overlaps with a string not containing it. -/
public theorem overlap_append_right {α : Type*} [DecidableEq α] {z x : List α} (e : List α)
    (h : ¬ x <:+: z) : overlap z (x ++ e) = overlap z x := by
  have hx : x ≠ [] := by
    rintro rfl
    exact h List.nil_infix
  rcases eq_or_ne z [] with rfl | hz
  · simp [overlap_nil_left]
  apply le_antisymm
  · obtain ⟨a, v, b, ha, -, hza, hxv, hv⟩ := overlap_decomp hz (by simp [hx] : x ++ e ≠ [])
    rw [← hv]
    have hvpre : v <+: x ++ e := by
      rw [hxv]
      exact List.prefix_append v b
    have hvx : v.length < x.length := by
      by_contra hle
      rw [not_lt] at hle
      have hxv' : x <+: v := List.prefix_of_prefix_length_le (List.prefix_append x e) hvpre hle
      exact h (hxv'.isInfix.trans (by rw [hza]; exact (List.suffix_append a v).isInfix))
    obtain ⟨b', rfl⟩ := List.prefix_of_prefix_length_le hvpre (List.prefix_append x e) hvx.le
    have hb' : b' ≠ [] := by
      rintro rfl
      simp at hvx
    rw [hza]
    exact le_overlap_append ha hb'
  · obtain ⟨a, v, b, ha, hb, hza, hxv, hv⟩ := overlap_decomp hz hx
    rw [← hv, hza, hxv, List.append_assoc]
    exact le_overlap_append ha (by simp [hb])

/-- Extending `y` to the left does not change its overlaps with a string not containing it. -/
public theorem overlap_append_left {α : Type*} [DecidableEq α] {y z : List α} (e : List α)
    (h : ¬ y <:+: z) : overlap (e ++ y) z = overlap y z := by
  have hy : y ≠ [] := by
    rintro rfl
    exact h List.nil_infix
  rcases eq_or_ne z [] with rfl | hz
  · simp [overlap_nil_right]
  apply le_antisymm
  · obtain ⟨a, v, b, -, hb, hya, hzv, hv⟩ := overlap_decomp (by simp [hy] : e ++ y ≠ []) hz
    rw [← hv]
    have hvsuf : v <:+ e ++ y := by
      rw [hya]
      exact List.suffix_append a v
    have hvy : v.length < y.length := by
      by_contra hle
      rw [not_lt] at hle
      have hyv : y <:+ v := List.suffix_of_suffix_length_le (List.suffix_append e y) hvsuf hle
      exact h (hyv.isInfix.trans (by rw [hzv]; exact (List.prefix_append v b).isInfix))
    obtain ⟨a', rfl⟩ := List.suffix_of_suffix_length_le hvsuf (List.suffix_append e y) hvy.le
    have ha' : a' ≠ [] := by
      rintro rfl
      simp at hvy
    rw [hzv]
    exact le_overlap_append ha' hb
  · obtain ⟨a, v, b, ha, hb, hya, hzv, hv⟩ := overlap_decomp hy hz
    rw [← hv, hya, hzv, ← List.append_assoc]
    exact le_overlap_append (by simp [ha]) hb

/-- A string occurring in `x ++ e` and starting before position `|x| - o` either lies in `x`,
contains `x`, or overlaps `x` by more than `o`. -/
private theorem greedy_factor {α : Type*} [DecidableEq α] {x e P z Q : List α} {o : ℕ}
    (h : x ++ e = P ++ z ++ Q) (hP : P.length + o < x.length) (hz : ¬ z <:+: x)
    (hx : ¬ x <:+: z) (hov : overlap x z ≤ o) : False := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨as, hP', -⟩ | ⟨bs, hx', hzQ⟩
  · have := congrArg List.length hP'
    simp only [List.length_append] at this
    omega
  · rcases List.append_eq_append_iff.mp hzQ with ⟨as, hbs, -⟩ | ⟨cs, hz', -⟩
    · exact hz ⟨P, as, by rw [hx', hbs, List.append_assoc]⟩
    · subst hx' hz'
      rcases eq_or_ne cs [] with rfl | hcs
      · rw [List.append_nil] at hz
        exact hz (List.suffix_append P bs).isInfix
      rcases eq_or_ne P [] with rfl | hP0
      · rw [List.nil_append] at hx
        exact hx (List.prefix_append bs cs).isInfix
      have := le_overlap_append hP0 hcs (v := bs)
      simp only [List.length_append] at hP
      omega

/-- In a substring-free list without repetitions, merging `x` with `y` preserves both properties
and the overlaps at the two ends if `overlap x z ≤ overlap x y` for every remaining `z`. -/
public theorem merge_inv {α : Type*} [DecidableEq α] {x y : List α} {rest : List (List α)}
    (hnd : (x :: y :: rest).Nodup) (hfree : SubstringFree (x :: y :: rest))
    (hmax : ∀ z ∈ rest, overlap x z ≤ overlap x y) :
    (mergeStr x y :: rest).Nodup ∧ SubstringFree (mergeStr x y :: rest) ∧
      (∀ z ∈ rest, overlap z (mergeStr x y) = overlap z x) ∧
      (∀ w ∈ rest, overlap (mergeStr x y) w = overlap y w) ∧
      overlap (mergeStr x y) (mergeStr x y) = overlap y x := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, hxr⟩, hyr, hrest⟩ := hnd
  have hmx : x ∈ x :: y :: rest := by simp
  have hmy : y ∈ x :: y :: rest := by simp
  have hmr : ∀ z ∈ rest, z ∈ x :: y :: rest := fun z hz => by simp [hz]
  have hxy' : ¬ x <:+: y := not_infix_of_ne hfree hmx hmy hxy
  have hyx' : ¬ y <:+: x := not_infix_of_ne hfree hmy hmx (Ne.symm hxy)
  have hx0 : x ≠ [] := by
    rintro rfl
    exact hxy' List.nil_infix
  have hy0 : y ≠ [] := by
    rintro rfl
    exact hyx' List.nil_infix
  have hzx : ∀ z ∈ rest, ¬ z <:+: x ∧ ¬ x <:+: z := fun z hz =>
    ⟨not_infix_of_ne hfree (hmr z hz) hmx (fun h => hxr (h ▸ hz)),
      not_infix_of_ne hfree hmx (hmr z hz) (fun h => hxr (h ▸ hz))⟩
  have hzy : ∀ z ∈ rest, ¬ z <:+: y ∧ ¬ y <:+: z := fun z hz =>
    ⟨not_infix_of_ne hfree (hmr z hz) hmy (fun h => hyr (h ▸ hz)),
      not_infix_of_ne hfree hmy (hmr z hz) (fun h => hyr (h ▸ hz))⟩
  set o := overlap x y
  have hox : o < x.length := overlap_lt_left y hx0
  have hm1 : mergeStr x y = x ++ y.drop o := mergeStr_eq x y
  have hm2 : mergeStr x y = x.take (x.length - o) ++ y := rfl
  have hlen := length_mergeStr x y
  -- no other string is a factor of the merge
  have hK1 : ∀ z ∈ rest, ¬ z <:+: mergeStr x y := by
    rintro z hz ⟨P, Q, hPQ⟩
    by_cases hP : P.length + o < x.length
    · exact greedy_factor (hm1 ▸ hPQ.symm) hP (hzx z hz).1 (hzx z hz).2
        (hmax z hz)
    · have h2 : x.take (x.length - o) ++ y = P ++ (z ++ Q) := by
        rw [← hm2, hPQ.symm, List.append_assoc]
      rcases List.append_eq_append_iff.mp h2 with ⟨as, -, hy'⟩ | ⟨bs, hc, hzQ⟩
      · exact (hzy z hz).1 ⟨as, Q, by rw [hy', List.append_assoc]⟩
      · have := congrArg List.length hc
        simp only [List.length_append, List.length_take] at this
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hbs
        exact (hzy z hz).1 ⟨[], Q, by simpa using hzQ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hm => hK1 _ hm (List.infix_refl _), hrest⟩
  · intro s hs t ht hst
    simp only [List.mem_cons] at hs ht
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · rfl
    · exact absurd (hfree x hmx t (hmr t ht) ((prefix_mergeStr x y).isInfix.trans hst) ▸ ht) hxr
    · exact absurd hst (hK1 s hs)
    · exact hfree s (hmr s hs) t (hmr t ht) hst
  · intro z hz
    rw [hm1]
    exact overlap_append_right _ (hzx z hz).2
  · intro w hw
    rw [hm2]
    exact overlap_append_left _ (hzy w hw).2
  · have hm0 : mergeStr x y ≠ [] := by simp [hm2, hy0]
    apply le_antisymm
    · obtain ⟨a, v, b, -, hb, hma, hmv, hv⟩ := overlap_decomp hm0 hm0
      rw [← hv]
      have hvsuf : v <:+ mergeStr x y := by
        rw [hma]
        exact List.suffix_append a v
      have hvpre : v <+: mergeStr x y := by
        rw [hmv]
        exact List.prefix_append v b
      have hvy : v.length < y.length := by
        by_contra hle
        rw [not_lt] at hle
        obtain ⟨v', rfl⟩ := List.suffix_of_suffix_length_le (suffix_mergeStr x y) hvsuf hle
        have hb0 := List.length_pos_of_ne_nil hb
        have hl := congrArg List.length hmv
        simp only [List.length_append] at hl
        exact greedy_factor (hm1 ▸ hmv) (by omega) hyx' hxy' le_rfl
      have hvx : v.length < x.length := by
        by_contra hle
        rw [not_lt] at hle
        have h1 : x <+: v := List.prefix_of_prefix_length_le (prefix_mergeStr x y) hvpre hle
        have h2 : v <:+ y := List.suffix_of_suffix_length_le hvsuf (suffix_mergeStr x y) hvy.le
        exact hxy' (h1.isInfix.trans h2.isInfix)
      obtain ⟨b', hb'⟩ := List.prefix_of_prefix_length_le hvpre (prefix_mergeStr x y) hvx.le
      obtain ⟨a', ha'⟩ := List.suffix_of_suffix_length_le hvsuf (suffix_mergeStr x y) hvy.le
      have hb'0 : b' ≠ [] := by
        rintro rfl
        simp [← hb'] at hvx
      have ha'0 : a' ≠ [] := by
        rintro rfl
        simp [← ha'] at hvy
      rw [← hb', ← ha']
      exact le_overlap_append ha'0 hb'0
    · obtain ⟨a, v, b, ha, hb, hya, hxv, hv⟩ := overlap_decomp hy0 hx0
      rw [← hv]
      have e1 : mergeStr x y = (x.take (x.length - o) ++ a) ++ v := by
        rw [hm2, hya, List.append_assoc]
      have e2 : mergeStr x y = v ++ (b ++ y.drop o) := by
        rw [hm1, hxv, List.append_assoc]
      calc v.length ≤ overlap ((x.take (x.length - o) ++ a) ++ v) (v ++ (b ++ y.drop o)) :=
            le_overlap_append (by simp [ha]) (by simp [hb])
        _ = overlap (mergeStr x y) (mergeStr x y) := by rw [← e1, ← e2]

/-! ### MGREEDY solves the assignment problem for overlaps -/

/-- The **Monge property** of overlaps: if `ov(x, y)` is at least `ov(x, b)` and `ov(a, y)`, then
`ov(x, y) + ov(a, b) ≥ ov(x, b) + ov(a, y)`. -/
public theorem monge {α : Type*} [DecidableEq α] (x y a b : List α)
    (h1 : overlap x b ≤ overlap x y) (h2 : overlap a y ≤ overlap x y) :
    overlap x b + overlap a y ≤ overlap x y + overlap a b := by
  have hc1 := overlap_le_sub_one x y
  have hp1 := overlap_le_sub_one x b
  have hq1 := overlap_le_sub_one a y
  have hF1 := drop_overlap x y
  have hF2 := drop_overlap x b
  have hF3 := drop_overlap a y
  set c := overlap x y
  set p := overlap x b
  set q := overlap a y
  by_cases hpq : p + q ≤ c
  · omega
  suffices p + q - c ≤ overlap a b by omega
  apply le_overlap
  · omega
  · have k1 : a.drop (a.length - (p + q - c)) = (y.take q).drop (c - p) := by
      rw [← hF3, List.drop_drop]
      congr 1
      omega
    have k2 : x.drop (x.length - p) = (y.take c).drop (c - p) := by
      rw [← hF1, List.drop_drop]
      congr 1
      omega
    have k3 : b.take (p + q - c) = ((y.take c).drop (c - p)).take (p + q - c) := by
      rw [← k2, hF2, List.take_take, min_eq_left (by omega)]
    rw [k1, k3, List.drop_take, List.drop_take, List.take_take]
    congr 1
    omega

/-- Total overlap of a list of pairs. -/
private def pairOv {α : Type*} [DecidableEq α] (M : List (List α × List α)) : ℕ :=
  (M.map fun p => overlap p.1 p.2).sum

private theorem pairOv_cons {α : Type*} [DecidableEq α] (p : List α × List α)
    (M : List (List α × List α)) : pairOv (p :: M) = overlap p.1 p.2 + pairOv M := by
  simp [pairOv]

private theorem pairOv_perm {α : Type*} [DecidableEq α] {M M' : List (List α × List α)}
    (h : M.Perm M') : pairOv M = pairOv M' :=
  (h.map _).sum_eq

/-- Total length of a list of strings. -/
public def tlen {α : Type*} (L : List (List α)) : ℕ :=
  (L.map List.length).sum

/-- Prepending a word adds its length to the total length. -/
public theorem tlen_cons {α : Type*} (x : List α) (L : List (List α)) :
    tlen (x :: L) = x.length + tlen L := by
  simp [tlen]

/-- Permuting a list of words preserves its total length. -/
public theorem tlen_perm {α : Type*} {L L' : List (List α)} (h : L.Perm L') :
    tlen L = tlen L' :=
  (h.map _).sum_eq

/-- The **least period** `|t| - ov(t, t)` of a nonempty `t`: the weight of the cycle that `t`
closes. -/
public def per {α : Type*} [DecidableEq α] (t : List α) : ℕ :=
  t.length - overlap t t

/-- The least period and proper self-overlap partition the length. -/
public theorem per_add_overlap {α : Type*} [DecidableEq α] (t : List α) :
    per t + overlap t t = t.length := by
  have := overlap_le_left t t
  unfold per
  omega

/-- Total weight of a list of finished strings. -/
public def wt {α : Type*} [DecidableEq α] (T : List (List α)) : ℕ :=
  (T.map per).sum

private theorem wt_cons {α : Type*} [DecidableEq α] (t : List α) (T : List (List α)) :
    wt (t :: T) = per t + wt T := by
  simp [wt]

/-- Total length splits into total period and total proper self-overlap. -/
public theorem tlen_eq_wt_add {α : Type*} [DecidableEq α] (L : List (List α)) :
    tlen L = wt L + (L.map fun t => overlap t t).sum := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [tlen_cons, wt_cons, List.map_cons, List.sum_cons, ih]
    have := per_add_overlap t
    omega

/-- The greedy pair can be put into any assignment without lowering its total overlap. -/
private theorem exchange {α : Type*} [DecidableEq α] {L : List (List α)}
    {M : List (List α × List α)} (h1 : (M.map Prod.fst).Perm L) (h2 : (M.map Prod.snd).Perm L)
    {x y : List α} (hx : x ∈ L) (hy : y ∈ L)
    (hmax : ∀ a ∈ L, ∀ b ∈ L, overlap a b ≤ overlap x y) :
    ∃ M₁ : List (List α × List α), (x :: M₁.map Prod.fst).Perm L ∧
      (y :: M₁.map Prod.snd).Perm L ∧ pairOv M ≤ overlap x y + pairOv M₁ := by
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (h1.symm.subset hx)
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp (h2.symm.subset hy)
  have hbL : p.2 ∈ L := h2.subset (List.mem_map_of_mem hp)
  have haL : q.1 ∈ L := h1.subset (List.mem_map_of_mem hq)
  have hM := List.perm_cons_erase hp
  by_cases hpy : p.2 = y
  · refine ⟨M.erase p, ?_, ?_, ?_⟩
    · have := (hM.map Prod.fst).symm.trans h1
      rwa [List.map_cons, hpx] at this
    · have := (hM.map Prod.snd).symm.trans h2
      rwa [List.map_cons, hpy] at this
    · rw [pairOv_perm hM, pairOv_cons, hpx, hpy]
  · have hqp : q ≠ p := fun h => hpy (h ▸ hqy)
    have hq' : q ∈ M.erase p := (List.mem_erase_of_ne hqp).mpr hq
    have hMM : M.Perm (p :: q :: (M.erase p).erase q) :=
      hM.trans ((List.perm_cons_erase hq').cons p)
    refine ⟨(q.1, p.2) :: (M.erase p).erase q, ?_, ?_, ?_⟩
    · have := (hMM.map Prod.fst).symm.trans h1
      rwa [List.map_cons, List.map_cons, hpx] at this
    · have := (hMM.map Prod.snd).symm.trans h2
      rw [List.map_cons, List.map_cons, hqy] at this
      exact (List.Perm.swap p.2 y _).trans this
    · rw [pairOv_perm hMM, pairOv_cons, pairOv_cons, pairOv_cons, hpx, hqy]
      have := monge x y q.1 p.2 (hpx ▸ hmax _ hx _ hbL) (hqy ▸ hmax _ haL _ hy)
      simp only
      omega

/-- After a merge, an assignment containing the merged pair contracts to one on the new list. -/
private theorem contract_merge {α : Type*} [DecidableEq α] {x y m : List α}
    {rest : List (List α)} {M₁ : List (List α × List α)}
    (h1 : (x :: M₁.map Prod.fst).Perm (x :: y :: rest))
    (h2 : (y :: M₁.map Prod.snd).Perm (x :: y :: rest))
    (hK2 : ∀ z ∈ rest, overlap z m = overlap z x) (hK3 : ∀ w ∈ rest, overlap m w = overlap y w)
    (hK4 : overlap m m = overlap y x) :
    ∃ M' : List (List α × List α), (M'.map Prod.fst).Perm (m :: rest) ∧
      (M'.map Prod.snd).Perm (m :: rest) ∧ pairOv M₁ = pairOv M' := by
  have f1 : (M₁.map Prod.fst).Perm (y :: rest) := h1.cons_inv
  have f2 : (M₁.map Prod.snd).Perm (x :: rest) := (h2.trans (List.Perm.swap y x rest)).cons_inv
  obtain ⟨p, hp, hpy⟩ := List.mem_map.mp (f1.symm.subset (List.mem_cons_self))
  obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (f2.symm.subset (List.mem_cons_self))
  have hM := List.perm_cons_erase hp
  by_cases hpx : p.2 = x
  · refine ⟨(m, m) :: M₁.erase p, ?_, ?_, ?_⟩
    · have := (hM.map Prod.fst).symm.trans f1
      rw [List.map_cons, hpy] at this
      exact this.cons_inv.cons m
    · have := (hM.map Prod.snd).symm.trans f2
      rw [List.map_cons, hpx] at this
      exact this.cons_inv.cons m
    · rw [pairOv_perm hM, pairOv_cons, pairOv_cons, hpy, hpx, hK4]
  · have hqp : q ≠ p := fun h => hpx (h ▸ hqx)
    have hq' : q ∈ M₁.erase p := (List.mem_erase_of_ne hqp).mpr hq
    have hMM : M₁.Perm (p :: q :: (M₁.erase p).erase q) :=
      hM.trans ((List.perm_cons_erase hq').cons p)
    have g1 : (q.1 :: ((M₁.erase p).erase q).map Prod.fst).Perm rest := by
      have := (hMM.map Prod.fst).symm.trans f1
      rw [List.map_cons, List.map_cons, hpy] at this
      exact this.cons_inv
    have g2 : (p.2 :: ((M₁.erase p).erase q).map Prod.snd).Perm rest := by
      have := (hMM.map Prod.snd).symm.trans f2
      rw [List.map_cons, List.map_cons, hqx] at this
      exact ((List.Perm.swap p.2 x _).trans this).cons_inv
    have hb : p.2 ∈ rest := g2.subset List.mem_cons_self
    have ha : q.1 ∈ rest := g1.subset List.mem_cons_self
    refine ⟨(m, p.2) :: (q.1, m) :: (M₁.erase p).erase q, ?_, ?_, ?_⟩
    · simpa using g1.cons m
    · simpa using (List.Perm.swap m p.2 _).trans (g2.cons m)
    · rw [pairOv_perm hMM, pairOv_cons, pairOv_cons, pairOv_cons, pairOv_cons, hpy, hqx,
        hK3 _ hb, hK2 _ ha]

/-- **MGREEDY builds an optimal cycle cover**, in assignment form: along every run, the total
overlap of any assignment of the working strings is at most the overlap MGREEDY gains. -/
private theorem run_assign {α : Type*} [DecidableEq α] {L T R : List (List α)}
    (h : MGreedyReaches L T R) :
    L.Nodup → SubstringFree L → ∀ M : List (List α × List α), (M.map Prod.fst).Perm L →
      (M.map Prod.snd).Perm L → pairOv M + wt R ≤ tlen L + wt T := by
  induction h with
  | done T =>
    intro _ _ M h1 _
    have : M = [] := List.map_eq_nil_iff.mp h1.eq_nil
    subst this
    simp [pairOv, tlen]
  | mergeStep L T i j hij hmax R h ih =>
    intro hnd hfree M h1 h2
    have hp := perm_eraseTwo L hij
    have hmax' := forall_mem_of_forall_get hmax
    set x := L.get i
    set y := L.get j
    set rest := eraseTwo L i j
    have hnd' := hp.nodup_iff.mp hnd
    have hfree' : SubstringFree (x :: y :: rest) :=
      substringFree_of_subset hfree (fun z hz => hp.symm.subset hz)
    have hmax'' : ∀ a ∈ x :: y :: rest, ∀ b ∈ x :: y :: rest, overlap a b ≤ overlap x y :=
      fun a ha b hb => hmax' a (hp.symm.subset ha) b (hp.symm.subset hb)
    obtain ⟨hnd2, hfree2, hK2, hK3, hK4⟩ := merge_inv hnd' hfree' fun z hz =>
      hmax'' _ List.mem_cons_self _ (by simp [hz])
    obtain ⟨M₁, e1, e2, hle⟩ := exchange (h1.trans hp) (h2.trans hp) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) hmax''
    obtain ⟨M', f1, f2, heq⟩ := contract_merge e1 e2 hK2 hK3 hK4
    have := ih hnd2 hfree2 M' f1 f2
    have hlen := length_mergeStr x y
    rw [tlen_cons] at this
    rw [tlen_perm hp, tlen_cons, tlen_cons]
    omega
  | finish L T i hmax R h ih =>
    intro hnd hfree M h1 h2
    have hp := perm_eraseIdx L i
    have hmax' := forall_mem_of_forall_get hmax
    set x := L.get i
    set rest := L.eraseIdx i
    have hxL : x ∈ L := hp.symm.subset List.mem_cons_self
    obtain ⟨M₁, e1, e2, hle⟩ := exchange h1 h2 hxL hxL hmax'
    have f1 : (M₁.map Prod.fst).Perm rest := (e1.trans hp).cons_inv
    have f2 : (M₁.map Prod.snd).Perm rest := (e2.trans hp).cons_inv
    have hnd' : rest.Nodup := hnd.sublist (List.eraseIdx_sublist _ _)
    have hfree' : SubstringFree rest :=
      substringFree_of_subset hfree (List.eraseIdx_sublist _ _).subset
    have := ih hnd' hfree' M₁ f1 f2
    have hper := per_add_overlap x
    rw [wt_cons] at this
    rw [tlen_perm hp, tlen_cons]
    omega

/-! ### A superstring gives an assignment -/

/-- Total overlap of the consecutive strings of a list. -/
public def pathOv {α : Type*} [DecidableEq α] : List (List α) → ℕ
  | a :: b :: l => overlap a b + pathOv (b :: l)
  | _ => 0

/-- The assignment along a list, closed by the pair from its last string to `c`. -/
private def chainM {α : Type*} (c : List α) : List (List α) → List (List α × List α)
  | [] => []
  | [a] => [(a, c)]
  | a :: b :: l => (a, b) :: chainM c (b :: l)

private theorem chainM_fst {α : Type*} (c : List α) :
    ∀ l : List (List α), (chainM c l).map Prod.fst = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [chainM, chainM_fst c (b :: l)]

private theorem chainM_snd {α : Type*} (c a : List α) :
    ∀ l : List (List α), (chainM c (a :: l)).map Prod.snd = l ++ [c]
  | [] => rfl
  | b :: l => by simp [chainM, chainM_snd c b l]

private theorem pathOv_le_pairOv {α : Type*} [DecidableEq α] (c : List α) :
    ∀ l : List (List α), pathOv l ≤ pairOv (chainM c l)
  | [] => le_rfl
  | [_] => Nat.zero_le _
  | a :: b :: l => by
    have := pathOv_le_pairOv c (b :: l)
    simp only [pathOv, chainM, pairOv_cons]
    omega

/-- If `s` starts a word and `h` starts `e ≥ 1` letters later without lying in `s`, then they
overlap by at least `|s| - e`. -/
private theorem length_le_add_overlap {α : Type*} [DecidableEq α] {s h w : List α} {e : ℕ}
    (hs : s <+: w) (hh : h <+: w.drop e) (he : 1 ≤ e) (hsub : ¬ h <:+: s) :
    s.length ≤ e + overlap s h := by
  by_cases hse : s.length ≤ e
  · omega
  rw [not_le] at hse
  obtain ⟨w', rfl⟩ := hs
  rw [List.drop_append_of_le_length hse.le] at hh
  by_cases hhl : h.length ≤ s.length - e
  · exact absurd ((List.prefix_of_prefix_length_le hh (List.prefix_append _ _)
      (by simpa using hhl)).isInfix.trans (List.drop_suffix e s).isInfix) hsub
  · obtain ⟨h', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append (s.drop e) w') hh
      (by simp only [List.length_drop]; omega)
    have hh' : h' ≠ [] := by
      rintro rfl
      simp at hhl
    have hs' : s.take e ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      constructor <;> rintro rfl <;> simp_all
    have := le_overlap_append hs' hh' (v := s.drop e)
    rw [List.take_append_drop, List.length_drop] at this
    omega

/-- For a substring-free list without repetitions, the occurrences in any common superstring `x`
give a Hamiltonian path with `Σ |s| ≤ |x| + Σ ov(consecutive)`. -/
public theorem exists_path {α : Type*} [DecidableEq α] (x : List α) :
    ∀ S : List (List α), S.Nodup → SubstringFree S → (∀ s ∈ S, s <:+: x) →
      ∃ π : List (List α), π.Perm S ∧ ∃ d, (∀ h ∈ π.head?, h <+: x.drop d) ∧
        tlen S + d ≤ x.length + pathOv π := by
  induction x with
  | nil =>
    intro S _ _ hS
    have h0 : ∀ s ∈ S, s = [] := fun s hs => List.eq_nil_of_infix_nil (hS s hs)
    refine ⟨S, List.Perm.refl S, 0, ?_, ?_⟩
    · intro h hh
      rw [h0 h (List.mem_of_mem_head? hh)]
      exact List.nil_prefix
    · have : tlen S = 0 := List.sum_eq_zero (by simpa using fun s hs => h0 s hs)
      omega
  | cons c x' ih =>
    intro S hnd hfree hS
    by_cases h0 : ∃ s₀ ∈ S, s₀ <+: c :: x'
    · obtain ⟨s₀, hs₀, hpre⟩ := h0
      have hS' : ∀ s ∈ S.erase s₀, s <:+: x' := by
        intro s hs
        rw [hnd.mem_erase_iff] at hs
        rcases List.infix_cons_iff.mp (hS s hs.2) with hp | hi
        · rcases List.prefix_or_prefix_of_prefix hp hpre with h1 | h1
          · exact absurd (hfree s hs.2 s₀ hs₀ h1.isInfix) hs.1
          · exact absurd (hfree s₀ hs₀ s hs.2 h1.isInfix).symm hs.1
        · exact hi
      obtain ⟨π', hπ', d', hhead, hlen⟩ := ih (S.erase s₀) (hnd.erase s₀)
        (substringFree_of_subset hfree List.erase_subset) hS'
      refine ⟨s₀ :: π', (hπ'.cons s₀).trans (List.perm_cons_erase hs₀).symm, 0, ?_, ?_⟩
      · intro h hh
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
        subst hh
        simpa using hpre
      · rw [tlen_perm (List.perm_cons_erase hs₀), tlen_cons]
        cases π' with
        | nil =>
          rw [hπ'.symm.eq_nil]
          simp only [tlen, List.map_nil, List.sum_nil, pathOv]
          have := hpre.length_le
          omega
        | cons h π'' =>
          have hh := hhead h rfl
          have hhS : h ∈ S.erase s₀ := hπ'.subset List.mem_cons_self
          rw [hnd.mem_erase_iff] at hhS
          have hsub : ¬ h <:+: s₀ := fun hc => hhS.1 (hfree h hhS.2 s₀ hs₀ hc)
          have key := length_le_add_overlap hpre (e := d' + 1) (by simpa using hh) (by omega)
            hsub
          simp only [pathOv, List.length_cons] at hlen ⊢
          omega
    · have hS' : ∀ s ∈ S, s <:+: x' := fun s hs =>
        (List.infix_cons_iff.mp (hS s hs)).resolve_left (fun hp => h0 ⟨s, hs, hp⟩)
      obtain ⟨π, hπ, d', hhead, hlen⟩ := ih S hnd hfree hS'
      refine ⟨π, hπ, d' + 1, fun h hh => by simpa using hhead h hh, ?_⟩
      simp only [List.length_cons]
      omega

/-- The weight of MGREEDY's cycle cover is at most the length of any common superstring:
`CYC ≤ OPT` together with the optimality of MGREEDY's cover. -/
private theorem weight_bound {α : Type*} [DecidableEq α] {S R : List (List α)}
    (hR : MGreedyReaches S [] R) (hnd : S.Nodup) (hfree : SubstringFree S) {x : List α}
    (hx : IsSuperstring x S) : wt R ≤ x.length := by
  obtain ⟨π, hπ, d, -, hlen⟩ := exists_path x S hnd hfree hx
  have hfst : ((chainM (π.headD []) π).map Prod.fst).Perm S := by
    rw [chainM_fst]
    exact hπ
  have hsnd : ((chainM (π.headD []) π).map Prod.snd).Perm S := by
    cases π with
    | nil => simpa [chainM] using hπ
    | cons h π'' =>
      rw [List.headD_cons, chainM_snd]
      exact (List.perm_append_singleton h π'').trans hπ
  have hA := run_assign hR hnd hfree _ hfst hsnd
  have hP := pathOv_le_pairOv (π.headD []) π
  have hw : wt ([] : List (List α)) = 0 := rfl
  omega

/-! ### Periods -/

/-- The least period of a nonempty word is positive. -/
public theorem one_le_per {α : Type*} [DecidableEq α] {t : List α} (ht : t ≠ []) :
    1 ≤ per t := by
  have := overlap_lt_left t ht
  unfold per
  omega

private theorem per_le_length {α : Type*} [DecidableEq α] (t : List α) : per t ≤ t.length :=
  Nat.sub_le _ _

/-- `per t` is a period of `t`. -/
private theorem hasPeriod_per {α : Type*} [DecidableEq α] (t : List α) :
    t.HasPeriod (per t) := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hov := per_add_overlap t
  rw [Nat.add_comm, ← List.getElem?_drop, show per t = t.length - overlap t t from rfl,
    drop_overlap, List.getElem?_take_of_lt (by omega)]

/-- `per t` is the least positive period of `t`. -/
private theorem per_le_of_hasPeriod {α : Type*} [DecidableEq α] {t : List α} {q : ℕ}
    (h : t.HasPeriod q) (hq : 1 ≤ q) : per t ≤ q := by
  by_cases hqt : t.length ≤ q
  · exact (per_le_length t).trans hqt
  rw [not_le] at hqt
  have heq : t.drop q = t.take (t.length - q) := by
    have := List.prefix_iff_eq_take.mp (h.drop_prefix q)
    rwa [List.length_drop] at this
  have := le_overlap (s := t) (t := t) (k := t.length - q) (by omega)
    (by rw [show t.length - (t.length - q) = q by omega]; exact heq)
  unfold per
  omega

private theorem exists_mod_window (a i p : ℕ) (hp : 0 < p) :
    ∃ j, a ≤ j ∧ j < a + p ∧ j % p = i % p := by
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  have := Nat.mod_lt (i + p * a - a) hp
  refine ⟨a + (i + p * a - a) % p, by omega, by omega, ?_⟩
  rw [Nat.add_mod_mod, show a + (i + p * a - a) = i + p * a by omega,
    Nat.add_mul_mod_self_left]

private theorem getElem?_infix {α : Type*} (P u Q : List α) {k : ℕ} (hk : k < u.length) :
    (P ++ u ++ Q)[P.length + k]? = u[k]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), Nat.add_sub_cancel_left]

/-- A period `g` of a factor `u` of a `p`-periodic word extends to the whole word when
`p + g ≤ |u|`. -/
private theorem hasPeriod_of_infix {α : Type*} {r u : List α} {p g : ℕ} (hr : r.HasPeriod p)
    (hp : 0 < p) (hu : u <:+: r) (hug : u.HasPeriod g) (hlen : p + g ≤ u.length) :
    r.HasPeriod g := by
  obtain ⟨P, Q, rfl⟩ := hu
  rw [List.hasPeriod_iff_getElem?] at hug ⊢
  intro i hi
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_mod_window P.length i p hp
  have hl : (P ++ u ++ Q).length = P.length + u.length + Q.length := by
    simp only [List.length_append]
  have e1 : (P ++ u ++ Q)[i]? = (P ++ u ++ Q)[j]? := by
    rw [← List.HasPeriod.getElem?_mod p i _ hr (by omega),
      ← List.HasPeriod.getElem?_mod p j _ hr (by omega), hj3]
  have e2 : (P ++ u ++ Q)[i + g]? = (P ++ u ++ Q)[j + g]? := by
    rw [← List.HasPeriod.getElem?_mod p (i + g) _ hr (by omega),
      ← List.HasPeriod.getElem?_mod p (j + g) _ hr (by omega), Nat.add_mod i, Nat.add_mod j, hj3]
  have k1 := getElem?_infix P u Q (k := j - P.length) (by omega)
  rw [show P.length + (j - P.length) = j by omega] at k1
  have k2 := getElem?_infix P u Q (k := j - P.length + g) (by omega)
  rw [show P.length + (j - P.length + g) = j + g by omega] at k2
  rw [e1, e2, k1, k2]
  exact hug (j - P.length) (by omega)

/-- Through the **periodicity lemma** (Fine and Wilf): two strings sharing a factor of length at
least the sum of their least periods have the same least period. -/
private theorem per_eq_of_common {α : Type*} [DecidableEq α] {r r' u : List α} (hr : r ≠ [])
    (hr' : r' ≠ []) (hu : u <:+: r) (hu' : u <:+: r') (hlen : per r + per r' ≤ u.length) :
    per r = per r' := by
  have hp := one_le_per hr
  have hq := one_le_per hr'
  have hg := ((hasPeriod_per r).infix hu).gcd ((hasPeriod_per r').infix hu') (by omega)
  have hg0 : 0 < (per r).gcd (per r') := Nat.gcd_pos_of_pos_left _ hp
  have hgp : (per r).gcd (per r') ≤ per r := Nat.gcd_le_left _ hp
  have hgq : (per r).gcd (per r') ≤ per r' := Nat.gcd_le_right _ hq
  have h1 := per_le_of_hasPeriod (hasPeriod_of_infix (hasPeriod_per r) hp hu hg (by omega)) hg0
  have h2 := per_le_of_hasPeriod (hasPeriod_of_infix (hasPeriod_per r') hq hu' hg (by omega)) hg0
  omega

/-- `y` fits the periodic pattern of `t`: `y` is a factor of the infinite power of the period
word of `t`. -/
public def Compat {α : Type*} [DecidableEq α] (t y : List α) : Prop :=
  ∃ d, ∀ k < y.length, y[k]? = t[(d + k) % per t]?

/-- A word fits its own periodic pattern. -/
public theorem compat_self {α : Type*} [DecidableEq α] (t : List α) : Compat t t :=
  ⟨0, fun k hk => by rw [Nat.zero_add, List.HasPeriod.getElem?_mod _ _ _ (hasPeriod_per t) hk]⟩

/-- Every factor of a word fitting a periodic pattern fits that pattern too. -/
public theorem Compat.infix {α : Type*} [DecidableEq α] {t m x : List α} (h : Compat t m)
    (hx : x <:+: m) : Compat t x := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨P, Q, rfl⟩ := hx
  refine ⟨d + P.length, fun k hk => ?_⟩
  have := hd (P.length + k) (by simp; omega)
  rw [getElem?_infix P x Q hk] at this
  rw [this, Nat.add_assoc]

/-- Two strings with the same least period `p` sharing a factor of length at least `p` fit
each other's periodic pattern. -/
private theorem compat_of_common {α : Type*} [DecidableEq α] {r r' u : List α}
    (hu : u <:+: r) (hu' : u <:+: r') (hpp : per r' = per r) (hp : 0 < per r)
    (hlen : per r ≤ u.length) : Compat r r' := by
  obtain ⟨P, Q, rfl⟩ := hu
  obtain ⟨P', Q', rfl⟩ := hu'
  have hr' := hasPeriod_per (P' ++ u ++ Q')
  rw [hpp] at hr'
  have hr := hasPeriod_per (P ++ u ++ Q)
  have hpa : P'.length ≤ per (P ++ u ++ Q) * P'.length := Nat.le_mul_of_pos_left _ hp
  refine ⟨P.length + per (P ++ u ++ Q) * P'.length - P'.length, fun k hk => ?_⟩
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_mod_window P'.length k _ hp
  have l1 : (P' ++ u ++ Q').length = P'.length + u.length + Q'.length := by
    simp only [List.length_append]
  have l2 : (P ++ u ++ Q).length = P.length + u.length + Q.length := by
    simp only [List.length_append]
  have e1 : (P' ++ u ++ Q')[k]? = (P' ++ u ++ Q')[j]? := by
    rw [← List.HasPeriod.getElem?_mod _ k _ hr' hk,
      ← List.HasPeriod.getElem?_mod _ j _ hr' (by omega), hj3]
  have e2 : (P' ++ u ++ Q')[j]? = (P ++ u ++ Q)[P.length + (j - P'.length)]? := by
    rw [getElem?_infix P u Q (by omega)]
    have := getElem?_infix P' u Q' (k := j - P'.length) (by omega)
    rwa [show P'.length + (j - P'.length) = j by omega] at this
  have e3 : (P.length + (j - P'.length)) % per (P ++ u ++ Q) =
      (P.length + per (P ++ u ++ Q) * P'.length - P'.length + k) % per (P ++ u ++ Q) := by
    apply Nat.ModEq.add_right_cancel' P'.length
    rw [show P.length + (j - P'.length) + P'.length = P.length + j by omega,
      show P.length + per (P ++ u ++ Q) * P'.length - P'.length + k + P'.length =
        P.length + k + per (P ++ u ++ Q) * P'.length by omega]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mod, hj3, ← Nat.add_mod]
  rw [e1, e2, ← List.HasPeriod.getElem?_mod _ _ _ hr (by omega), e3]

/-- **No other working string fits the pattern of a finished one**: if `ov(x, x)` is at least
`ov(x, y)` and neither of `x`, `y` contains the other, then `y` does not fit the periodic pattern
of `x`; otherwise `ov(x, y)` would exceed `ov(x, x)`. -/
private theorem not_compat {α : Type*} [DecidableEq α] {x y : List α}
    (hxy : ¬ x <:+: y) (hyx : ¬ y <:+: x) (hov : overlap x y ≤ overlap x x) :
    ¬ Compat x y := by
  rintro ⟨d, hd⟩
  have hx0 : x ≠ [] := by
    rintro rfl
    exact hxy List.nil_infix
  have hp := one_le_per hx0
  have hpx := per_le_length x
  have hpo := per_add_overlap x
  have he : d % per x < per x := Nat.mod_lt _ (by omega)
  have hy : ∀ k < y.length, d % per x + k < x.length → y[k]? = x[d % per x + k]? := by
    intro k hk hek
    rw [hd k hk, ← List.HasPeriod.getElem?_mod _ _ _ (hasPeriod_per x) hek, Nat.mod_add_mod]
  by_cases h1 : d % per x + y.length ≤ x.length
  · apply hyx
    rw [List.infix_iff_getElem?]
    refine ⟨d % per x, by omega, fun i hi => ?_⟩
    rw [Nat.add_comm, ← hy i hi (by omega), List.getElem?_eq_getElem hi]
  rw [not_le] at h1
  rcases Nat.eq_zero_or_pos (d % per x) with he0 | he0
  · apply hxy
    rw [List.infix_iff_getElem?]
    refine ⟨0, by omega, fun i hi => ?_⟩
    have := hy i (by omega) (by omega)
    rw [he0, Nat.zero_add] at this
    rw [Nat.add_zero, this, List.getElem?_eq_getElem hi]
  have hpre : x.drop (d % per x) <+: y := by
    rw [List.prefix_iff_getElem?]
    intro i hi
    simp only [List.length_drop] at hi
    rw [hy i (by omega) (by omega), List.getElem_drop, List.getElem?_eq_getElem]
  obtain ⟨y', rfl⟩ := hpre
  have hy' : y' ≠ [] := by
    rintro rfl
    simp only [List.append_nil, List.length_drop] at h1
    omega
  have hxe : x.take (d % per x) ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hx0⟩
  have := le_overlap_append hxe hy' (v := x.drop (d % per x))
  rw [List.take_append_drop, List.length_drop] at this
  omega

/-! ### The invariant of a run -/

/-- The invariant of a run of MGREEDY from `S` with working list `L` and finished list `T`. -/
public structure Inv {α : Type*} [DecidableEq α] (S L T : List (List α)) : Prop where
  nodup : L.Nodup
  free : SubstringFree L
  cover : ∀ s ∈ S, ∃ z, (z ∈ L ∨ z ∈ T) ∧ s <:+: z
  prefL : ∀ x ∈ L, ∃ f ∈ S, f <+: x ∧ ∀ z ∈ L, overlap z x ≤ f.length
  prefT : ∀ t ∈ T, ∃ f ∈ S, f <+: t ∧ overlap t t ≤ f.length
  compatL : ∀ t ∈ T, ∀ y ∈ L, ¬ Compat t y
  compatT : T.Pairwise (fun a b => ¬ Compat b a)

/-- A substring-free starting list without repetitions satisfies the MGREEDY invariant. -/
public theorem inv_init {α : Type*} [DecidableEq α] {S : List (List α)} (hnd : S.Nodup)
    (hfree : SubstringFree S) : Inv S S [] where
  nodup := hnd
  free := hfree
  cover s hs := ⟨s, Or.inl hs, List.infix_refl s⟩
  prefL x hx := ⟨x, hx, List.prefix_refl x, fun z _ => overlap_le_right z x⟩
  prefT _ ht := absurd ht List.not_mem_nil
  compatL _ ht := absurd ht List.not_mem_nil
  compatT := List.Pairwise.nil

/-- Reordering the working list preserves the MGREEDY invariant. -/
public theorem Inv.perm {α : Type*} [DecidableEq α] {S L L' T : List (List α)}
    (hI : Inv S L T) (h : L.Perm L') : Inv S L' T where
  nodup := h.nodup_iff.mp hI.nodup
  free := substringFree_of_subset hI.free h.symm.subset
  cover s hs := by
    obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    exact ⟨z, hz.imp_left fun hz => h.subset hz, hsz⟩
  prefL x hx := by
    obtain ⟨f, hf, hfx, hov⟩ := hI.prefL x (h.symm.subset hx)
    exact ⟨f, hf, hfx, fun z hz => hov z (h.symm.subset hz)⟩
  prefT := hI.prefT
  compatL t ht y hy := hI.compatL t ht y (h.symm.subset hy)
  compatT := hI.compatT

/-- Merging a maximum-overlap pair in the working list preserves the MGREEDY invariant. -/
public theorem inv_merge {α : Type*} [DecidableEq α] {S T : List (List α)} {x y : List α}
    {rest : List (List α)} (hI : Inv S (x :: y :: rest) T)
    (hmax : ∀ a ∈ x :: y :: rest, ∀ b ∈ x :: y :: rest, overlap a b ≤ overlap x y) :
    Inv S (mergeStr x y :: rest) T := by
  obtain ⟨hnd2, hfree2, hK2, hK3, hK4⟩ := merge_inv hI.nodup hI.free fun z hz =>
    hmax _ List.mem_cons_self _ (by simp [hz])
  have hx : x ∈ x :: y :: rest := List.mem_cons_self
  have hy : y ∈ x :: y :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: y :: rest := fun z hz =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  refine ⟨hnd2, hfree2, ?_, ?_, hI.prefT, ?_, hI.compatT⟩
  · intro s hs
    obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    rcases hz with hz | hz
    · simp only [List.mem_cons] at hz
      rcases hz with hz | hz | hz
      · rw [hz] at hsz
        exact ⟨mergeStr x y, Or.inl List.mem_cons_self, hsz.trans (prefix_mergeStr x y).isInfix⟩
      · rw [hz] at hsz
        exact ⟨mergeStr x y, Or.inl List.mem_cons_self, hsz.trans (suffix_mergeStr x y).isInfix⟩
      · exact ⟨z, Or.inl (List.mem_cons_of_mem _ hz), hsz⟩
    · exact ⟨z, Or.inr hz, hsz⟩
  · intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · obtain ⟨f, hf, hfx, hov⟩ := hI.prefL x hx
      refine ⟨f, hf, hfx.trans (prefix_mergeStr x y), fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · rw [hK4]
        exact hov y hy
      · rw [hK2 z hz]
        exact hov z (hr z hz)
    · obtain ⟨f, hf, hfw, hov⟩ := hI.prefL w (hr w hw)
      refine ⟨f, hf, hfw, fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · rw [hK3 w hw]
        exact hov y hy
      · exact hov z (hr z hz)
  · intro t ht w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact fun hc => hI.compatL t ht x hx (hc.infix (prefix_mergeStr x y).isInfix)
    · exact hI.compatL t ht w (hr w hw)

/-- A working word of maximum self-overlap may be finished if no pair has greater overlap. -/
public theorem inv_finish {α : Type*} [DecidableEq α] {S T : List (List α)} {x : List α}
    {rest : List (List α)} (hI : Inv S (x :: rest) T)
    (hmax : ∀ a ∈ x :: rest, ∀ b ∈ x :: rest, overlap a b ≤ overlap x x) :
    Inv S rest (x :: T) := by
  have hx : x ∈ x :: rest := List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: rest := fun z hz => List.mem_cons_of_mem _ hz
  have hxr : x ∉ rest := (List.nodup_cons.mp hI.nodup).1
  refine ⟨(List.nodup_cons.mp hI.nodup).2, substringFree_of_subset hI.free hr, ?_, ?_, ?_, ?_,
    List.Pairwise.cons (fun t ht hc => hI.compatL t ht x hx hc) hI.compatT⟩
  · intro s hs
    obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    refine ⟨z, ?_, hsz⟩
    simp only [List.mem_cons] at hz ⊢
    tauto
  · intro w hw
    obtain ⟨f, hf, hfw, hov⟩ := hI.prefL w (hr w hw)
    exact ⟨f, hf, hfw, fun z hz => hov z (hr z hz)⟩
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with ht | ht
    · rw [ht]
      obtain ⟨f, hf, hfx, hov⟩ := hI.prefL x hx
      exact ⟨f, hf, hfx, hov x hx⟩
    · exact hI.prefT t ht
  · intro t ht y hy
    simp only [List.mem_cons] at ht
    rcases ht with ht | ht
    · rw [ht]
      have hne : x ≠ y := fun h => hxr (h ▸ hy)
      exact not_compat (not_infix_of_ne hI.free hx (hr y hy) hne)
        (not_infix_of_ne hI.free (hr y hy) hx (Ne.symm hne)) (hmax _ hx _ (hr y hy))
    · exact hI.compatL t ht y (hr y hy)

/-- The MGREEDY invariant holds at termination whenever it holds at the start of the run. -/
public theorem run_inv {α : Type*} [DecidableEq α] {S L T R : List (List α)}
    (h : MGreedyReaches L T R) (hI : Inv S L T) : Inv S [] R := by
  induction h with
  | done T => exact hI
  | mergeStep L T i j hij hmax R h ih =>
    have hp := perm_eraseTwo L hij
    have hmax' := forall_mem_of_forall_get hmax
    exact ih (inv_merge (hI.perm hp) fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb))
  | finish L T i hmax R h ih =>
    have hp := perm_eraseIdx L i
    have hmax' := forall_mem_of_forall_get hmax
    exact ih (inv_finish (hI.perm hp) fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb))

/-- The finished strings are distinct: each fits its own periodic pattern. -/
public theorem Inv.nodup_fin {α : Type*} [DecidableEq α] {S L T : List (List α)}
    (hI : Inv S L T) : T.Nodup := by
  refine hI.compatT.imp ?_
  intro a b h hab
  subst hab
  exact h (compat_self a)

/-! ### Distinct cycles share no long factor, and the final count -/

private theorem pairwise_or {α : Type*} {R' : α → α → Prop} {l : List α} (h : l.Pairwise R')
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R' a b ∨ R' b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (h.1 b hb)
    · exact Or.inr (h.1 a ha)
    · exact ih h.2 ha hb

/-- **Strings of distinct cycles overlap little**: two distinct finished strings `r`, `r'` share no
factor of length `per r + per r'`. -/
private theorem common_lt {α : Type*} [DecidableEq α] {R : List (List α)}
    (hR : R.Pairwise (fun a b => ¬ Compat b a)) {r r' : List α} (hr : r ∈ R) (hr' : r' ∈ R)
    (hne : r ≠ r') {u : List α} (hu : u <:+: r) (hu' : u <:+: r') :
    u.length < per r + per r' := by
  by_contra hlen
  rw [not_lt] at hlen
  have hnil : per ([] : List α) = 0 := by simp [per]
  rcases eq_or_ne r [] with h0 | h0
  · subst h0
    have hu0 : u = [] := List.eq_nil_of_infix_nil hu
    subst hu0
    rcases eq_or_ne r' [] with h1 | h1
    · exact hne h1.symm
    · have := one_le_per h1
      simp only [List.length_nil, hnil] at hlen
      omega
  rcases eq_or_ne r' [] with h1 | h1
  · subst h1
    have hu0 : u = [] := List.eq_nil_of_infix_nil hu'
    subst hu0
    have := one_le_per h0
    simp only [List.length_nil, hnil] at hlen
    omega
  have hpp := per_eq_of_common h0 h1 hu hu' hlen
  have hp := one_le_per h0
  have c1 : Compat r r' := compat_of_common hu hu' hpp.symm hp (by omega)
  have c2 : Compat r' r := compat_of_common hu' hu hpp (by omega) (by omega)
  rcases pairwise_or hR hr hr' hne with h | h
  · exact h c2
  · exact h c1

/-- A window lying between the ends of an occurrence of `F` is an infix of `F`. -/
public theorem window_infix {α : Type*} {x F : List α} {a s e : ℕ}
    (hF : (x.drop a).take F.length = F) (has : a ≤ s) (he : e ≤ a + F.length) :
    (x.drop s).take (e - s) <:+: F := by
  have h : (F.drop (s - a)).take (e - s) = (x.drop s).take (e - s) := by
    conv_lhs => rw [← hF]
    rw [List.drop_take, List.drop_drop, show a + (s - a) = s by omega, List.take_take,
      min_eq_left (by omega)]
  rw [← h]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- An infix of `x` starts at some position `a` of `x`. -/
public theorem exists_window_of_infix {α : Type*} {f x : List α} (h : f <:+: x) :
    ∃ a, (x.drop a).take f.length = f ∧ a + f.length ≤ x.length := by
  obtain ⟨P, Q, hPQ⟩ := h
  refine ⟨P.length, ?_, ?_⟩
  · rw [← hPQ, List.append_assoc, List.drop_left, List.take_left]
  · rw [← hPQ]
    simp only [List.length_append]
    omega

/-- **Interval packing**: if each `r` has a representative `F r ∈ S` occurring at `A r` in `x`,
and representatives of distinct `r` share no factor of length `per r + per r'`, then the
occurrences shrunk by `per r` at both ends are disjoint, so `Σ (|F r| - 2 per r) ≤ |x|`. -/
private theorem packing {α : Type*} [DecidableEq α] {S R : List (List α)}
    (hfree : SubstringFree S) (hR : R.Nodup) (x : List α) (F : List α → List α)
    (A : List α → ℕ) (hFS : ∀ r ∈ R, F r ∈ S)
    (hA : ∀ r ∈ R, (x.drop (A r)).take (F r).length = F r ∧ A r + (F r).length ≤ x.length)
    (hK : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ u, u <:+: F r → u <:+: F r' →
      u.length < per r + per r') :
    (R.map fun r => (F r).length - 2 * per r).sum ≤ x.length := by
  let J : List α → Finset ℕ := fun r => Finset.Ico (A r + per r) (A r + (F r).length - per r)
  have hcard : ∀ r, (J r).card = (F r).length - 2 * per r := by
    intro r
    simp only [J, Nat.card_Ico]
    omega
  have hsub : R.toFinset.biUnion J ⊆ Finset.range x.length := by
    rw [Finset.biUnion_subset]
    intro r hr n hn
    rw [List.mem_toFinset] at hr
    simp only [J, Finset.mem_Ico] at hn
    have := (hA r hr).2
    simp only [Finset.mem_range]
    omega
  have hdisj : (R.toFinset : Set (List α)).PairwiseDisjoint J := by
    intro r hr r' hr' hne
    replace hr := List.mem_toFinset.mp (Finset.mem_coe.mp hr)
    replace hr' := List.mem_toFinset.mp (Finset.mem_coe.mp hr')
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    simp only [J, Finset.mem_Ico] at hn hn'
    obtain ⟨hF, hFx⟩ := hA r hr
    obtain ⟨hG, hGx⟩ := hA r' hr'
    have hlen : ∀ s e, e ≤ x.length → ((x.drop s).take (e - s)).length = e - s := by
      intro s e he
      simp only [List.length_take, List.length_drop]
      omega
    rcases (by omega : (A r < A r' ∧ A r + (F r).length < A r' + (F r').length) ∨
        (A r' < A r ∧ A r' + (F r').length < A r + (F r).length) ∨
        (A r' ≤ A r ∧ A r + (F r).length ≤ A r' + (F r').length) ∨
        (A r ≤ A r' ∧ A r' + (F r').length ≤ A r + (F r).length)) with h | h | h | h
    · have := hK r hr r' hr' hne _ (window_infix hF h.1.le le_rfl)
        (window_infix hG le_rfl h.2.le)
      rw [hlen _ _ (by omega)] at this
      omega
    · have := hK r hr r' hr' hne _ (window_infix hF le_rfl h.2.le)
        (window_infix hG h.1.le le_rfl)
      rw [hlen _ _ (by omega)] at this
      omega
    · have h1 := window_infix hG h.1 h.2
      rw [show A r + (F r).length - A r = (F r).length by omega, hF] at h1
      have heq := hfree _ (hFS r hr) _ (hFS r' hr') h1
      have := hK r hr r' hr' hne _ (List.infix_refl _) h1
      rw [← heq] at h
      omega
    · have h1 := window_infix hF h.1 h.2
      rw [show A r' + (F r').length - A r' = (F r').length by omega, hG] at h1
      have heq := hfree _ (hFS r' hr') _ (hFS r hr) h1
      have := hK r hr r' hr' hne _ h1 (List.infix_refl _)
      rw [← heq] at h
      omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_range] at hle
  rw [← List.sum_toFinset _ hR]
  calc ∑ r ∈ R.toFinset, ((F r).length - 2 * per r) = ∑ r ∈ R.toFinset, (J r).card :=
        Finset.sum_congr rfl fun r _ => (hcard r).symm
    _ ≤ x.length := hle

/-- A shortest common superstring exists. -/
public theorem exists_opt {α : Type*} (S : List (List α)) :
    ∃ x, IsSuperstring x S ∧ x.length = optLength S := by
  have h : ({n | ∃ x, IsSuperstring x S ∧ x.length = n} : Set ℕ).Nonempty :=
    ⟨S.flatten.length, show ∃ x, IsSuperstring x S ∧ x.length = S.flatten.length from
      ⟨S.flatten, fun _ hs => List.infix_of_mem_flatten hs, rfl⟩⟩
  exact Nat.sInf_mem h

/-- For an MGREEDY run on a substring-free list without repetitions, the total period of the
finished strings is at most the length of any common superstring of the input. Adding three times
that total period to the superstring length bounds the total length of the finished strings. -/
public theorem wt_le_length {α : Type*} [DecidableEq α] {S R : List (List α)}
    (hR : MGreedyReaches S [] R) (hnd : S.Nodup) (hfree : SubstringFree S) {x : List α}
    (hx : IsSuperstring x S) : wt R ≤ x.length ∧ tlen R ≤ x.length + 3 * wt R := by
  refine ⟨weight_bound hR hnd hfree hx, ?_⟩
  have hI := run_inv hR (inv_init hnd hfree)
  choose! F hFS hFT hFov using hI.prefT
  choose! A hA using fun r (hr : r ∈ R) => exists_window_of_infix (hx (F r) (hFS r hr))
  have hpack := packing hfree hI.nodup_fin x F A hFS hA fun r hr r' hr' hrr u hu hu' =>
    common_lt hI.compatT hr hr' hrr (hu.trans (hFT r hr).isInfix)
      (hu'.trans (hFT r' hr').isInfix)
  have hpt : ∀ r ∈ R, r.length ≤ ((F r).length - 2 * per r) + 3 * per r := by
    intro r hr
    have := per_add_overlap r
    have := hFov r hr
    omega
  calc (R.map List.length).sum
      ≤ (R.map fun r => ((F r).length - 2 * per r) + 3 * per r).sum := List.sum_le_sum hpt
    _ = (R.map fun r => (F r).length - 2 * per r).sum + 3 * wt R := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        rfl
    _ ≤ x.length + 3 * wt R := Nat.add_le_add_right hpack _

section

variable {α : Type*} [DecidableEq α]

/-- **MGREEDY is a 4-approximation, the empty list included.** For a substring-free list `S` of
strings without repetition, possibly empty, for every run of MGREEDY from `S` with an empty
finished list that ends with the finished list `T`, and every reordering `T'` of `T`, the
concatenation of `T'` is a common superstring of `S` of length at most `4 OPT(S)`, where
`OPT(S)` is the length of a shortest common superstring of `S`.

The source proves this from Theorems 8 and 10: MGREEDY builds an optimal cycle cover, and
concatenating the opened cycles of an optimal cycle cover costs at most `4 OPT(S)`. The case of
the empty list, where `T` and `T'` are empty, is derived here.

Source: [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
superstrings* (Section 3, Theorems 8 and 10)][blum1994linear]. -/
public theorem mgreedy_le_four_opt_of_nodup (S : List (List α)) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T)
    (T' : List (List α)) (hT' : T'.Perm T) :
    IsSuperstring T'.flatten S ∧ T'.flatten.length ≤ 4 * optLength S := by
  have hI := run_inv hT (inv_init hnd hfree)
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    exact hsz.trans
      (List.infix_of_mem_flatten (hT'.symm.subset (hz.resolve_left List.not_mem_nil)))
  obtain ⟨x, hx, hxlen⟩ := exists_opt S
  have hW := wt_le_length hT hnd hfree hx
  have hlen : T'.flatten.length = tlen T := by
    rw [List.length_flatten]
    exact (hT'.map _).sum_eq
  rw [hlen, ← hxlen]
  omega

-- `hne` is kept from the wanted statement; `mgreedy_le_four_opt_of_nodup` does not need it.
set_option linter.unusedVariables false in
/-- **MGREEDY is a 4-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Section 3, from
Theorems 8 and 10: MGREEDY builds an optimal cycle cover, and concatenating the opened cycles of an
optimal cycle cover costs at most `4 OPT(S)`): for a nonempty, substring-free list `S` without
repetition, for every run of MGREEDY from `S` with an empty finished list that ends with the
finished list `T`, and every reordering `T'` of `T` (MGREEDY outputs the concatenation of the set
`T` in any order), the concatenation of `T'` is a common superstring of `S` of length at most
`4 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Section 3, Theorems 8 and 10. -/
@[nolint unusedArguments]
public theorem mgreedy_le_four_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T)
    (T' : List (List α)) (hT' : T'.Perm T) :
    IsSuperstring T'.flatten S ∧ T'.flatten.length ≤ 4 * optLength S :=
  mgreedy_le_four_opt_of_nodup S hnd hfree T hT T' hT'

end

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
