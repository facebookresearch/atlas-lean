/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
-- Reuse the public first-maximum split, tail map, and positional-bound lemmas.
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
import Mathlib.Data.List.Triplewise
import Mathlib.Data.List.MinMax

/-! # Moving repeated maxima in two inversion-sequence avoidance classes

After the first global maximum, move its later copies across the lower letters without
changing the order of those letters. This exchanges the forbidden patterns 101 and 110
in families B and C of [Mansour, Theorem 10, p. 33](https://math.colgate.edu/~integers/y76/y76.pdf#page=33).

The paper's Theorem 10 also claims $|I_n(A_{101})| = |I_n(A_{110})|$ for all $n$, where
$A_\tau = \{100, \tau, 102, 120, 201\}$; that claim is false, since for $n = 6$ the two counts
are $206$ and $205$. No declaration here states that family.
-/

namespace MetaMathlibExt
namespace RepeatedMaximum

open FiveClasses (first_max changeTail changeTail_join bound_parts bound_join)
open invSeq_wilf_000_010_100_120_101_110 (IsInversion)

private def pats (strict early : Bool) : Set (Fin 3 → ℕ) :=
  {if strict then ![1, 0, 0] else ![2, 0, 1], if early then ![1, 0, 1] else ![1, 1, 0],
    ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}

private def Lower (strict : Bool) (x y : ℕ) : Prop := if strict then x < y else x = y

private def OK (s e : Bool) (x y z : ℕ) : Prop :=
  (x < y → x ≤ z) ∧ (y < x → z ≤ x) ∧ (y < x → z < x → Lower s y z) ∧
    (if e then x = z → x ≤ y else x = y → x ≤ z)

private lemma ok_iff (s e : Bool) (x y z : ℕ) :
    OK s e x y z ↔ ∀ b ∈ pats s e, ¬ InvSeqPatternSameOrder x y z b := by
  have h100 : InvSeqPatternSameOrder x y z ![1, 0, 0] ↔ y = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h101 : InvSeqPatternSameOrder x y z ![1, 0, 1] ↔ x = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h102 : InvSeqPatternSameOrder x y z ![1, 0, 2] ↔ y < x ∧ x < z := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h110 : InvSeqPatternSameOrder x y z ![1, 1, 0] ↔ x = y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h120 : InvSeqPatternSameOrder x y z ![1, 2, 0] ↔ z < x ∧ x < y := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h201 : InvSeqPatternSameOrder x y z ![2, 0, 1] ↔ y < z ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h210 : InvSeqPatternSameOrder x y z ![2, 1, 0] ↔ z < y ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  cases s <;> cases e <;> simp [pats, OK, Lower, h100, h101, h102, h110, h120, h201, h210] <;>
    omega

private lemma sorted_ok (s e : Bool) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    l.Triplewise (OK s e) := by
  rw [List.triplewise_iff_getElem]; intro i j k hij hjk hk
  have h := List.pairwise_iff_getElem.mp hl
  have h₁ := h i j (by omega) (by omega) hij
  have h₂ := h j k (by omega) hk hjk
  cases e <;> simp [OK] <;> omega

private def arrange (early : Bool) (a h : ℕ) (low : List ℕ) :=
  if early then List.replicate h a ++ low else low ++ List.replicate h a

private lemma split_tail {s e : Bool} {a : ℕ} (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a)
    (hp : r.Pairwise (OK s e a)) :
    ∃ h l, r = arrange e a h l ∧ (∀ x ∈ l, x < a) ∧ l.Pairwise (Lower s) := by
  induction r with
  | nil => exact ⟨0, [], by simp [arrange], by simp, by simp⟩
  | cons x r ih =>
    obtain ⟨hx, hr⟩ := List.forall_mem_cons.mp hb
    obtain ⟨hx₁, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨h, l, rfl, hl, hs⟩ := ih hr hp
    have memL (y) (hy : y ∈ l) : y ∈ arrange e a h l := by cases e <;> simp [arrange, hy]
    by_cases eq : x = a
    · subst x
      cases e with
      | true => exact ⟨h + 1, l, by simp [arrange, List.replicate_succ], hl, hs⟩
      | false =>
        have emp : l = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr; intro y hy
          have ha := (hx₁ y (memL y hy)).2.2.2
          exact (hl y hy).not_ge (ha rfl)
        subst l; exact ⟨h + 1, [], by simp [arrange, List.replicate_succ], by simp, by simp⟩
    · have hxa := lt_of_le_of_ne hx eq
      have hs' : (x :: l).Pairwise (Lower s) := List.pairwise_cons.mpr
        ⟨fun y hy ↦ (hx₁ y (memL y hy)).2.2.1 hxa (hl y hy), hs⟩
      refine ⟨h, x :: l, ?_, List.forall_mem_cons.mpr ⟨hxa, hl⟩, hs'⟩
      cases e with
      | false => rfl
      | true =>
        have hz : h = 0 := by
          by_contra hn
          have ha := (hx₁ a (by simp [arrange, hn])).2.2.2
          exact hxa.not_ge (ha rfl)
        simp [arrange, hz]

private lemma block_ok {s e : Bool} {a h : ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < a) (hs : l.Pairwise (Lower s)) :
    (a :: arrange e a h l).Triplewise (OK s e) := by
  have sorted : l.Pairwise (· ≤ ·) :=
    hs.imp (fun {x y} h ↦ by cases s <;> simp [Lower] at h <;> omega)
  have rep (j : ℕ) : (List.replicate j a).Pairwise (· ≤ ·) :=
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have pairs (early : Bool) : l.Pairwise (OK s early a) := by
    apply hs.imp_of_mem; intro x y hx hy hxy
    have hx' := hl x hx; have hy' := hl y hy
    cases early <;> simp [OK, hxy] <;> omega
  cases e with
  | true =>
    change (a :: (List.replicate h a ++ l)).Triplewise _
    rw [← List.cons_append, ← List.replicate_succ]
    apply List.triplewise_append.mpr
    refine ⟨sorted_ok _ _ (rep _), sorted_ok _ _ sorted, ?_, ?_⟩
    · intro x hx; obtain rfl := List.eq_of_mem_replicate hx; exact pairs true
    · intro y hy; apply List.pairwise_replicate.mpr; right; simp [OK]
  | false =>
    apply List.triplewise_cons.mpr
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨pairs false, List.pairwise_replicate.mpr (Or.inr (by simp [OK])), ?_⟩
      intro x hx y hy; obtain rfl := List.eq_of_mem_replicate hy
      have hx' := hl x hx; simp [OK]
    · apply sorted_ok; apply List.pairwise_append.mpr
      exact ⟨sorted, rep _, fun x hx y hy ↦ (List.eq_of_mem_replicate hy) ▸ (hl x hx).le⟩

-- The data held fixed by moving the extra maxima: the increasing prefix (ties allowed),
-- its first global maximum, and the lower tail. A prefix value may equal a lower value.
private structure Shape (s : Bool) (p : List ℕ) (a : ℕ) (l : List ℕ) : Prop where
  sortedPrefix : p.Pairwise (· ≤ ·)
  below : ∀ x ∈ p, x < a
  cross : ∀ x ∈ p, ∀ y ∈ l, x ≤ y
  lower : ∀ y ∈ l, y < a
  ordered : l.Pairwise (Lower s)

private lemma mem_arrange (e : Bool) (a h x : ℕ) (l : List ℕ) :
    x ∈ arrange e a h l ↔ x ∈ l ∨ h ≠ 0 ∧ x = a := by
  cases e <;> simp [arrange, List.mem_replicate, or_comm]

private lemma extract {s e : Bool} {w : List ℕ} (hn : 0 < w.length)
    (hw : w.Triplewise (OK s e)) :
    ∃ p a h l, w = p ++ a :: arrange e a h l ∧ Shape s p a l := by
  let a := w.maximum_of_length_pos hn
  obtain ⟨p, r, he, hp, hr⟩ := first_max a w (List.maximum_of_length_pos_mem hn)
    (fun x hx ↦ List.le_maximum_of_mem hx (List.coe_maximum_of_length_pos hn).symm)
  rw [he] at hw
  obtain ⟨_, ht, hcross, hpre⟩ := List.triplewise_append.mp hw
  obtain ⟨h, l, rfl, hl, hs⟩ := split_tail r hr (List.triplewise_cons.mp ht).1
  refine ⟨p, a, h, l, he, ⟨?_, hp, ?_, hl, hs⟩⟩
  · apply (hpre a (by simp)).imp_of_mem; intro x y hx hy hxy
    have h := hxy.2.1; have := hp x hx; omega
  · intro x hx y hy
    exact ((List.pairwise_cons.mp (hcross x hx)).1 y ((mem_arrange ..).mpr (Or.inl hy))).1 (hp x hx)

private lemma assemble {s : Bool} {p l : List ℕ} {a : ℕ} (sh : Shape s p a l) (h : ℕ) (e : Bool) :
    (p ++ a :: arrange e a h l).Triplewise (OK s e) := by
  have sep (x) (hx : x ∈ p) (y) (hy : y ∈ a :: arrange e a h l) : x ≤ y := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (sh.below _ hx).le
    · rcases (mem_arrange ..).mp hy with hy | ⟨_, rfl⟩
      · exact sh.cross _ hx _ hy
      · exact (sh.below _ hx).le
  apply List.triplewise_append.mpr
  refine ⟨sorted_ok s e sh.sortedPrefix, block_ok sh.lower sh.ordered, ?_, ?_⟩
  · intro x hx; apply List.pairwise_of_forall_mem_list; intro y hy z hz
    have := sep _ hx _ hy; have := sep _ hx _ hz
    cases e <;> simp [OK] <;> omega
  · intro z hz; apply sh.sortedPrefix.imp_of_mem; intro x y hx hy hxy
    have := sep _ hy _ hz
    cases e <;> simp [OK] <;> omega

private def format (e : Bool) (a : ℕ) (r : List ℕ) :=
  arrange e a (r.count a) (r.filter (· != a))

private lemma format_arrange {a : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < a) (h : ℕ) (e f : Bool) :
    format f a (arrange e a h l) = arrange f a h l := by
  have hnot : a ∉ l := fun hm ↦ (hl a hm).false
  have keep : l.filter (· != a) = l := List.filter_eq_self.mpr fun x hx ↦ by simp [(hl x hx).ne]
  cases e <;> simp [format, arrange, keep, List.count_eq_zero.mpr hnot]

private lemma bound_arrange {a : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < a) (h : ℕ) (e : Bool) :
    ∀ x ∈ arrange e a h l, x ≤ a := by
  intro x hx; rcases (mem_arrange ..).mp hx with hx | ⟨_, rfl⟩
  · exact (hl x hx).le
  · exact le_rfl

private lemma change {s e : Bool} {p l : List ℕ} {a : ℕ} (sh : Shape s p a l) (h : ℕ) (f : Bool) :
    changeTail (format f) (p ++ a :: arrange e a h l) = p ++ a :: arrange f a h l := by
  rw [changeTail_join _ _ _ _ sh.below (bound_arrange sh.lower h e), format_arrange sh.lower]

private abbrev Words (s e : Bool) (n : ℕ) :=
  {w : List ℕ // w.Triplewise (OK s e) ∧ IsInversion w ∧ w.length = n}

private noncomputable def move {s e : Bool} {n : ℕ} (f : Bool) (w : Words s e n) : Words s f n := by
  refine ⟨changeTail (format f) w.1, ?_⟩
  obtain ⟨w, ht, hb, rfl⟩ := w
  by_cases hn : 0 < w.length
  · obtain ⟨p, a, h, l, rfl, sh⟩ := extract hn ht
    rw [change sh h f]
    obtain ⟨hp, ha⟩ := bound_parts _ _ _ hb
    refine ⟨assemble sh h f, bound_join _ _ _ hp ha (bound_arrange sh.lower h f), ?_⟩
    cases e <;> cases f <;> simp [arrange, Nat.add_comm]
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w; simp [changeTail, IsInversion]

private lemma move_back {s e : Bool} {n : ℕ} (f : Bool) (w : Words s e n) :
    move e (move f w) = w := by
  apply Subtype.ext
  change changeTail (format e) (changeTail (format f) w.1) = w.1
  by_cases hn : 0 < w.1.length
  · obtain ⟨p, a, h, l, he, sh⟩ := extract hn w.2.1
    rw [he, change sh h f, change sh h e]
  · rw [show w.1 = [] from List.length_eq_zero_iff.mp (by omega)]; simp [changeTail]

private lemma avoid_iff (s e : Bool) {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).Triplewise (OK s e) ↔ ∀ b ∈ pats s e, ¬ InvSeqContainsPattern f b := by
  have htrip : (List.ofFn f).Triplewise (OK s e) ↔
      ∀ i j k : Fin n, i < j → j < k → OK s e (f i) (f j) (f k) := by
    rw [List.triplewise_iff_getElem]
    constructor
    · intro h i j k hij hjk
      simpa using h i.val j.val k.val hij hjk (by simp)
    · intro h i j k hij hjk hk
      have hk' : k < n := by simpa using hk
      simpa using h ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk'⟩ hij hjk
  rw [htrip]
  constructor
  · intro h b hb hc
    obtain ⟨i, j, k, hij, hjk, hs⟩ := (invSeqContainsPattern_iff_exists_indices f b).mp hc
    exact (ok_iff s e _ _ _).mp (h i j k hij hjk) b hb hs
  · intro h i j k hij hjk
    exact (ok_iff s e _ _ _).mpr fun b hb hs =>
      h b hb ((invSeqContainsPattern_iff_exists_indices f b).mpr ⟨i, j, k, hij, hjk, hs⟩)

private noncomputable def asList (s e : Bool) (n : ℕ) :
    {f : Fin n → ℕ // (∀ i, f i ≤ i) ∧ ∀ b ∈ pats s e, ¬ InvSeqContainsPattern f b} ≃
      Words s e n := by
  have bound (f : Fin n → ℕ) : IsInversion (List.ofFn f) ↔ ∀ i, f i ≤ i := by
    simp [IsInversion, Fin.forall_iff]
  refine Equiv.ofBijective (fun f => ⟨List.ofFn f.1, (avoid_iff s e f.1).mpr f.2.2,
    (bound f.1).mpr f.2.1, List.length_ofFn⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, ht, hb, rfl⟩
    refine ⟨⟨l.get, (bound l.get).mp ?_, (avoid_iff s e l.get).mp ?_⟩,
      Subtype.ext (List.ofFn_get l)⟩
    · simpa using hb
    · simpa using ht

private lemma count_eq (s : Bool) :
    invSeqAvoidCount (pats s true) = invSeqAvoidCount (pats s false) := by
  funext n
  let E : Words s true n ≃ Words s false n :=
    ⟨move false, move true, move_back false, move_back true⟩
  exact Nat.card_congr ((asList s true n).trans (E.trans (asList s false n).symm))

end RepeatedMaximum

/-- **I-Wilf-equivalence of 101 and 110 alongside 102, 120, 210.** Write a length-3 pattern as the
word of its values, so $101$ is the pattern $(1, 0, 1)$, and for a set $S$ of patterns let
$|I_n(S)|$ be the number of inversion sequences of length $n$ that avoid every pattern in $S$.
Let $B_\tau = \{100, \tau, 102, 120, 210\}$ and $C_\tau = \{\tau, 102, 120, 201, 210\}$. Then for
every $n \ge 0$, $|I_n(B_{101})| = |I_n(B_{110})|$ and $|I_n(C_{101})| = |I_n(C_{110})|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 10 (`integers-2024-A76-thm-10`). -/
public theorem invSeq_wilf_102_120_101_110_parts_B_C :
    invSeqAvoidCount ({![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![1, 0, 0], ![1, 1, 0], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![1, 1, 0], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) := by
  refine ⟨RepeatedMaximum.count_eq true, ?_⟩
  convert RepeatedMaximum.count_eq false using 2 <;>
    ext b <;> simp only [RepeatedMaximum.pats, Bool.false_eq_true, ite_false, ite_true,
      Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

end MetaMathlibExt
