/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns

/-!
# Weak-ascent Wilf equivalence in Class 206

Splitting at the first maximum expresses the four avoidance families as a weakly increasing prefix
and a constrained tail. An encoding of strictly increasing smaller letters interspersed with
maxima, reversal of a weakly decreasing tail, and moving repeated maxima give length-preserving
bijections to the fourth family. The prefix and maximum stay fixed, preserving the weak-ascent
bounds.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 10 (`integers-2025-A80-thm-10`).
-/

namespace MetaMathlibExt

private def sparse (lo hi : ℕ) : List ℕ → Prop
  | [] => True
  | a :: t => if a = hi then sparse lo hi t else lo ≤ a ∧ a < hi ∧ sparse (a + 1) hi t

private def encode (lo hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => if a = hi then lo :: encode lo hi t else (a + 1) :: encode (a + 1) hi t

private def decode (lo hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => if a = lo then hi :: decode lo hi t else (a - 1) :: decode a hi t

private theorem encode_spec (lo hi : ℕ) (t : List ℕ) (hl : lo ≤ hi) (ht : sparse lo hi t) :
    (encode lo hi t).length = t.length ∧
      (encode lo hi t).Pairwise (· ≤ ·) ∧
      (∀ a ∈ encode lo hi t, lo ≤ a ∧ a ≤ hi) ∧
      decode lo hi (encode lo hi t) = t := by
  induction t generalizing lo with
  | nil => simp [encode, decode]
  | cons a t ih =>
    by_cases ha : a = hi
    · subst a
      have ih' := ih lo hl (by simpa [sparse] using ht)
      rw [encode, ite_eq_left (rfl : hi = hi)]
      change (lo :: encode lo hi t).length = (hi :: t).length ∧
        (lo :: encode lo hi t).Pairwise (· ≤ ·) ∧
        (∀ b ∈ lo :: encode lo hi t, lo ≤ b ∧ b ≤ hi) ∧
        decode lo hi (lo :: encode lo hi t) = hi :: t
      refine ⟨by simp [ih'.1], List.pairwise_cons.mpr
        ⟨fun b hb => (ih'.2.2.1 b hb).1, ih'.2.1⟩, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨le_rfl, hl⟩
        · exact ih'.2.2.1 b hb
      · simp [decode, ih'.2.2.2]
    · obtain ⟨hla, hah, ht⟩ : lo ≤ a ∧ a < hi ∧ sparse (a + 1) hi t := by
        simpa [sparse, ha] using ht
      have ih' := ih (a + 1) (by omega) ht
      have hn : a + 1 ≠ lo := by omega
      rw [encode, ite_eq_right ha]
      refine ⟨by simp [ih'.1], List.pairwise_cons.mpr
        ⟨fun b hb => (ih'.2.2.1 b hb).1, ih'.2.1⟩, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨by omega, by omega⟩
        · exact ⟨by have := (ih'.2.2.1 b hb).1; omega, (ih'.2.2.1 b hb).2⟩
      · simp [decode, hn, ih'.2.2.2]

private theorem decode_spec (lo hi : ℕ) (t : List ℕ) (hl : lo ≤ hi)
    (hs : t.Pairwise (· ≤ ·)) (hb : ∀ a ∈ t, lo ≤ a ∧ a ≤ hi) :
    (decode lo hi t).length = t.length ∧ sparse lo hi (decode lo hi t) ∧
      encode lo hi (decode lo hi t) = t := by
  induction t generalizing lo with
  | nil => simp [decode, sparse, encode]
  | cons a t ih =>
    obtain ⟨hat, hsorted⟩ := List.pairwise_cons.mp hs
    obtain ⟨hla, hah⟩ := hb a (by simp)
    by_cases ha : a = lo
    · subst a
      have ih' := ih lo hl hsorted (fun b h => hb b (by simp [h]))
      simp [decode, sparse, encode, ih'.1, ih'.2.1, ih'.2.2]
    · have han : 0 < a := by omega
      have ih' := ih a hah hsorted (fun b h => ⟨hat b h, (hb b (by simp [h])).2⟩)
      have ha' : a - 1 ≠ hi := by omega
      have he : a - 1 + 1 = a := by omega
      simp [decode, ha, sparse, ha', encode, he, ih'.1, ih'.2.1, ih'.2.2]
      omega

private inductive Family where
  | a | b | c | d

private def patterns : Family → Finset (List ℕ)
  | .a => {[1, 0, 0], [1, 0, 2], [1, 2, 0], [2, 1, 0]}
  | .b => {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]}
  | .c => {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]}
  | .d => {[1, 0, 2], [1, 1, 0], [1, 2, 0], [2, 1, 0]}

private def bad (s : Family) (a b c : ℕ) : Prop :=
  (b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨
    match s with
    | .a => c ≤ b ∧ b < a
    | .b => (a = c ∧ b < a) ∨ (b < c ∧ c < a)
    | .c => (a = c ∧ b < a) ∨ (c < b ∧ b < a)
    | .d => (a = b ∧ c < a) ∨ (c < b ∧ b < a)

private def avoid (s : Family) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c].Sublist w → ¬ bad s a b c

private def tailRel (s : Family) (hi a b : ℕ) : Prop :=
  match s with
  | .a => a = hi ∨ b = hi ∨ a < b
  | .b => b ≤ a
  | .c => a = hi ∨ (a ≤ b ∧ b < hi)
  | .d => a ≤ b

private theorem avoid_patterns (s : Family) (w : List ℕ) :
    (∀ p ∈ patterns s, ¬ ContainsPattern w p) ↔ avoid s w := by
  have hlen (p : List ℕ) (hp : p ∈ patterns s) : p.length = 3 := by
    cases s <;> simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hp
    all_goals rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have hbad (a b c : ℕ) : bad s a b c ↔ ∃ p ∈ patterns s,
      ∀ i < 3, ∀ j < 3,
        ([a, b, c].getD i 0 < [a, b, c].getD j 0 ↔ p.getD i 0 < p.getD j 0) := by
    cases s <;> simp only [patterns, bad, Finset.mem_insert, Finset.mem_singleton,
      Nat.forall_lt_succ_left, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    all_goals simp [or_and_right, exists_or]; omega
  constructor
  · intro hw a b c ht hb
    obtain ⟨p, hp, ho⟩ := (hbad a b c).mp hb
    exact hw p hp ⟨[a, b, c], ht, (hlen p hp).symm, by
      simpa only [hlen p hp] using ho⟩
  · intro hw p hp h
    obtain ⟨t, ht, hl, ho⟩ := h
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (hl.trans (hlen p hp))
    apply hw a b c ht
    exact (hbad a b c).mpr ⟨p, hp, by simpa only [hlen p hp] using ho⟩

private theorem canonical_avoid (s : Family) (p t : List ℕ) (hi : ℕ)
    (hp : ∀ a ∈ p, a < hi) (ht : ∀ a ∈ t, a ≤ hi) :
    avoid s (p ++ hi :: t) ↔ p.Pairwise (· ≤ ·) ∧
      (∀ a ∈ p, ∀ b ∈ t, a ≤ b) ∧ t.Pairwise (tailRel s hi) := by
  constructor
  · intro hw
    refine ⟨List.pairwise_of_forall_sublist ?_, ?_,
      List.pairwise_of_forall_sublist ?_⟩
    · intro a b hab
      have hs : [a, b, hi].Sublist (p ++ hi :: t) := by
        simpa using hab.append (by simp : [hi].Sublist (hi :: t))
      have h := hw a b hi hs
      have ha := hp a (hab.subset (by simp))
      cases s <;> simp only [bad] at h <;> omega
    · intro a ha b hb
      have hs : [a, hi, b].Sublist (p ++ hi :: t) := by
        simpa using (List.singleton_sublist.mpr ha).append
          ((List.singleton_sublist.mpr hb).cons_cons hi)
      have h := hw a hi b hs
      have ha' := hp a ha
      cases s <;> simp only [bad] at h <;> omega
    · intro a b hab
      have hs : [hi, a, b].Sublist (p ++ hi :: t) :=
        (hab.cons_cons hi).trans (List.sublist_append_right p (hi :: t))
      have h := hw hi a b hs
      have ha := ht a (hab.subset (by simp))
      have hb := ht b (hab.subset (by simp))
      cases s <;> simp only [bad, tailRel] at * <;> omega
  · rintro ⟨hs, hcross, hr⟩
    have htail : avoid s (hi :: t) := by
      intro a b c habc
      rcases List.cons_sublist_cons'.mp habc with habc | ⟨rfl, hbc⟩
      · have hab : [a, b].Sublist t := (by simp : [a, b].Sublist [a, b, c]).trans habc
        have hac : [a, c].Sublist t := (by simp : [a, c].Sublist [a, b, c]).trans habc
        have hbc : [b, c].Sublist t := (by simp : [b, c].Sublist [a, b, c]).trans habc
        have hab' := hr.forall_sublist hab
        have hac' := hr.forall_sublist hac
        have hbc' := hr.forall_sublist hbc
        have ha := ht a (habc.subset (by simp))
        have hb := ht b (habc.subset (by simp))
        have hc := ht c (habc.subset (by simp))
        cases s <;> simp only [bad, tailRel] at * <;> omega
      · have hbc' := hr.forall_sublist hbc
        have hb := ht b (hbc.subset (by simp))
        have hc := ht c (hbc.subset (by simp))
        cases s <;> simp only [bad, tailRel] at * <;> omega
    induction p with
    | nil => exact htail
    | cons a p ih =>
      obtain ⟨hap, hs⟩ := List.pairwise_cons.mp hs
      have ih' := ih (fun b hb => hp b (by simp [hb])) hs
        (fun b hb => hcross b (by simp [hb]))
      intro b c d hbcd
      rcases List.cons_sublist_cons'.mp hbcd with hbcd | ⟨heq, hcd⟩
      · exact ih' b c d hbcd
      · subst b
        have hmin : ∀ x ∈ p ++ hi :: t, a ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hap x hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact (hp a (by simp)).le
            · exact hcross a (by simp) x hx
        have hc := hmin c (hcd.subset (by simp))
        have hd := hmin d (hcd.subset (by simp))
        cases s <;> simp only [bad] <;> omega

private theorem canonical_weak (p t : List ℕ) (hi : ℕ) (ht : ∀ a ∈ t, a ≤ hi) :
    IsWeakAscentSeq (p ++ hi :: t) ↔ IsWeakAscentSeq (p ++ [hi]) := by
  have htake (w : List ℕ) (k : ℕ) (hw : IsWeakAscentSeq w) :
      IsWeakAscentSeq (w.take k) := by
    refine ⟨?_, ?_⟩
    · intro h
      have hlen : 0 < w.length := by
        have : (w.take k).length = min k w.length := List.length_take
        omega
      simpa only [List.getElem_take] using hw.1 hlen
    · intro i hi
      have hiw : i < w.length := (lt_min_iff.mp (by simpa using hi)).2
      have hik : i ≤ k := by have : (w.take k).length = min k w.length := List.length_take; omega
      simpa only [List.getElem_take, List.take_take, Nat.min_eq_left hik] using hw.2 i hiw
  have hmono (u v : List ℕ) : wordWeakAscents u ≤ wordWeakAscents (u ++ v) := by
    induction u using wordWeakAscents.induct with
    | case1 => exact Nat.zero_le _
    | case2 a => exact Nat.zero_le _
    | case3 a b u ih =>
      simpa only [List.cons_append, wordWeakAscents] using
        Nat.add_le_add_left ih (if a ≤ b then 1 else 0)
  constructor
  · intro hw
    have h := htake (p ++ hi :: t) (p.length + 1) hw
    simpa [List.take_append, List.take_of_length_le (Nat.le_succ p.length)] using h
  · intro hw
    have hhi := hw.2 p.length (by simp)
    simp only [List.getElem_append_right (by omega : p.length ≤ p.length), Nat.sub_self,
      List.getElem_cons_zero, List.take_append, List.take_length, Nat.sub_self,
      List.take_zero, List.append_nil] at hhi
    rw [← List.singleton_append, ← List.append_assoc]
    refine ⟨?_, ?_⟩
    · intro h
      simpa only [List.getElem_append_left (by simp : 0 < (p ++ [hi]).length)] using hw.1 (by simp)
    · intro i h
      by_cases hip : i < (p ++ [hi]).length
      · simpa only [List.getElem_append_left hip,
          List.take_append_of_le_length hip.le] using hw.2 i hip
      · have hle : (p ++ [hi]).length ≤ i := by omega
        have hit : i - (p ++ [hi]).length < t.length := by
          have htlen : ((p ++ [hi]) ++ t).length = (p ++ [hi]).length + t.length :=
            List.length_append
          omega
        have ha := ht (t[i - (p ++ [hi]).length]) (List.getElem_mem hit)
        rw [List.getElem_append_right hle]
        apply ha.trans
        apply hhi.trans
        apply Nat.add_le_add_right
        have hip' : p.length ≤ i := by
          simp only [List.length_append, List.length_singleton] at hle
          omega
        simpa only [List.append_assoc, List.singleton_append, List.take_append,
          List.take_of_length_le hip'] using hmono p ((hi :: t).take (i - p.length))

private theorem sparse_iff (lo hi : ℕ) (t : List ℕ) (hl : lo ≤ hi) :
    sparse lo hi t ↔ (∀ a ∈ t, lo ≤ a ∧ a ≤ hi) ∧ t.Pairwise (tailRel .a hi) := by
  induction t generalizing lo with
  | nil => simp [sparse]
  | cons a t ih =>
    constructor
    · intro h
      by_cases ha : a = hi
      · subst a
        have ih' := (ih lo hl).mp (by simpa [sparse] using h)
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ih'.2⟩⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨hl, le_rfl⟩
          · exact ih'.1 b hb
        · intro b _
          exact Or.inl rfl
      · obtain ⟨hla, hah, h⟩ : lo ≤ a ∧ a < hi ∧ sparse (a + 1) hi t := by
          simpa [sparse, ha] using h
        have ih' := (ih (a + 1) (by omega)).mp h
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ih'.2⟩⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨hla, hah.le⟩
          · exact ⟨by have := (ih'.1 b hb).1; omega, (ih'.1 b hb).2⟩
        · intro b hb
          exact Or.inr (Or.inr (by have := (ih'.1 b hb).1; omega))
    · rintro ⟨hb, hr⟩
      obtain ⟨har, hr⟩ := List.pairwise_cons.mp hr
      have hba := hb a (by simp)
      by_cases ha : a = hi
      · rw [sparse, ite_eq_left ha]
        exact (ih lo hl).mpr ⟨fun b h => hb b (by simp [h]), hr⟩
      · have hah : a < hi := by omega
        rw [sparse, ite_eq_right ha]
        refine ⟨hba.1, hah, (ih (a + 1) (by omega)).mpr ⟨?_, hr⟩⟩
        intro b h
        have hbb := hb b (by simp [h])
        have hab := har b h
        simp only [tailRel] at hab
        exact ⟨by omega, hbb.2⟩

private theorem tail_form (front : Bool) (lo hi : ℕ) (t : List ℕ)
    (hs : t.Pairwise (tailRel (if front then .c else .d) hi))
    (hb : ∀ a ∈ t, lo ≤ a ∧ a ≤ hi) :
    ∃ k v, t = (if front then List.replicate k hi ++ v else v ++ List.replicate k hi) ∧
      v.Pairwise (· ≤ ·) ∧ ∀ a ∈ v, lo ≤ a ∧ a < hi := by
  induction t with
  | nil => exact ⟨0, [], by simp, List.Pairwise.nil, by simp⟩
  | cons a t ih =>
    obtain ⟨hat, hst⟩ := List.pairwise_cons.mp hs
    obtain ⟨k, v, he, hv, hbv⟩ := ih hst (fun b h => hb b (by simp [h]))
    obtain ⟨hla, hah⟩ := hb a (by simp)
    by_cases ha : a = hi
    · subst a
      cases front with
      | true =>
        refine ⟨k + 1, v, ?_, hv, hbv⟩
        simpa [List.replicate_succ] using congrArg (List.cons hi) he
      | false =>
        cases v with
        | nil =>
          refine ⟨k + 1, [], ?_, List.Pairwise.nil, by simp⟩
          simpa [List.replicate_succ] using congrArg (List.cons hi) he
        | cons b v =>
          have hm : b ∈ t := by simp [he]
          have hh := hat b hm
          have hb' := hbv b (by simp)
          simp only [Bool.false_eq_true, ite_false, tailRel] at hh
          omega
    · have hah' : a < hi := by omega
      cases front with
      | true =>
        cases k with
        | zero =>
          have htv : t = v := by simpa using he
          refine ⟨0, a :: v, by simp [htv], List.pairwise_cons.mpr ⟨?_, hv⟩, ?_⟩
          · intro b hb
            have hh := hat b (htv.symm ▸ hb)
            simp only [ite_true, tailRel] at hh
            omega
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨hla, hah'⟩
            · exact hbv b hb
        | succ k =>
          have hm : hi ∈ t := by simp [he, List.replicate_succ]
          have hh := hat hi hm
          simp only [ite_true, tailRel] at hh
          omega
      | false =>
        refine ⟨k, a :: v, by simpa using congrArg (List.cons a) he,
          List.pairwise_cons.mpr ⟨?_, hv⟩, ?_⟩
        · intro b hb
          have hh := hat b (by simp [he, hb])
          simpa only [Bool.false_eq_true, ite_false, tailRel] using hh
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨hla, hah'⟩
          · exact hbv b hb

private def roll (front : Bool) (hi : ℕ) (t : List ℕ) : List ℕ :=
  let low := t.filter (· != hi)
  let high := List.replicate (t.count hi) hi
  if front then high ++ low else low ++ high

private theorem flat_spec (front : Bool) (lo hi k : ℕ) (v : List ℕ) (hl : lo ≤ hi)
    (hv : v.Pairwise (· ≤ ·)) (hb : ∀ a ∈ v, lo ≤ a ∧ a < hi) :
    let t := if front then List.replicate k hi ++ v else v ++ List.replicate k hi
    (∀ a ∈ t, lo ≤ a ∧ a ≤ hi) ∧
      t.Pairwise (tailRel (if front then .c else .d) hi) ∧
      roll (!front) hi t =
        (if front then v ++ List.replicate k hi else List.replicate k hi ++ v) := by
  have hn : hi ∉ v := by intro h; have := (hb hi h).2; omega
  have hf : v.filter (· != hi) = v := List.filter_eq_self.mpr (by
    intro a ha
    simpa using (hb a ha).2.ne)
  have hb' : ∀ a ∈ List.replicate k hi, lo ≤ a ∧ a ≤ hi := by
    intro a ha
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
    exact ⟨hl, le_rfl⟩
  cases front
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, List.pairwise_append.mpr ⟨hv,
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ⟨(hb a ha).1, (hb a ha).2.le⟩
      · exact hb' a ha
    · intro a ha b h
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      exact (hb a ha).2.le
    · simp [roll, List.filter_append, hf, List.count_eq_zero.mpr hn]
  · simp only [ite_true]
    refine ⟨?_, List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr (Or.inl rfl)), ?_, ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hb' a ha
      · exact ⟨(hb a ha).1, (hb a ha).2.le⟩
    · apply List.pairwise_of_forall_sublist
      intro a b hab
      exact Or.inr ⟨hv.forall_sublist hab, (hb b (hab.subset (by simp))).2⟩
    · intro a ha b _
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
      exact Or.inl rfl
    · simp [roll, List.filter_append, hf, List.count_eq_zero.mpr hn]

private structure Frame where
  pre : List ℕ
  high : ℕ
  tail : List ℕ

private def Frame.word (f : Frame) : List ℕ := f.pre ++ f.high :: f.tail

private def Frame.low (f : Frame) : ℕ := f.pre.max?.getD 0

private def Normal (s : Family) (n : ℕ) : Set Frame :=
  {f | f.word.length = n ∧ IsWeakAscentSeq (f.pre ++ [f.high]) ∧
    (∀ a ∈ f.pre, a < f.high) ∧ f.pre.Pairwise (· ≤ ·) ∧ f.low ≤ f.high ∧
    (∀ a ∈ f.tail, f.low ≤ a ∧ a ≤ f.high) ∧ f.tail.Pairwise (tailRel s f.high)}

private def split (w : List ℕ) : Frame :=
  let hi := w.max?.getD 0
  ⟨w.takeWhile (· != hi), hi, (w.dropWhile (· != hi)).tail⟩

private theorem split_frame (f : Frame) (hp : ∀ a ∈ f.pre, a < f.high)
    (ht : ∀ a ∈ f.tail, a ≤ f.high) : split f.word = f := by
  have hm : f.word.max? = some f.high := List.max?_eq_some_iff.mpr ⟨by simp [Frame.word], by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hp a ha).le
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact ht a ha⟩
  have hb : ∀ a ∈ f.pre, (a != f.high) = true := by
    simpa using fun a ha => (hp a ha).ne
  unfold split
  rw [hm]
  simp only [Option.getD_some]
  cases f
  dsimp only [Frame.word] at *
  simp [List.takeWhile_append_of_pos hb, List.dropWhile_append_of_pos hb]

private def forget (s : Family) (n : ℕ) (f : Normal s n) : weakAscentAvoiders (patterns s) n :=
  ⟨f.val.word, by
    obtain ⟨hlen, hw, hp, hs, _, hb, hr⟩ := f.property
    refine ⟨hlen, (canonical_weak f.val.pre f.val.tail f.val.high
      (fun a ha => (hb a ha).2)).mpr hw, (avoid_patterns s f.val.word).mpr ?_⟩
    apply (canonical_avoid s f.val.pre f.val.tail f.val.high hp (fun a ha => (hb a ha).2)).mpr
    refine ⟨hs, ?_, hr⟩
    intro a ha b hb'
    exact (List.le_max?_getD_of_mem ha).trans (hb b hb').1⟩

private noncomputable def normalEquiv (s : Family) (n : ℕ) (hn : 0 < n) :
    Normal s n ≃ weakAscentAvoiders (patterns s) n :=
  Equiv.ofBijective (forget s n) (by
    constructor
    · intro f g he
      apply Subtype.ext
      have he' : f.val.word = g.val.word := congrArg Subtype.val he
      have hf := split_frame f.val f.property.2.2.1 (fun a ha => (f.property.2.2.2.2.2.1 a ha).2)
      have hg := split_frame g.val g.property.2.2.1 (fun a ha => (g.property.2.2.2.2.2.1 a ha).2)
      exact hf.symm.trans ((congrArg split he').trans hg)
    · intro w
      have hne : w.val ≠ [] := by
        intro h
        have hw := w.property.1
        simp only [h, List.length_nil] at hw
        omega
      let hi := w.val.max hne
      obtain ⟨p, t, he, hnot⟩ := List.eq_append_cons_of_mem (List.max_mem hne)
      change w.val = p ++ hi :: t at he
      change hi ∉ p at hnot
      have hp : ∀ a ∈ p, a < hi := by
        intro a ha
        have hle : a ≤ hi := List.le_max_of_mem (he.symm ▸ List.mem_append_left _ ha)
        exact lt_of_le_of_ne hle (fun h => hnot (h ▸ ha))
      have ht : ∀ a ∈ t, a ≤ hi := by
        intro a ha
        exact List.le_max_of_mem (he.symm ▸ List.mem_append_right p (List.mem_cons_of_mem hi ha))
      have hw : IsWeakAscentSeq (p ++ hi :: t) := he ▸ w.property.2.1
      have havo : avoid s (p ++ hi :: t) := he ▸ (avoid_patterns s w.val).mp w.property.2.2
      obtain ⟨hs, hcross, hr⟩ := (canonical_avoid s p t hi hp ht).mp havo
      have hl : p.max?.getD 0 ≤ hi := by
        cases hm : p.max? with
        | none => simp
        | some a => simpa using (hp a (List.max?_mem hm)).le
      have hb : ∀ a ∈ t, p.max?.getD 0 ≤ a ∧ a ≤ hi := by
        intro a ha
        refine ⟨?_, ht a ha⟩
        cases hm : p.max? with
        | none => simp
        | some b => simpa using hcross b (List.max?_mem hm) a ha
      refine ⟨⟨⟨p, hi, t⟩, ?_⟩, ?_⟩
      · exact ⟨by simpa only [Frame.word, ← he] using w.property.1,
          (canonical_weak p t hi ht).mp hw, hp, hs, hl, hb, hr⟩
      · apply Subtype.ext
        exact he.symm)

private def tailTo (s : Family) (lo hi : ℕ) (t : List ℕ) : List ℕ :=
  match s with
  | .a => encode lo hi t
  | .b => t.reverse
  | .c => roll false hi t
  | .d => t

private def tailFrom (s : Family) (lo hi : ℕ) (t : List ℕ) : List ℕ :=
  match s with
  | .a => decode lo hi t
  | .b => t.reverse
  | .c => roll true hi t
  | .d => t

private theorem tailTo_spec (s : Family) (lo hi : ℕ) (t : List ℕ) (hl : lo ≤ hi)
    (hb : ∀ a ∈ t, lo ≤ a ∧ a ≤ hi) (hs : t.Pairwise (tailRel s hi)) :
    (tailTo s lo hi t).length = t.length ∧
      (∀ a ∈ tailTo s lo hi t, lo ≤ a ∧ a ≤ hi) ∧
      (tailTo s lo hi t).Pairwise (· ≤ ·) ∧
      tailFrom s lo hi (tailTo s lo hi t) = t := by
  cases s with
  | a =>
    have h := encode_spec lo hi t hl ((sparse_iff lo hi t hl).mpr ⟨hb, hs⟩)
    exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  | b =>
    refine ⟨List.length_reverse, ?_, ?_, List.reverse_reverse _⟩
    · simpa only [tailTo, List.mem_reverse] using hb
    · exact List.pairwise_reverse.mpr hs
  | c =>
    obtain ⟨k, v, he, hv, hbv⟩ := tail_form true lo hi t hs hb
    subst t
    have h := flat_spec true lo hi k v hl hv hbv
    have h' := flat_spec false lo hi k v hl hv hbv
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] at h h'
    simp only [tailTo, tailFrom, ite_true]
    rw [h.2.2]
    exact ⟨by simp [List.length_append, Nat.add_comm], h'.1, h'.2.1, h'.2.2⟩
  | d => exact ⟨rfl, hb, hs, rfl⟩

private theorem tailFrom_spec (s : Family) (lo hi : ℕ) (t : List ℕ) (hl : lo ≤ hi)
    (hb : ∀ a ∈ t, lo ≤ a ∧ a ≤ hi) (hs : t.Pairwise (· ≤ ·)) :
    (tailFrom s lo hi t).length = t.length ∧
      (∀ a ∈ tailFrom s lo hi t, lo ≤ a ∧ a ≤ hi) ∧
      (tailFrom s lo hi t).Pairwise (tailRel s hi) ∧
      tailTo s lo hi (tailFrom s lo hi t) = t := by
  cases s with
  | a =>
    have h := decode_spec lo hi t hl hs hb
    have h' := (sparse_iff lo hi (decode lo hi t) hl).mp h.2.1
    exact ⟨h.1, h'.1, h'.2, h.2.2⟩
  | b =>
    refine ⟨List.length_reverse, ?_, ?_, List.reverse_reverse _⟩
    · simpa only [tailFrom, List.mem_reverse] using hb
    · exact List.pairwise_reverse.mpr hs
  | c =>
    obtain ⟨k, v, he, hv, hbv⟩ := tail_form false lo hi t hs hb
    subst t
    have h := flat_spec false lo hi k v hl hv hbv
    have h' := flat_spec true lo hi k v hl hv hbv
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] at h h'
    simp only [tailTo, tailFrom, Bool.false_eq_true, ite_false]
    rw [h.2.2]
    exact ⟨by simp [List.length_append, Nat.add_comm], h'.1, h'.2.1, h'.2.2⟩
  | d => exact ⟨rfl, hb, hs, rfl⟩

private def toNormal (s : Family) (n : ℕ) (f : Normal s n) : Normal .d n :=
  ⟨⟨f.val.pre, f.val.high, tailTo s f.val.low f.val.high f.val.tail⟩, by
    obtain ⟨hlen, hw, hp, hs, hl, hb, hr⟩ := f.property
    have h := tailTo_spec s f.val.low f.val.high f.val.tail hl hb hr
    exact ⟨by simpa only [Frame.word, List.length_append, List.length_cons, h.1] using hlen,
      hw, hp, hs, hl, h.2.1, h.2.2.1⟩⟩

private def fromNormal (s : Family) (n : ℕ) (f : Normal .d n) : Normal s n :=
  ⟨⟨f.val.pre, f.val.high, tailFrom s f.val.low f.val.high f.val.tail⟩, by
    obtain ⟨hlen, hw, hp, hs, hl, hb, hr⟩ := f.property
    have h := tailFrom_spec s f.val.low f.val.high f.val.tail hl hb hr
    exact ⟨by simpa only [Frame.word, List.length_append, List.length_cons, h.1] using hlen,
      hw, hp, hs, hl, h.2.1, h.2.2.1⟩⟩

private def normalTailEquiv (s : Family) (n : ℕ) : Normal s n ≃ Normal .d n where
  toFun := toNormal s n
  invFun := fromNormal s n
  left_inv f := by
    apply Subtype.ext
    have h := tailTo_spec s f.val.low f.val.high f.val.tail f.property.2.2.2.2.1
      f.property.2.2.2.2.2.1 f.property.2.2.2.2.2.2
    change Frame.mk f.val.pre f.val.high
      (tailFrom s f.val.low f.val.high (tailTo s f.val.low f.val.high f.val.tail)) = f.val
    rw [h.2.2.2]
  right_inv f := by
    apply Subtype.ext
    have h := tailFrom_spec s f.val.low f.val.high f.val.tail f.property.2.2.2.2.1
      f.property.2.2.2.2.2.1 f.property.2.2.2.2.2.2
    change Frame.mk f.val.pre f.val.high
      (tailTo s f.val.low f.val.high (tailFrom s f.val.low f.val.high f.val.tail)) = f.val
    rw [h.2.2.2]

private theorem card_eq_d (s : Family) (n : ℕ) (hn : 0 < n) :
    (weakAscentAvoiders (patterns s) n).ncard = (weakAscentAvoiders (patterns .d) n).ncard :=
  Set.ncard_congr' ((normalEquiv s n hn).symm.trans
    ((normalTailEquiv s n).trans (normalEquiv .d n hn)))

private theorem zero_avoiders (s : Family) : weakAscentAvoiders (patterns s) 0 = {[]} := by
  ext w
  constructor
  · intro h
    exact List.length_eq_zero_iff.mp h.1
  · intro h
    obtain rfl : w = [] := h
    refine ⟨rfl, by simp [IsWeakAscentSeq], (avoid_patterns s []).mpr ?_⟩
    intro a b c h
    cases h

@[expose] public section

/-- **Weak-ascent Wilf equivalence in Class 206.** For every natural number $n$, the number of
weak ascent sequences of length $n$ avoiding every pattern in $\{100, 102, 120, 210\}$ equals
the number avoiding every pattern in $\{101, 102, 120, 201\}$, the number avoiding every
pattern in $\{101, 102, 120, 210\}$ and the number avoiding every pattern in
$\{102, 110, 120, 210\}$.

That is, the four sets are WA-Wilf equivalent.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 10 (`integers-2025-A80-thm-10`). -/
public theorem weakAscent_wilf_class206 (n : ℕ) :
    (weakAscentAvoiders {[1, 0, 0], [1, 0, 2], [1, 2, 0], [2, 1, 0]} n).ncard =
        (weakAscentAvoiders {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]} n).ncard ∧
      (weakAscentAvoiders {[1, 0, 0], [1, 0, 2], [1, 2, 0], [2, 1, 0]} n).ncard =
        (weakAscentAvoiders {[1, 0, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]} n).ncard ∧
      (weakAscentAvoiders {[1, 0, 0], [1, 0, 2], [1, 2, 0], [2, 1, 0]} n).ncard =
        (weakAscentAvoiders {[1, 0, 2], [1, 1, 0], [1, 2, 0], [2, 1, 0]} n).ncard := by
  change (weakAscentAvoiders (patterns .a) n).ncard =
      (weakAscentAvoiders (patterns .b) n).ncard ∧
    (weakAscentAvoiders (patterns .a) n).ncard =
      (weakAscentAvoiders (patterns .c) n).ncard ∧
    (weakAscentAvoiders (patterns .a) n).ncard =
      (weakAscentAvoiders (patterns .d) n).ncard
  cases n with
  | zero => simp only [zero_avoiders, and_self]
  | succ n =>
    have ha := card_eq_d .a (n + 1) (by omega)
    have hb := card_eq_d .b (n + 1) (by omega)
    have hc := card_eq_d .c (n + 1) (by omega)
    exact ⟨ha.trans hb.symm, ha.trans hc.symm, ha⟩

end

end MetaMathlibExt
