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
# Weak-ascent Wilf equivalence in Class 219

Redistributing a strictly decreasing suffix after the first larger entries gives a bijection
between the two families. An increasing prefix and a strictly decreasing list represent both
families; the prefix bounds for weak ascent sequences are preserved by the redistribution.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 11.
-/

namespace MetaMathlibExt
namespace weakAscent_wilf_class219

open List

private def patterns : Bool → Finset (List ℕ)
  | false => {[1, 0, 0], [1, 0, 1], [1, 0, 2], [2, 0, 1]}
  | true => {[1, 0, 0], [1, 1, 0], [1, 2, 0], [2, 0, 1]}

private def Bad (side : Bool) (a b c : ℕ) : Prop :=
  if side then c < a ∧ (a ≤ b ∨ b ≤ c) else b < a ∧ b ≤ c

private def Avoid (side : Bool) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ w → ¬ Bad side a b c

private def TripleOrder (a b c : ℕ) (p : List ℕ) : Prop :=
  ∀ i < 3, ∀ j < 3,
    ([a, b, c].getD i 0 < [a, b, c].getD j 0 ↔ p.getD i 0 < p.getD j 0)

private theorem pattern_length (side : Bool) (p : List ℕ) (hp : p ∈ patterns side) :
    p.length = 3 := by
  cases side <;> simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hp
  all_goals rcases hp with rfl | rfl | rfl | rfl <;> rfl

private theorem bad_iff_pattern (side : Bool) (a b c : ℕ) :
    Bad side a b c ↔ ∃ p ∈ patterns side, TripleOrder a b c p := by
  cases side <;> simp only [patterns, Bad, Bool.false_eq_true, ite_false, ite_true,
    Finset.mem_insert, Finset.mem_singleton, TripleOrder, Nat.forall_lt_succ_left]
  all_goals simp [List.getD, or_and_right, exists_or]; omega

private theorem avoidance_iff (side : Bool) (w : List ℕ) :
    (∀ p ∈ patterns side, ¬ ContainsPattern w p) ↔ Avoid side w := by
  constructor
  · intro h a b c hs hb
    obtain ⟨p, hp, ho⟩ := (bad_iff_pattern side a b c).mp hb
    have hl := pattern_length side p hp
    apply h p hp
    exact ⟨[a, b, c], hs, hl.symm, by simpa only [TripleOrder, hl] using ho⟩
  · intro h p hp hc
    obtain ⟨s, hs, hl, ho⟩ := hc
    have hp₃ := pattern_length side p hp
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (hl.trans hp₃)
    apply h a b c hs
    exact (bad_iff_pattern side a b c).mpr ⟨p, hp, by simpa only [TripleOrder, hp₃] using ho⟩

private theorem increasing_then_decreasing (p d : List ℕ)
    (hp : p.Pairwise (· ≤ ·)) (hd : d.Pairwise (· > ·)) : Avoid false (p ++ d) := by
  induction p with
  | nil =>
    intro a b c hs hb
    have hbc : [b, c] <+ d := (by simp : [b, c] <+ [a, b, c]).trans hs
    have hlt := hd.forall_sublist hbc
    simp only [Bad, Bool.false_eq_true, ite_false] at hb
    omega
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := pairwise_cons.mp hp
    intro x b c hs hb
    rcases cons_sublist_cons'.mp hs with hs | ⟨rfl, hbc⟩
    · exact ih hp x b c hs hb
    · have hr : (p ++ d).Pairwise (fun b c => b < x → c < b) := by
        rw [pairwise_append]
        refine ⟨?_, hd.imp (S := fun b c => b < x → c < b) (fun h _ => h), ?_⟩
        · apply pairwise_of_forall_sublist
          intro b c hbc hb
          have := ha b (hbc.subset (by simp))
          omega
        · intro b hb c _ hlt
          have := ha b hb
          omega
      have hlt := hr.forall_sublist hbc
      simp only [Bad, Bool.false_eq_true, ite_false] at hb
      exact (Nat.not_le_of_gt (hlt hb.1)) hb.2

private def weave : List ℕ → List ℕ → List ℕ
  | [], d => d
  | a :: p, d => (a :: d.filter (· < a)) ++ weave p (d.filter (a ≤ ·))

private theorem filter_complement (a : ℕ) :
    (fun x : ℕ => !decide (x < a)) = (fun x => decide (a ≤ x)) := by
  funext x
  by_cases hx : x < a
  · have ha : ¬ a ≤ x := by omega
    simp [hx, ha]
  · have ha : a ≤ x := by omega
    simp [hx, ha]

private theorem weave_perm (p d : List ℕ) : (weave p d).Perm (p ++ d) := by
  induction p generalizing d with
  | nil => simp [weave]
  | cons a p ih =>
    have hf := List.filter_append_perm (fun x => decide (x < a)) d
    rw [filter_complement] at hf
    have ht := (ih (d.filter (a ≤ ·))).append_left (d.filter (· < a))
    have hc := (List.perm_append_comm (l₁ := d.filter (· < a)) (l₂ := p)).append_right
      (d.filter (a ≤ ·))
    have he := hf.append_left p
    simpa only [weave, cons_append, append_assoc] using (ht.trans (by
      simpa only [append_assoc] using hc)).trans he |>.cons a

private theorem separated_blocks (u v : List ℕ) (hu : u.Pairwise (· > ·))
    (hv : Avoid true v) (hs : ∀ a ∈ u, ∀ b ∈ v, a ≤ b) : Avoid true (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a u ih =>
    obtain ⟨ha, hdec⟩ := pairwise_cons.mp hu
    intro x b c ht hb
    rcases cons_sublist_cons'.mp ht with ht | ⟨rfl, hbc⟩
    · exact ih hdec (fun y hy => hs y (.tail _ hy)) x b c ht hb
    · have hr : (u ++ v).Pairwise (fun b c => c < x → b < x ∧ c < b) := by
        rw [pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · apply pairwise_of_forall_sublist
          intro b c hbc _
          exact ⟨ha b (hbc.subset (by simp)), hdec.forall_sublist hbc⟩
        · apply pairwise_of_forall_sublist
          intro b c hbc hc
          have := hs x (.head _) c (hbc.subset (by simp))
          omega
        · intro b _ c hc hlt
          have := hs x (.head _) c hc
          omega
      have h := hr.forall_sublist hbc
      simp only [Bad, ite_true] at hb
      obtain ⟨hb', hc'⟩ := h hb.1
      omega

private theorem weave_avoids (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hd : d.Pairwise (· > ·)) : Avoid true (weave p d) := by
  induction p generalizing d with
  | nil =>
    have hv : Avoid true [] := by
      intro a b c hs
      cases hs
    simpa only [weave, append_nil] using separated_blocks d [] hd hv (by simp)
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := pairwise_cons.mp hp
    rw [weave]
    apply separated_blocks
    · rw [pairwise_cons]
      refine ⟨?_, hd.filter _⟩
      intro x hx
      simpa only [decide_eq_true_eq] using (mem_filter.mp hx).2
    · exact ih _ hp (hd.filter _)
    · intro x hx y hy
      have hx' : x ≤ a := by
        rcases mem_cons.mp hx with rfl | hx
        · rfl
        · exact (of_decide_eq_true (mem_filter.mp hx).2).le
      have hy' : a ≤ y := by
        have hm := (weave_perm p (d.filter (a ≤ ·))).mem_iff.mp hy
        rcases mem_append.mp hm with hy | hy
        · exact ha y hy
        · exact of_decide_eq_true (mem_filter.mp hy).2
      omega

private def spine (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: w => if m ≤ a then a :: spine a w else spine m w

private theorem spine_below (m : ℕ) (d w : List ℕ) (hd : ∀ a ∈ d, a < m) :
    spine m (d ++ w) = spine m w := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have ha := hd a (.head _)
    simpa only [cons_append, spine, ite_eq_right ha.not_ge] using
      ih (fun x hx => hd x (.tail _ hx))

private theorem spine_weave (m : ℕ) (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hm : ∀ a ∈ p, m ≤ a) (hd : ∀ x ∈ d, ∃ a ∈ p, x < a) :
    spine m (weave p d) = p := by
  induction p generalizing m d with
  | nil =>
    have he : d = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨a, ha, _⟩ := hd x hx
      cases ha
    simp [he, weave, spine]
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := pairwise_cons.mp hp
    have hma := hm a (.head _)
    have hlow : ∀ x ∈ d.filter (· < a), x < a := fun x hx => of_decide_eq_true (mem_filter.mp hx).2
    have hhigh : ∀ x ∈ d.filter (a ≤ ·), ∃ b ∈ p, x < b := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := hd x (mem_filter.mp hx).1
      rcases mem_cons.mp hb with rfl | hb
      · have := of_decide_eq_true (mem_filter.mp hx).2
        omega
      · exact ⟨b, hb, hxb⟩
    simp only [weave, cons_append, spine, ite_eq_left hma]
    rw [spine_below a _ _ hlow, ih a _ hp ha hhigh]

private theorem right_split (a : ℕ) (w : List ℕ) (h : Avoid true (a :: w)) :
    ∃ d v, w = d ++ v ∧ d.Pairwise (· > ·) ∧
      (∀ x ∈ d, x < a) ∧ (∀ x ∈ v, a ≤ x) ∧ Avoid true v := by
  induction w with
  | nil =>
    refine ⟨[], [], rfl, by simp, by simp, by simp, ?_⟩
    intro x y z hs
    cases hs
  | cons b w ih =>
    by_cases hab : a ≤ b
    · refine ⟨[], b :: w, rfl, by simp, by simp, ?_, ?_⟩
      · intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · exact hab
        · have ht : [a, b, x] <+ a :: b :: w :=
            (singleton_sublist.mpr hx).cons_cons b |>.cons_cons a
          have hh := h a b x ht
          simp only [Bad, ite_true] at hh
          omega
      · intro x y z hs
        exact h x y z (hs.cons a)
    · have ha : b < a := by omega
      have hw : Avoid true (a :: w) := by
        intro x y z hs
        exact h x y z (hs.trans ((sublist_cons_self b w).cons_cons a))
      obtain ⟨d, v, he, hd, hl, hv, hh⟩ := ih hw
      refine ⟨b :: d, v, by simp only [he, cons_append], ?_, ?_, hv, hh⟩
      · rw [pairwise_cons]
        refine ⟨?_, hd⟩
        intro x hx
        have ht : [a, b, x] <+ a :: b :: w :=
          (singleton_sublist.mpr (he ▸ mem_append_left v hx)).cons_cons b |>.cons_cons a
        have hb := h a b x ht
        have hx' := hl x hx
        simp only [Bad, ite_true] at hb
        omega
      · intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hl x hx

private theorem source_form (w : List ℕ) (h : Avoid false w) :
    ∃ p d, w = p ++ d ∧ p.Pairwise (· ≤ ·) ∧ d.Pairwise (· > ·) ∧
      ∀ x ∈ d, ∃ a ∈ p, x < a := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp, by simp, by simp⟩
  | cons a w ih =>
    have ht : Avoid false w := fun x y z hs => h x y z (hs.cons a)
    obtain ⟨p, d, he, hp, hd, hb⟩ := ih ht
    cases p with
    | nil =>
      have he' : d = [] := by
        apply eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨b, hb, _⟩ := hb x hx
        cases hb
      subst d
      simp only [nil_append] at he
      subst w
      exact ⟨[a], [], rfl, by simp, by simp, by simp⟩
    | cons b p =>
      obtain ⟨hb', _⟩ := pairwise_cons.mp hp
      by_cases ha : a ≤ b
      · refine ⟨a :: b :: p, d, by simp only [he, cons_append], ?_, hd, ?_⟩
        · rw [pairwise_cons]
          refine ⟨?_, hp⟩
          intro x hx
          rcases mem_cons.mp hx with rfl | hx
          · exact ha
          · exact ha.trans (hb' x hx)
        · intro x hx
          obtain ⟨y, hy, hxy⟩ := hb x hx
          exact ⟨y, .tail _ hy, hxy⟩
      · have hab : b < a := by omega
        have hw : ∀ x ∈ w, x < a := by
          intro x hx
          rw [he, cons_append] at hx
          rcases mem_cons.mp hx with rfl | hx
          · exact hab
          · have hs : [a, b, x] <+ a :: w := by
              rw [he, cons_append]
              exact (singleton_sublist.mpr hx).cons_cons b |>.cons_cons a
            have hh := h a b x hs
            simp only [Bad, Bool.false_eq_true, ite_false] at hh
            omega
        refine ⟨[a], w, rfl, by simp, ?_, ?_⟩
        · apply pairwise_of_forall_sublist
          intro x y hs
          have hx := hw x (hs.subset (by simp))
          have hh := h a x y (hs.cons_cons a)
          simp only [Bad, Bool.false_eq_true, ite_false] at hh
          omega
        · intro x hx
          exact ⟨a, by simp, hw x hx⟩

private theorem spine_source (m : ℕ) (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hm : ∀ a ∈ p, m ≤ a) (hd : ∀ x ∈ d, x < m ∨ ∃ a ∈ p, x < a) :
    spine m (p ++ d) = p := by
  induction p generalizing m with
  | nil =>
    have hl : ∀ x ∈ d, x < m := by simpa only [not_mem_nil, false_and,
      exists_false, or_false] using hd
    simpa only [nil_append, append_nil, spine] using spine_below m d [] hl
  | cons a p ih =>
    obtain ⟨ha, hp'⟩ := pairwise_cons.mp hp
    have hma := hm a (.head _)
    have hb : ∀ x ∈ d, x < a ∨ ∃ b ∈ p, x < b := by
      intro x hx
      rcases hd x hx with hx | ⟨b, hb, hxb⟩
      · exact .inl (hx.trans_le hma)
      · rcases mem_cons.mp hb with rfl | hb
        · exact .inl hxb
        · exact .inr ⟨b, hb, hxb⟩
    simp only [cons_append, spine, ite_eq_left hma]
    rw [ih a hp' ha hb]

private theorem weave_surjective (fuel : ℕ) (w : List ℕ) (hl : w.length ≤ fuel)
    (h : Avoid true w) :
    ∃ p d, w = weave p d ∧ p.Pairwise (· ≤ ·) ∧ d.Pairwise (· > ·) ∧
      ∀ x ∈ d, ∃ a ∈ p, x < a := by
  induction fuel generalizing w with
  | zero =>
    have hw : w = [] := by simpa using hl
    subst w
    exact ⟨[], [], rfl, by simp, by simp, by simp⟩
  | succ fuel ih =>
    cases w with
    | nil => exact ⟨[], [], rfl, by simp, by simp, by simp⟩
    | cons a w =>
      obtain ⟨e, v, he, hd, hb, hv, hh⟩ := right_split a w h
      have hvl : v.length ≤ fuel := by simp only [length_cons, he, length_append] at hl; omega
      obtain ⟨p, d, hv', hp, hd', hdom⟩ := ih v hvl hh
      have hall : ∀ x ∈ p ++ d, a ≤ x := by
        intro x hx
        apply hv x
        rw [hv']
        exact (weave_perm p d).mem_iff.mpr hx
      have hp₁ : ∀ x ∈ p, a ≤ x := fun x hx => hall x (mem_append_left d hx)
      have hd₁ : ∀ x ∈ d, a ≤ x := fun x hx => hall x (mem_append_right p hx)
      have dlo : d.filter (· < a) = [] := by
        apply filter_eq_nil_iff.mpr
        intro x hx
        simp [Nat.not_lt.mpr (hd₁ x hx)]
      have dhi : d.filter (a ≤ ·) = d := by
        apply filter_eq_self.mpr
        intro x hx
        simp [hd₁ x hx]
      have elo : e.filter (· < a) = e := by
        apply filter_eq_self.mpr
        intro x hx
        simp [hb x hx]
      have ehi : e.filter (a ≤ ·) = [] := by
        apply filter_eq_nil_iff.mpr
        intro x hx
        simp [(hb x hx).not_ge]
      refine ⟨a :: p, d ++ e, ?_, ?_, ?_, ?_⟩
      · simp only [weave, filter_append, dlo, dhi, elo, ehi, nil_append, append_nil,
          cons_append, ← hv', ← he]
      · exact pairwise_cons.mpr ⟨hp₁, hp⟩
      · rw [pairwise_append]
        refine ⟨hd', hd, ?_⟩
        intro x hx y hy
        exact (hb y hy).trans_le (hd₁ x hx)
      · intro x hx
        rcases mem_append.mp hx with hx | hx
        · obtain ⟨b, hb, hxb⟩ := hdom x hx
          exact ⟨b, .tail _ hb, hxb⟩
        · exact ⟨a, .head _, hb x hx⟩

private def Check (m k : ℕ) : List ℕ → Prop
  | [] => True
  | a :: w => a ≤ k ∧ Check a (k + if m ≤ a then 1 else 0) w

private theorem check_spec (m k : ℕ) (w : List ℕ) :
    Check m k w ↔ ∀ (i : ℕ) (hi : i < w.length),
      w[i]'hi ≤ k + wordWeakAscents ((m :: w).take (i + 1)) := by
  induction w generalizing m k with
  | nil => simp [Check]
  | cons a w ih =>
    rw [Check, ih]
    constructor
    · rintro ⟨ha, hw⟩ i hi
      cases i with
      | zero => simpa [wordWeakAscents] using ha
      | succ i =>
        have hi' : i < w.length := by simpa using hi
        simpa [take_succ_cons, wordWeakAscents, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hw i hi'
    · intro hw
      refine ⟨?_, ?_⟩
      · have hh := hw 0 (by simp)
        change a ≤ _ at hh
        simpa [wordWeakAscents] using hh
      · intro i hi
        have hh := hw (i + 1) (by simpa using hi)
        change w[i]'hi ≤ _ at hh
        simpa [take_succ_cons, wordWeakAscents, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hh

private theorem check_decreasing (m k : ℕ) (d : List ℕ) (hd : d.Pairwise (· > ·))
    (hb : ∀ x ∈ d, x < m) (hm : m ≤ k) : Check m k d := by
  induction d generalizing m with
  | nil => trivial
  | cons a d ih =>
    obtain ⟨ha, hd'⟩ := pairwise_cons.mp hd
    have ham := hb a (.head _)
    have hak : a ≤ k := ham.le.trans hm
    simp only [Check, ite_eq_right ham.not_ge, Nat.add_zero]
    exact ⟨hak, ih a hd' ha hak⟩

private theorem check_source (m k : ℕ) (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hd : d.Pairwise (· > ·)) (hm : ∀ a ∈ p, m ≤ a) (hk : m ≤ k)
    (hb : ∀ x ∈ d, x < m ∨ ∃ a ∈ p, x < a) :
    Check m k (p ++ d) ↔ Check m k p := by
  induction p generalizing m k with
  | nil =>
    have hl : ∀ x ∈ d, x < m := by simpa only [not_mem_nil, false_and,
      exists_false, or_false] using hb
    simpa only [nil_append, Check, iff_true] using check_decreasing m k d hd hl hk
  | cons a p ih =>
    obtain ⟨ha, hp'⟩ := pairwise_cons.mp hp
    have hma := hm a (.head _)
    have hb' : ∀ x ∈ d, x < a ∨ ∃ b ∈ p, x < b := by
      intro x hx
      rcases hb x hx with hx | ⟨b, hb, hxb⟩
      · exact .inl (hx.trans_le hma)
      · rcases mem_cons.mp hb with rfl | hb
        · exact .inl hxb
        · exact .inr ⟨b, hb, hxb⟩
    simp only [cons_append, Check, ite_eq_left hma]
    by_cases hak : a ≤ k
    · simp only [hak, true_and]
      exact ih a (k + 1) hp' ha (by omega) hb'
    · simp only [hak, false_and]

private theorem check_block (a m k : ℕ) (d v : List ℕ) (hd : d.Pairwise (· > ·))
    (hb : ∀ x ∈ d, x < m) (hm : m ≤ a) (hk : a ≤ k) (hv : ∀ x ∈ v, a ≤ x) :
    Check m k (d ++ v) ↔ Check a k v := by
  induction d generalizing m with
  | nil =>
    cases v with
    | nil => simp [Check]
    | cons b v =>
      have hab := hv b (.head _)
      have hmb := hm.trans hab
      simp only [nil_append, Check, ite_eq_left hab, ite_eq_left hmb]
  | cons b d ih =>
    obtain ⟨hb', hd'⟩ := pairwise_cons.mp hd
    have hbm := hb b (.head _)
    have hbk : b ≤ k := hbm.le.trans (hm.trans hk)
    simp only [cons_append, Check, ite_eq_right hbm.not_ge, Nat.add_zero, hbk, true_and]
    exact ih b hd' hb' (hbm.le.trans hm)

private theorem check_weave (m k : ℕ) (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hd : d.Pairwise (· > ·)) (hm : ∀ a ∈ p, m ≤ a) (hk : m ≤ k)
    (hb : ∀ x ∈ d, ∃ a ∈ p, x < a) :
    Check m k (weave p d) ↔ Check m k p := by
  induction p generalizing m k d with
  | nil =>
    have he : d = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨a, ha, _⟩ := hb x hx
      cases ha
    simp [weave, he]
  | cons a p ih =>
    obtain ⟨ha, hp'⟩ := pairwise_cons.mp hp
    have hma := hm a (.head _)
    have hhigh : ∀ x ∈ d.filter (a ≤ ·), ∃ b ∈ p, x < b := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := hb x (mem_filter.mp hx).1
      rcases mem_cons.mp hb with rfl | hb
      · have := of_decide_eq_true (mem_filter.mp hx).2
        omega
      · exact ⟨b, hb, hxb⟩
    simp only [weave, cons_append, Check, ite_eq_left hma]
    by_cases hak : a ≤ k
    · simp only [hak, true_and]
      rw [check_block a a (k + 1) (d.filter (· < a)) (weave p (d.filter (a ≤ ·)))
        (hd.filter _) (fun x hx => of_decide_eq_true (mem_filter.mp hx).2) le_rfl (by omega) ?_]
      · exact ih a (k + 1) _ hp' (hd.filter _) ha (by omega) hhigh
      · intro x hx
        have hx' := (weave_perm p (d.filter (a ≤ ·))).mem_iff.mp hx
        rcases mem_append.mp hx' with hx | hx
        · exact ha x hx
        · exact of_decide_eq_true (mem_filter.mp hx).2
    · simp only [hak, false_and]

private theorem weak_check (w : List ℕ) :
    IsWeakAscentSeq w ↔ (∀ h : 0 < w.length, w[0]'h = 0) ∧ Check 1 1 w := by
  cases w with
  | nil => simp [IsWeakAscentSeq, Check]
  | cons a w =>
    have he (i : ℕ) :
        wordWeakAscents ((1 :: 0 :: w).take (i + 1)) =
          wordWeakAscents ((0 :: w).take i) := by
      cases i <;> simp [take_succ_cons, wordWeakAscents]
    constructor
    · intro hw
      have ha : a = 0 := hw.1 (by simp)
      subst a
      refine ⟨hw.1, (check_spec 1 1 (0 :: w)).mpr ?_⟩
      intro i hi
      simpa only [he, Nat.add_comm] using hw.2 i hi
    · rintro ⟨hz, hc⟩
      have ha : a = 0 := hz (by simp)
      subst a
      refine ⟨hz, ?_⟩
      intro i hi
      simpa only [he, Nat.add_comm] using (check_spec 1 1 (0 :: w)).mp hc i hi

private theorem weak_weave (p d : List ℕ) (hp : p.Pairwise (· ≤ ·))
    (hd : d.Pairwise (· > ·)) (hb : ∀ x ∈ d, ∃ a ∈ p, x < a) :
    IsWeakAscentSeq (p ++ d) ↔ IsWeakAscentSeq (weave p d) := by
  cases p with
  | nil =>
    have he : d = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨a, ha, _⟩ := hb x hx
      cases ha
    simp [weave, he]
  | cons a p =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨_, hp'⟩ := pairwise_cons.mp hp
      have hb' : ∀ x ∈ d, ∃ b ∈ p, x < b := by
        intro x hx
        obtain ⟨b, hb, hxb⟩ := hb x hx
        rcases mem_cons.mp hb with rfl | hb
        · omega
        · exact ⟨b, hb, hxb⟩
      have h₁ := check_source 0 1 p d hp' hd (by simp) (by omega)
        (fun x hx => .inr (hb' x hx))
      have h₂ := check_weave 0 1 p d hp' hd (by simp) (by omega) hb'
      have he : weave (0 :: p) d = 0 :: weave p d := by simp [weave]
      rw [he]
      simpa [weak_check, Check] using h₁.trans h₂.symm
    · have hl : ¬ IsWeakAscentSeq ((a :: p) ++ d) := by
        intro hw
        exact ha (hw.1 (by simp))
      have hr : ¬ IsWeakAscentSeq (weave (a :: p) d) := by
        intro hw
        exact ha (hw.1 (by simp [weave]))
      exact iff_of_false hl hr

private def NormalPair (n : ℕ) :=
  {q : List ℕ × List ℕ // q.1.Pairwise (· ≤ ·) ∧ q.2.Pairwise (· > ·) ∧
    (∀ x ∈ q.2, ∃ a ∈ q.1, x < a) ∧ IsWeakAscentSeq (q.1 ++ q.2) ∧
      (q.1 ++ q.2).length = n}

private def source_map (n : ℕ) (q : NormalPair n) :
    ↥(weakAscentAvoiders (patterns false) n) :=
  ⟨q.val.1 ++ q.val.2, q.property.2.2.2.2, q.property.2.2.2.1,
    (avoidance_iff false _).mpr
      (increasing_then_decreasing _ _ q.property.1 q.property.2.1)⟩

private def target_map (n : ℕ) (q : NormalPair n) :
    ↥(weakAscentAvoiders (patterns true) n) :=
  ⟨weave q.val.1 q.val.2, (weave_perm _ _).length_eq.trans q.property.2.2.2.2,
    (weak_weave _ _ q.property.1 q.property.2.1 q.property.2.2.1).mp q.property.2.2.2.1,
    (avoidance_iff true _).mpr (weave_avoids _ _ q.property.1 q.property.2.1)⟩

private theorem source_injective (n : ℕ) : Function.Injective (source_map n) := by
  intro q r h
  have he : q.val.1 ++ q.val.2 = r.val.1 ++ r.val.2 := congrArg Subtype.val h
  have hp : q.val.1 = r.val.1 := by
    have h := congrArg (spine 0) he
    rwa [spine_source 0 _ _ q.property.1 (by simp)
      (fun x hx => .inr (q.property.2.2.1 x hx)),
      spine_source 0 _ _ r.property.1 (by simp)
      (fun x hx => .inr (r.property.2.2.1 x hx))] at h
  apply Subtype.ext
  apply Prod.ext hp
  rw [hp] at he
  simpa using he

private theorem target_injective (n : ℕ) : Function.Injective (target_map n) := by
  intro q r h
  have he : weave q.val.1 q.val.2 = weave r.val.1 r.val.2 := congrArg Subtype.val h
  have hp : q.val.1 = r.val.1 := by
    have h := congrArg (spine 0) he
    rwa [spine_weave 0 _ _ q.property.1 (by simp) q.property.2.2.1,
      spine_weave 0 _ _ r.property.1 (by simp) r.property.2.2.1] at h
  have ht := (weave_perm q.val.1 q.val.2).symm
  rw [he] at ht
  have ht' := ht.trans (weave_perm r.val.1 r.val.2)
  rw [hp, List.perm_append_left_iff] at ht'
  have hd := List.Perm.eq_of_pairwise' q.property.2.1 r.property.2.1 ht'
  exact Subtype.ext (Prod.ext hp hd)

private theorem source_surjective (n : ℕ) : Function.Surjective (source_map n) := by
  intro w
  obtain ⟨p, d, he, hp, hd, hb⟩ := source_form w.val
    ((avoidance_iff false _).mp w.property.2.2)
  have hw : IsWeakAscentSeq (p ++ d) := he ▸ w.property.2.1
  have hl : (p ++ d).length = n := he ▸ w.property.1
  exact ⟨⟨(p, d), hp, hd, hb, hw, hl⟩, Subtype.ext he.symm⟩

private theorem target_surjective (n : ℕ) : Function.Surjective (target_map n) := by
  intro w
  obtain ⟨p, d, he, hp, hd, hb⟩ := weave_surjective w.val.length w.val le_rfl
    ((avoidance_iff true _).mp w.property.2.2)
  have hw : IsWeakAscentSeq (p ++ d) :=
    (weak_weave p d hp hd hb).mpr (he ▸ w.property.2.1)
  have hl : (p ++ d).length = n := by
    rw [← (weave_perm p d).length_eq, ← he]
    exact w.property.1
  exact ⟨⟨(p, d), hp, hd, hb, hw, hl⟩, Subtype.ext he.symm⟩

end weakAscent_wilf_class219
@[expose] public section

/-- **Weak-ascent Wilf equivalence in Class 219.** For every natural number $n$, the number of
weak ascent sequences of length $n$ avoiding every pattern in $\{100, 101, 102, 201\}$ equals
the number avoiding every pattern in $\{100, 110, 120, 201\}$.

That is, the two sets are WA-Wilf equivalent. They are not Wilf equivalent for ascent
sequences: the numbers of ascent sequences avoiding them first differ at length $5$, where
they are $29$ and $30$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 11 (`integers-2025-A80-thm-11`). -/
public theorem weakAscent_wilf_class219 (n : ℕ) :
    (weakAscentAvoiders {[1, 0, 0], [1, 0, 1], [1, 0, 2], [2, 0, 1]} n).ncard =
      (weakAscentAvoiders {[1, 0, 0], [1, 1, 0], [1, 2, 0], [2, 0, 1]} n).ncard
    := by
  let left := Equiv.ofBijective (weakAscent_wilf_class219.source_map n)
    ⟨weakAscent_wilf_class219.source_injective n, weakAscent_wilf_class219.source_surjective n⟩
  let right := Equiv.ofBijective (weakAscent_wilf_class219.target_map n)
    ⟨weakAscent_wilf_class219.target_injective n, weakAscent_wilf_class219.target_surjective n⟩
  exact Set.ncard_congr' (left.symm.trans right)

end

end MetaMathlibExt
