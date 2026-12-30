/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.Price
import Mathlib.Data.Finset.Card

/-!
# Preorder encoding of the binary branches
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction

open Construction.Tree

-- An entry k at index i represents a vertex i+1 with parent i-k.
def code : Tree → ℕ → List ℕ
  | nil, _ => []
  | fork l r, k => k :: (code l 0 ++ code r l.wt)

def codes : List Tree → ℕ → List ℕ
  | [], _ => []
  | t :: ts, k => code t k ++ codes ts (k + t.wt)

@[simp] def mass : List Tree → ℕ
  | [] => 0
  | t :: ts => t.wt + mass ts

@[simp] theorem code_length (t : Tree) (k : ℕ) : (code t k).length = t.wt := by
  induction t generalizing k <;> simp [code, *]

@[simp] theorem codes_length (ts : List Tree) (k : ℕ) : (codes ts k).length = mass ts := by
  induction ts generalizing k <;> simp [codes, *]

def parents (L : List ℕ) (i : ℕ) := i - L[i]?.getD 0

theorem parents_le (L : List ℕ) (i : ℕ) : parents L i ≤ i := Nat.sub_le _ _

def Block (p : Counts) (i : ℕ) (L : List ℕ) :=
  ∀ k (hk : k < L.length), p (i + k) = (i + k) - L[k]

variable {p : Counts} {i n m j : ℕ} {L R : List ℕ} {t : Tree} {ts : List Tree}

theorem block_all (L : List ℕ) : Block (parents L) 0 L := by
  intro k hk; simp [parents, hk]

theorem Block.append (h : Block p i (L ++ R)) : Block p i L ∧ Block p (i + L.length) R := by
  constructor
  · intro k hk
    have hw := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at hw
  · intro k hk
    have hw := h (L.length + k) (by simp [hk])
    simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Nat.add_assoc] using hw

theorem Block.fork {l r : Tree} (hj : j ≤ i) (h : Block p i (code (fork l r) (i - j))) :
    p i = j ∧ Block p (i + 1) (code l 0) ∧ Block p (i + 1 + l.wt) (code r l.wt) := by
  rw [code] at h
  have hw := h 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero, Nat.sub_sub_self hj] at hw
  have ht : Block p (i + 1) (code l 0 ++ code r l.wt) := by
    intro k hk
    have hh := h (k + 1) (by simpa using hk)
    rw [List.getElem_cons_succ] at hh
    simpa only [Nat.add_assoc, Nat.add_comm 1] using hh
  simpa only [code_length] using And.intro hw ht.append

theorem Block.cons (hj : j ≤ i) (h : Block p i (codes (t :: ts) (i - j))) :
    Block p i (code t (i - j)) ∧ Block p (i + t.wt) (codes ts (i + t.wt - j)) := by
  rw [codes, show i - j + t.wt = i + t.wt - j by omega] at h
  simpa only [code_length] using h.append

open Classical in
noncomputable def tally (i n : ℕ) (P : ℕ → Prop) :=
  ∑ u ∈ Finset.range n, if P (i + u) then 1 else 0

variable {P Q : ℕ → Prop}

@[simp] theorem tally_zero (i : ℕ) (P : ℕ → Prop) : tally i 0 P = 0 := by simp [tally]

open Classical in
theorem tally_succ (i n : ℕ) (P : ℕ → Prop) :
    tally i (n + 1) P = (if P i then 1 else 0) + tally (i + 1) n P := by
  simp only [tally, Finset.sum_range_succ', Nat.add_zero]
  rw [Nat.add_comm]
  simp only [Nat.add_assoc, Nat.add_comm 1]

theorem tally_add (i n m : ℕ) (P : ℕ → Prop) :
    tally i (n + m) P = tally i n P + tally (i + n) m P := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, tally_succ, ih, tally_succ, show i + 1 + n = i + (n + 1) by omega]
    omega

theorem tally_congr (h : ∀ u, i ≤ u → u < i + n → (P u ↔ Q u)) : tally i n P = tally i n Q := by
  unfold tally
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mem_range] at hu
  have he := h (i + u) (by omega) (by omega)
  split_ifs <;> first | rfl | tauto

theorem tally_none (h : ∀ u, i ≤ u → u < i + n → ¬P u) : tally i n P = 0 := by
  have hh : tally i n P = tally i n (fun _ => False) :=
    tally_congr (fun u hu hu' => iff_false_intro (h u hu hu'))
  rw [hh]; simp [tally]

theorem tally_all (h : ∀ u, i ≤ u → u < i + n → P u) : tally i n P = n := by
  have hh : tally i n P = tally i n (fun _ => True) :=
    tally_congr (fun u hu hu' => iff_true_intro (h u hu hu'))
  rw [hh]; simp [tally]

theorem Block.parent (hj : j ≤ i) (h : Block p i (code t (i - j)))
    (u : ℕ) (hu : i ≤ u) (hu' : u < i + t.wt) :
    p u = j ∧ u = i ∨ i < p u := by
  induction t generalizing i j with
  | nil => simp at hu'; omega
  | fork l r il ir =>
    obtain ⟨hp, hl, hr⟩ := h.fork hj
    rw [wt] at hu'
    by_cases he : u = i
    · subst u; exact .inl ⟨hp, rfl⟩
    right
    by_cases hm : u < i + 1 + l.wt
    · have hh := il (i := i + 1) (j := i + 1) le_rfl (by simpa using hl) (by omega) hm
      omega
    · have hh := ir (i := i + 1 + l.wt) (j := i + 1) (by omega) (by simpa using hr)
        (by omega) (by omega)
      omega

theorem Block.degree (hj : j ≤ i) (h : Block p i (code t (i - j))) (v : ℕ) :
    tally i t.wt (fun u => p u = v) ≤
      if v = j then 1 else if i < v ∧ v ≤ i + t.wt then 2 else 0 := by
  classical
  induction t generalizing i j with
  | nil => simp
  | fork l r il ir =>
    obtain ⟨hp, hl, hr⟩ := h.fork hj
    have h1 := il (i := i + 1) (j := i + 1) le_rfl (by simpa using hl)
    have h2 := ir (i := i + 1 + l.wt) (j := i + 1) (by omega) (by simpa using hr)
    rw [wt, tally_succ, tally_add, hp]
    split_ifs at * <;> omega

theorem Block.degrees (hj : j ≤ i) (h : Block p i (codes ts (i - j))) (v : ℕ) :
    tally i (mass ts) (fun u => p u = v) ≤
      if v = j then ts.length else if i < v ∧ v ≤ i + mass ts then 2 else 0 := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht, hs⟩ := h.cons hj
    have h1 := ht.degree hj v
    have h2 := ih (by omega) hs
    rw [mass, tally_add, List.length_cons]
    split_ifs at * <;> omega

-- B is a predicate on vertex indices, d the level of the parent of each root in a block.
def Up (p : Counts) (B : ℕ → Prop) (i n : ℕ) := ∀ u, i ≤ u → u < i + n → B (u + 1) → B (p u)

def Agree (B C : ℕ → Prop) (i : ℕ) := ∀ u ≤ i, B u ↔ C u

def Border (p lev : Counts) (B : ℕ → Prop) (k u : ℕ) :=
  B (p u) ∧ ¬B (u + 1) ∧ lev (p u) < k

structure Scan (p lev : Counts) (B : ℕ → Prop) (i n d : ℕ) (f : Counts) (a : ℕ) : Prop where
  up : Up p B i n
  gain : tally i n (fun u => ¬B (u + 1)) = a
  cuts : ∀ k, tally i n (Border p lev B k) = pref f (k - d)

variable {B C D : ℕ → Prop} {lev f g : Counts} {a b d : ℕ}

theorem Agree.trans (h : Agree B C i) (h' : Agree C D n) (hi : i ≤ n) : Agree B D i :=
  fun u hu => (h u hu).trans (h' u (hu.trans hi))

theorem Scan.congr (hp : ∀ u, p u ≤ u) (h : Scan p lev B i n d f a)
    (he : Agree B C (i + n)) : Scan p lev C i n d f a := by
  refine ⟨fun u hu hu' hb => (he _ (by have := hp u; omega)).mp
    (h.up u hu hu' ((he _ (by omega)).mpr hb)), ?_, fun k => ?_⟩
  · rw [← h.gain]
    exact tally_congr fun u _ hu => not_congr (he _ (by omega)).symm
  · rw [← h.cuts]
    exact tally_congr fun u _ hu => by
      have := hp u
      simp only [Border, he (p u) (by omega), he (u + 1) (by omega)]

theorem Scan.add (h : Scan p lev B i n d f a) (h' : Scan p lev B (i + n) m d g b) :
    Scan p lev B i (n + m) d (f + g) (a + b) := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · intro u hu hu'
    by_cases hh : u < i + n
    · exact h.up u hu hh
    · exact h'.up u (by omega) (by omega)
  · rw [tally_add, h.gain, h'.gain]
  · rw [tally_add, h.cuts, h'.cuts, pref_add]

theorem scan_empty (p lev : Counts) (B : ℕ → Prop) (i d : ℕ) : Scan p lev B i 0 d 0 0 := by
  exact ⟨by unfold Up; intros; omega, by simp, by simp [pref]⟩

theorem Scan.go (hp : B (p i)) (hi : B (i + 1)) (h : Scan p lev B (i + 1) n (d + 1) f a) :
    Scan p lev B i (n + 1) d (later f) a := by
  classical
  refine ⟨?_, ?_, fun k => ?_⟩
  · intro u hu hu'
    rcases Nat.eq_or_lt_of_le hu with rfl | hu
    · exact fun _ => hp
    · exact h.up u hu (by omega)
  · rw [tally_succ, h.gain]; simp [hi]
  · rw [tally_succ, h.cuts]
    have hn : ¬Border p lev B k i := fun hh => hh.2.1 hi
    rw [ite_eq_right hn, zero_add]
    by_cases hk : k ≤ d
    · rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega : k ≤ d + 1), pref_zero,
        pref_zero]
    · rw [show k - d = k - (d + 1) + 1 by omega, pref_succ, show later f 0 = 0 by rfl,
        show tail (later f) = f by rfl, zero_add]

theorem scan_stop (hj : j ≤ i) (h : Block p i (code t (i - j))) (ht : t ≠ nil)
    (hp : ∀ u, p u ≤ u) (hb : B j) (hlev : lev j = d)
    (hs : ∀ u, i < u → u ≤ i + t.wt → ¬B u) : Scan p lev B i t.wt d unitCount t.wt := by
  classical
  refine ⟨fun u hu hu' hu'' => absurd hu'' (hs _ (by omega) (by omega)),
    tally_all (fun _ hu hu' => hs _ (by omega) (by omega)), fun k => ?_⟩
  cases t with
  | nil => contradiction
  | fork l r =>
    have he := (h.fork hj).1
    have hn : ¬B (i + 1) := hs _ (by omega) (by simp)
    rw [wt, tally_succ, tally_none]
    · simp only [Border, he, hb, hn, hlev, not_false_eq_true, true_and, add_zero]
      by_cases hk : d < k
      · rw [ite_eq_left hk, show k - d = k - (d + 1) + 1 by omega, pref_succ,
          show tail unitCount = 0 by rfl]; simp [pref, unitCount]
      · rw [ite_eq_right hk, Nat.sub_eq_zero_of_le (by omega), pref_zero]
    · intro u hu hu' hh
      have hpar := h.parent hj u (by omega) (by rw [wt]; omega)
      exact hs _ (by omega) (by have := hp u; rw [wt]; omega) hh.1

theorem Block.stop (hj : j ≤ i) (h : Block p i (code t (i - j)))
    (hp : ∀ u, p u ≤ u) (hu : Up p B i t.wt) (hn : ¬B (i + 1)) :
    ∀ u, i < u → u ≤ i + t.wt → ¬B u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h1 h2 hb
    cases u with
    | zero => omega
    | succ k =>
      by_cases he : k = i
      · subst k; exact hn hb
      have hh := h.parent hj k (by omega) (by omega)
      have hl := hp k
      exact ih (p k) (by omega) (by omega) (by omega) (hu k (by omega) (by omega) hb)

variable (hp : ∀ u, p u ≤ u) (hd : ∀ u, lev (u + 1) = lev (p u) + 1)

include hp hd in
theorem scan_decode (hj : j ≤ i) (h : Block p i (code t (i - j)))
    (hb : B j) (hl : lev j = d) (hu : Up p B i t.wt) :
    ∃ f a, Cut t f a ∧ Scan p lev B i t.wt d f a := by
  induction t generalizing i j d with
  | nil => exact ⟨_, _, .empty, scan_empty _ _ _ _ _⟩
  | fork l r il ir =>
    obtain ⟨he, h1, h2⟩ := h.fork hj
    by_cases hi : B (i + 1)
    · have he' : lev (i + 1) = d + 1 := by rw [hd, he, hl]
      rw [wt] at hu ⊢
      obtain ⟨f, a, hf, ha⟩ := il (i := i + 1) le_rfl (by simpa using h1) hi he'
        (fun u h h' => hu u (by omega) (by omega))
      obtain ⟨g, b, hg, hg'⟩ := ir (i := i + 1 + l.wt) (by omega) (by simpa using h2) hi he'
        (fun u h h' => hu u (by omega) (by omega))
      exact ⟨_, _, .go hf hg, (ha.add hg').go (he.symm ▸ hb) hi⟩
    · exact ⟨_, _, .stop _ _, scan_stop hj h (by simp) hp hb hl (h.stop hj hp hu hi)⟩

include hp hd in
theorem scans_decode (hj : j ≤ i) (h : Block p i (codes ts (i - j)))
    (hb : B j) (hl : lev j = d) (hu : Up p B i (mass ts)) :
    ∃ f a, Cuts ts f a ∧ Scan p lev B i (mass ts) d f a := by
  induction ts generalizing i with
  | nil => exact ⟨_, _, .empty, scan_empty _ _ _ _ _⟩
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := h.cons hj
    rw [mass] at hu ⊢
    obtain ⟨f, a, hf, ha⟩ := scan_decode hp hd hj h1 hb hl (fun u h h' => hu u h (by omega))
    obtain ⟨g, b, hg, hg'⟩ := ih (by omega) h2 (fun u h h' => hu u (by omega) (by omega))
    exact ⟨_, _, .cons hf hg, ha.add hg'⟩

include hp hd in
theorem scan_encode (hc : Cut t f a) (hj : j ≤ i) (h : Block p i (code t (i - j)))
    (hb : B j) (hl : lev j = d) :
    ∃ C, Agree B C i ∧ Scan p lev C i t.wt d f a := by
  induction hc generalizing i j d B with
  | empty => exact ⟨B, fun _ _ => Iff.rfl, scan_empty _ _ _ _ _⟩
  | stop l r =>
    refine ⟨fun u => u ≤ i ∧ B u, fun u hu => by simp [hu],
      scan_stop hj h (by simp) hp ⟨hj, hb⟩ hl (fun u hu _ hh => (not_le.mpr hu) hh.1)⟩
  | @go l r f g a b _ _ il ir =>
    obtain ⟨he, h1, h2⟩ := h.fork hj
    let A := fun u => u = i + 1 ∨ B u
    have ha : Agree B A i := fun u hu => by simp [A, show u ≠ i + 1 by omega]
    have ha' : A (i + 1) := .inl rfl
    have he' : lev (i + 1) = d + 1 := by rw [hd, he, hl]
    obtain ⟨C, heC, hc⟩ := il (i := i + 1) le_rfl (by simpa using h1) ha' he'
    obtain ⟨D, heD, hd'⟩ := ir (i := i + 1 + l.wt) (by omega) (by simpa using h2)
      ((heC _ le_rfl).mp ha') he'
    have hAgree := heC.trans heD (by omega)
    refine ⟨D, ha.trans hAgree (by omega), ?_⟩
    rw [wt]
    exact ((hc.congr hp heD).add hd').go (by rw [he]; exact (hAgree j (by omega)).mp (.inr hb))
      ((hAgree _ le_rfl).mp ha')

include hp hd in
theorem scans_encode (hc : Cuts ts f a) (hj : j ≤ i) (h : Block p i (codes ts (i - j)))
    (hb : B j) (hl : lev j = d) :
    ∃ C, Agree B C i ∧ Scan p lev C i (mass ts) d f a := by
  induction hc generalizing i B with
  | empty => exact ⟨B, fun _ _ => Iff.rfl, scan_empty _ _ _ _ _⟩
  | @cons t ts f g a b ht _ ih =>
    obtain ⟨h1, h2⟩ := h.cons hj
    obtain ⟨C, heC, hc⟩ := scan_encode hp hd ht hj h1 hb hl
    obtain ⟨D, heD, hd'⟩ := ih (by omega) h2 ((heC j hj).mp hb)
    exact ⟨D, heC.trans heD (by omega), (hc.congr hp heD).add hd'⟩

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction
