/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.SquareFreeWord

import Mathlib.Tactic

/-!
# Crochemore's finite test for squarefree morphisms over the ternary alphabet

Wishlist record of Crochemore's length-5 criterion: a morphism defined on the
free monoid over the ternary alphabet preserves squarefreeness on all words
exactly when it preserves squarefreeness on squarefree words of length at most 5.

Provenance: Max Crochemore, "Sharp characterizations of squarefree morphisms,"
Theoretical Computer Science 18(2) (1982), 221-226,
DOI 10.1016/0304-3975(82)90023-8; secondary statement in James D. Currie,
"Finite Test Sets for Morphisms That Are Squarefree on Some of Thue's Squarefree
Ternary Words," Journal of Integer Sequences 22 (2019), Article 19.8.2,
authoritative source
`https://cs.uwaterloo.ca/journals/JIS/VOL22/Currie/currie20.tex`,
lines 85-100 (line 100 attributes the length-5 criterion to Crochemore),
file SHA-256
`37d67fb53bb5168db23faf3c9a436709c2f09b7045201e42e1f07fff43f27c46`,
span SHA-256
`ae0ba8107ccc5dfcd1a4065609be8a31f1a809ea3f1f9b37ce7a2cd762dd5bf9`.
-/

@[expose] public section

namespace MetaMathlibExt

private theorem croch_squarefree_of_length_le_three {α : Type*} (w : List α)
    (hlen : w.length ≤ 3) (hadj : ∀ a, ¬ [a, a].IsInfix w) : IsSquareFreeWord w := by
  intro s hs hsq
  obtain ⟨x, hx, rfl⟩ := hsq
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hxx : (x ++ x).length ≤ 3 := le_trans hs.length_le hlen
  have hxlen : x.length = 1 := by
    simp only [List.length_append] at hxx
    omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hxlen
  exact hadj a (by simpa using hs)

private theorem croch_squarefree_singleton {α : Type*} (a : α) :
    IsSquareFreeWord [a] := by
  apply croch_squarefree_of_length_le_three [a] (by simp)
  intro d hd
  simp only [List.infix_cons_iff] at hd
  aesop

private theorem croch_squarefree_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    IsSquareFreeWord [a, b] := by
  apply croch_squarefree_of_length_le_three [a, b] (by simp)
  intro d hd
  simp only [List.infix_cons_iff] at hd
  aesop

private theorem croch_squarefree_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : IsSquareFreeWord [a, b, c] := by
  apply croch_squarefree_of_length_le_three [a, b, c] (by simp)
  intro d hd
  simp only [List.infix_cons_iff] at hd
  aesop

private theorem croch_not_squarefree_of_square_infix {α : Type*} {w x : List α}
    (hx : x ≠ []) (hxx : (x ++ x).IsInfix w) : ¬ IsSquareFreeWord w := by
  intro hw
  exact hw (x ++ x) hxx ⟨x, hx, rfl⟩

private theorem croch_four_avoiding_pattern :
    ∀ x a b c d : TernaryAlphabet, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      a = b ∨ b = c ∨ c = d ∨ (a = c ∧ b = d) := by
  decide

private theorem croch_length_le_three_of_squarefree_not_mem (x : TernaryAlphabet)
    (w : List TernaryAlphabet) (hw : IsSquareFreeWord w) (hx : x ∉ w) : w.length ≤ 3 := by
  match w with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | a :: b :: c :: d :: r =>
    exfalso
    have h4 : IsSquareFreeWord [a, b, c, d] := hw.of_isInfix ⟨[], r, by simp⟩
    simp only [List.mem_cons, not_or] at hx
    have hne : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d :=
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    rcases croch_four_avoiding_pattern x a b c d hne.1 hne.2.1 hne.2.2.1 hne.2.2.2 with
      hab | hbc | hcd | ⟨hac, hbd⟩
    · subst b
      exact h4 [a, a] ⟨[], [c, d], by simp⟩ ⟨[a], by simp, rfl⟩
    · subst c
      exact h4 [b, b] ⟨[a], [d], by simp⟩ ⟨[b], by simp, rfl⟩
    · subst d
      exact h4 [c, c] ⟨[a, b], [], by simp⟩ ⟨[c], by simp, rfl⟩
    · subst c
      subst d
      exact h4 [a, b, a, b] List.infix_rfl ⟨[a, b], by simp, rfl⟩

private theorem croch_at_most_three {T : Type*} (f : TernaryAlphabet → List T)
    (hne : ∀ a, f a ≠ []) {x : TernaryAlphabet} {w : List TernaryAlphabet}
    (hw : IsSquareFreeWord w) (hin : (w.flatMap f).IsInfix (f x)) : w.length ≤ 3 := by
  by_cases hx : x ∈ w
  · obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hx
    have hback : (f x).IsInfix ((l ++ x :: r).flatMap f) := by
      exact ⟨l.flatMap f, r.flatMap f, by simp⟩
    have heq : (l ++ x :: r).flatMap f = f x := List.infix_antisymm hin hback
    have hlen := congrArg List.length heq
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append] at hlen
    have hl : (l.flatMap f).length = 0 := by omega
    have hr : (r.flatMap f).length = 0 := by omega
    have hlnil : l.flatMap f = [] := List.length_eq_zero_iff.mp hl
    have hrnil : r.flatMap f = [] := List.length_eq_zero_iff.mp hr
    have lnil : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => exact (hne a ((List.flatMap_eq_nil_iff.mp hlnil) a (by simp))).elim
    have rnil : r = [] := by
      cases r with
      | nil => rfl
      | cons a r => exact (hne a ((List.flatMap_eq_nil_iff.mp hrnil) a (by simp))).elim
    simp [lnil, rnil]
  · exact croch_length_le_three_of_squarefree_not_mem x w hw hx

private theorem croch_empty_or_nonempty {T : Type*} (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f)) :
    (∀ a, f a = []) ∨ ∀ a, f a ≠ [] := by
  classical
  by_cases hall : ∀ a, f a = []
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    intro a ha
    have hab : a ≠ b := by
      intro hab
      exact hb (hab ▸ ha)
    have hout := htest [b, a, b] (by simp)
      (croch_squarefree_triple hab.symm hab)
    simp only [List.flatMap_cons, List.flatMap_nil, ha, List.append_nil] at hout
    exact hout (f b ++ f b) List.infix_rfl ⟨f b, hb, rfl⟩

private theorem croch_letter_image_squarefree {T : Type*}
    (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f)) (a : TernaryAlphabet) :
    IsSquareFreeWord (f a) := by
  simpa using htest [a] (by simp) (croch_squarefree_singleton a)

private theorem croch_eq_of_image_suffix {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {a b : TernaryAlphabet} (hs : (f a).IsSuffix (f b)) : a = b := by
  by_contra hab
  obtain ⟨l, hl⟩ := hs
  have hba : b ≠ a := fun hba => hab hba.symm
  have hout := htest [b, a] (by simp) (croch_squarefree_pair hba)
  have hsq : (f a ++ f a).IsInfix ([b, a].flatMap f) :=
    ⟨l, [], by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.append_assoc, hl]⟩
  exact hout (f a ++ f a) hsq ⟨f a, hne a, rfl⟩

private theorem croch_no_suffix_overlap {T : Type*}
    (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {z β γ : TernaryAlphabet} {p : List T} (hzβ : z ≠ β) (hpne : p ≠ [])
    (hp : p.IsPrefix (f β)) (hs : (f z ++ p).IsSuffix (f γ)) : False := by
  obtain ⟨l, hl⟩ := hs
  obtain ⟨r, hr⟩ := hp
  by_cases hγβ : γ = β
  · subst γ
    have hβz : β ≠ z := fun h => hzβ h.symm
    have hout := htest [β, z, β] (by simp) (croch_squarefree_triple hβz hzβ)
    apply hout ((f z ++ p) ++ (f z ++ p))
    · refine ⟨l, r, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      calc
        l ++ ((f z ++ p) ++ (f z ++ p)) ++ r =
            (l ++ (f z ++ p)) ++ (f z ++ (p ++ r)) := by simp [List.append_assoc]
        _ = f β ++ (f z ++ f β) := by rw [hl, hr]
    · exact ⟨f z ++ p, by simp [hpne], rfl⟩
  · have hout := htest [γ, β] (by simp) (croch_squarefree_pair hγβ)
    apply hout (p ++ p)
    · refine ⟨l ++ f z, r, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      calc
        (l ++ f z) ++ (p ++ p) ++ r = (l ++ (f z ++ p)) ++ (p ++ r) := by
          simp [List.append_assoc]
        _ = f γ ++ f β := by rw [hl, hr]
    · exact ⟨p, hpne, rfl⟩

private theorem croch_no_prefix_overlap {T : Type*}
    (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {α z γ : TernaryAlphabet} {s : List T} (hαz : α ≠ z) (hsne : s ≠ [])
    (hs : s.IsSuffix (f α)) (hp : (s ++ f z).IsPrefix (f γ)) : False := by
  obtain ⟨l, hl⟩ := hs
  obtain ⟨r, hr⟩ := hp
  by_cases hαγ : α = γ
  · subst γ
    have hzα : z ≠ α := fun h => hαz h.symm
    have hout := htest [α, z, α] (by simp) (croch_squarefree_triple hαz hzα)
    apply hout ((s ++ f z) ++ (s ++ f z))
    · refine ⟨l, r, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      calc
        l ++ ((s ++ f z) ++ (s ++ f z)) ++ r =
            (l ++ s) ++ (f z ++ ((s ++ f z) ++ r)) := by simp [List.append_assoc]
        _ = f α ++ (f z ++ f α) := by rw [hl, hr]
    · exact ⟨s ++ f z, by simp [hsne], rfl⟩
  · have hout := htest [α, γ] (by simp) (croch_squarefree_pair hαγ)
    apply hout (s ++ s)
    · refine ⟨l, f z ++ r, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      calc
        l ++ (s ++ s) ++ (f z ++ r) = (l ++ s) ++ ((s ++ f z) ++ r) := by
          simp [List.append_assoc]
        _ = f α ++ f γ := by rw [hl, hr]
    · exact ⟨s, hsne, rfl⟩

private theorem croch_no_image_overlap {T : Type*}
    (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {a b : TernaryAlphabet} {s : List T} (hab : a ≠ b) (hsne : s ≠ [])
    (hsa : s.IsSuffix (f a)) (hsb : s.IsPrefix (f b)) : False := by
  obtain ⟨l, hl⟩ := hsa
  obtain ⟨r, hr⟩ := hsb
  have hout := htest [a, b] (by simp) (croch_squarefree_pair hab)
  apply hout (s ++ s)
  · refine ⟨l, r, ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_assoc, hl, List.append_assoc, hr]
  · exact ⟨s, hsne, rfl⟩

private theorem croch_prefix_parse {A T : Type*} (g : A → List T)
    (hne : ∀ a, g a ≠ []) (hinj : ∀ {a b}, (g a).IsPrefix (g b) → a = b)
    {a b : A} {U V : List A} {p q : List T}
    (hp : p.IsPrefix (g a)) (hq : q.IsPrefix (g b))
    (heq : U.flatMap g ++ p = V.flatMap g ++ q) :
    (U = V ∧ p = q) ∨
      (V = U ++ [a] ∧ p = g a ∧ q = []) ∨
      (U = V ++ [b] ∧ p = [] ∧ q = g b) := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => exact Or.inl ⟨rfl, by simpa using heq⟩
    | cons z V =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons,
        List.append_assoc] at heq
      have hza : z = a := by
        apply hinj
        apply List.IsPrefix.trans (l₂ := p) _ hp
        exact ⟨V.flatMap g ++ q, heq.symm⟩
      subst z
      have hlen := congrArg List.length heq
      simp only [List.length_append] at hlen
      have hplen : p.length = (g a).length := by
        have := hp.length_le
        omega
      have hpa : p = g a := hp.eq_of_length hplen
      have htail : V.flatMap g = [] := by
        apply List.length_eq_zero_iff.mp
        omega
      have hV : V = [] := by
        cases V with
        | nil => rfl
        | cons z V => exact (hne z ((List.flatMap_eq_nil_iff.mp htail) z (by simp))).elim
      subst V
      simp only [List.flatMap_nil, List.nil_append, hpa] at heq
      right
      left
      exact ⟨by simp, hpa, (List.append_left_inj (g a)).mp (by simpa using heq.symm)⟩
  | cons z U ih =>
    cases V with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append,
        List.append_assoc] at heq
      have hzb : z = b := by
        apply hinj
        apply List.IsPrefix.trans (l₂ := q) _ hq
        exact ⟨U.flatMap g ++ p, heq⟩
      subst z
      have hlen := congrArg List.length heq
      simp only [List.length_append] at hlen
      have hqlen : q.length = (g b).length := by
        have := hq.length_le
        omega
      have hqb : q = g b := hq.eq_of_length hqlen
      have htail : U.flatMap g = [] := by
        apply List.length_eq_zero_iff.mp
        omega
      have hU : U = [] := by
        cases U with
        | nil => rfl
        | cons z U => exact (hne z ((List.flatMap_eq_nil_iff.mp htail) z (by simp))).elim
      subst U
      simp only [List.flatMap_nil, hqb] at heq
      right
      right
      exact ⟨by simp, (List.append_left_inj (g b)).mp (by simpa using heq), hqb⟩
    | cons y V =>
      simp only [List.flatMap_cons, List.append_assoc] at heq
      have hzy : z = y := by
        rcases List.append_eq_append_iff.mp heq with ⟨d, h, -⟩ | ⟨d, h, -⟩
        · exact hinj ⟨d, h.symm⟩
        · exact (hinj ⟨d, h.symm⟩).symm
      subst y
      have htail : U.flatMap g ++ p = V.flatMap g ++ q :=
        (List.append_right_inj (g z)).mp heq
      rcases ih (V := V) htail with hsame | hextra | hextra
      · exact Or.inl ⟨by simp [hsame.1], hsame.2⟩
      · right
        left
        exact ⟨by simp [hextra.1], hextra.2⟩
      · right
        right
        exact ⟨by simp [hextra.1], hextra.2⟩

private theorem croch_suffix_parse {T : Type*} (f : TernaryAlphabet → List T)
    (hne : ∀ a, f a ≠ [])
    (hsuffix : ∀ {a b}, (f a).IsSuffix (f b) → a = b)
    {a b : TernaryAlphabet} {U V : List TernaryAlphabet} {A S : List T}
    (hA : A.IsSuffix (f a)) (hS : S.IsSuffix (f b))
    (heq : A ++ U.flatMap f = S ++ V.flatMap f) :
    (U = V ∧ A = S) ∨
      (V = a :: U ∧ A = f a ∧ S = []) ∨
      (U = b :: V ∧ A = [] ∧ S = f b) := by
  let g : TernaryAlphabet → List T := fun z => (f z).reverse
  have hgne : ∀ z, g z ≠ [] := by
    intro z hz
    apply hne z
    simpa [g] using congrArg List.reverse hz
  have hginj : ∀ {x y}, (g x).IsPrefix (g y) → x = y := by
    intro x y h
    apply hsuffix
    obtain ⟨r, hr⟩ := h
    refine ⟨r.reverse, ?_⟩
    simpa [g] using congrArg List.reverse hr
  have hp : A.reverse.IsPrefix (g a) := by
    obtain ⟨r, hr⟩ := hA
    refine ⟨r.reverse, ?_⟩
    simpa [g] using congrArg List.reverse hr
  have hq : S.reverse.IsPrefix (g b) := by
    obtain ⟨r, hr⟩ := hS
    refine ⟨r.reverse, ?_⟩
    simpa [g] using congrArg List.reverse hr
  have heq' : U.reverse.flatMap g ++ A.reverse =
      V.reverse.flatMap g ++ S.reverse := by
    simpa only [List.reverse_append, List.reverse_flatMap, g, Function.comp_def] using
      congrArg List.reverse heq
  rcases croch_prefix_parse g hgne hginj hp hq heq' with hsame | hextra | hextra
  · left
    exact ⟨by simpa using congrArg List.reverse hsame.1,
      by simpa using congrArg List.reverse hsame.2⟩
  · right
    left
    exact ⟨by simpa using congrArg List.reverse hextra.1,
      by simpa [g] using congrArg List.reverse hextra.2.1,
      by simpa using congrArg List.reverse hextra.2.2⟩
  · right
    right
    exact ⟨by simpa using congrArg List.reverse hextra.1,
      by simpa using congrArg List.reverse hextra.2.1,
      by simpa [g] using congrArg List.reverse hextra.2.2⟩

private theorem croch_prefix_cover {A T : Type*} (f : A → List T)
    (hne : ∀ a, f a ≠ []) {z : List T} (hz : z ≠ []) {w : List A}
    (hp : z.IsPrefix (w.flatMap f)) :
    ∃ l a r p s, w = l ++ a :: r ∧ f a = p ++ s ∧
      z = l.flatMap f ++ p ∧ p ≠ [] := by
  induction w generalizing z with
  | nil =>
    obtain ⟨q, hq⟩ := hp
    simp only [List.flatMap_nil, List.append_eq_nil_iff] at hq
    exact (hz hq.1).elim
  | cons a w ih =>
    obtain ⟨q, hq⟩ := hp
    simp only [List.flatMap_cons] at hq
    rcases List.append_eq_append_iff.mp hq with ⟨s, hfa, -⟩ | ⟨t, hzt, htail⟩
    · exact ⟨[], a, w, z, s, by simp, hfa, by simp, hz⟩
    · by_cases ht : t = []
      · subst t
        simp only [List.append_nil] at hzt
        exact ⟨[], a, w, f a, [], by simp, by simp, hzt, hne a⟩
      · obtain ⟨l, b, r, p, s, hw, hfb, htp, hpne⟩ :=
          ih ht ⟨q, htail.symm⟩
        refine ⟨a :: l, b, r, p, s, ?_, hfb, ?_, hpne⟩
        · simp [hw]
        · rw [hzt, htp]
          simp [List.append_assoc]

private theorem croch_proper_prefix_cut_or_tail {A T : Type*} (f : A → List T)
    (w : List A) (C : List T) {z q : List T} (hq : q ≠ [])
    (hcut : z ++ q = w.flatMap f ++ C) :
    (∃ l a r p s, w = l ++ a :: r ∧ f a = p ++ s ∧
      z = l.flatMap f ++ p ∧ s ≠ []) ∨
      ∃ p s, C = p ++ s ∧ z = w.flatMap f ++ p ∧ s ≠ [] := by
  induction w generalizing z q with
  | nil =>
    right
    exact ⟨z, q, by simpa using hcut.symm, by simp, hq⟩
  | cons a w ih =>
    simp only [List.flatMap_cons, List.append_assoc] at hcut
    rcases List.append_eq_append_iff.mp hcut with ⟨d, hfa, hqtail⟩ |
      ⟨t, hzt, htail⟩
    · by_cases hd : d = []
      · subst d
        simp only [List.append_nil] at hfa hqtail
        rcases ih (z := []) hq (by simpa using hqtail) with
            ⟨l, b, r, p, s, hw, hfb, htp, hsne⟩ |
            ⟨p, s, hC, htp, hsne⟩
        · left
          refine ⟨a :: l, b, r, p, s, ?_, hfb, ?_, hsne⟩
          · simp [hw]
          · calc
              z = f a := hfa.symm
              _ = f a ++ [] := by simp
              _ = f a ++ (l.flatMap f ++ p) := by rw [htp]
              _ = (a :: l).flatMap f ++ p := by simp [List.append_assoc]
        · right
          refine ⟨p, s, hC, ?_, hsne⟩
          calc
            z = f a := hfa.symm
            _ = f a ++ [] := by simp
            _ = f a ++ (w.flatMap f ++ p) := by rw [htp]
            _ = (a :: w).flatMap f ++ p := by simp [List.append_assoc]
      · left
        exact ⟨[], a, w, z, d, by simp, hfa, by simp, hd⟩
    · rcases ih hq htail.symm with
        ⟨l, b, r, p, s, hw, hfb, htp, hsne⟩ |
        ⟨p, s, hC, htp, hsne⟩
      · left
        refine ⟨a :: l, b, r, p, s, ?_, hfb, ?_, hsne⟩
        · simp [hw]
        · rw [hzt, htp]
          simp [List.append_assoc]
      · right
        refine ⟨p, s, hC, ?_, hsne⟩
        rw [hzt, htp]
        simp [List.append_assoc]

private theorem croch_suffix_cover {A T : Type*} (f : A → List T)
    (hne : ∀ a, f a ≠ []) {z : List T} (hz : z ≠ []) {w : List A}
    (hs : z.IsSuffix (w.flatMap f)) :
    ∃ l a r p s, w = l ++ a :: r ∧ f a = p ++ s ∧
      z = s ++ r.flatMap f ∧ s ≠ [] := by
  let g : A → List T := fun a => (f a).reverse
  have hgne : ∀ a, g a ≠ [] := by
    intro a ha
    exact hne a (by simpa [g] using congrArg List.reverse ha)
  obtain ⟨q, hq⟩ := hs
  have hp : z.reverse.IsPrefix (w.reverse.flatMap g) := by
    refine ⟨q.reverse, ?_⟩
    simpa only [List.reverse_append, List.reverse_flatMap, g, Function.comp_def] using
      congrArg List.reverse hq
  have hzrev : z.reverse ≠ [] := by simpa using hz
  obtain ⟨l, a, r, p, s, hw, hfa, hzp, hpne⟩ :=
    croch_prefix_cover g hgne hzrev hp
  refine ⟨r.reverse, a, l.reverse, s.reverse, p.reverse, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg List.reverse hw
  · simpa [g] using congrArg List.reverse hfa
  · simpa only [List.reverse_append, List.reverse_reverse, List.reverse_flatMap, g,
      Function.comp_def] using congrArg List.reverse hzp
  · simpa using hpne

private theorem croch_square_cover {T : Type*} (f : TernaryAlphabet → List T)
    (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {w : List TernaryAlphabet} {x : List T} (hx : x ≠ [])
    (hxx : (x ++ x).IsInfix (w.flatMap f)) :
    ∃ pre a mid c post pa A C sc,
      w = pre ++ a :: (mid ++ c :: post) ∧ f a = pa ++ A ∧ f c = C ++ sc ∧
        x ++ x = A ++ mid.flatMap f ++ C ∧ A ≠ [] ∧ C ≠ [] := by
  obtain ⟨u, v, huv⟩ := hxx
  have hz : x ++ x ++ v ≠ [] := by simp [hx]
  have hs : (x ++ x ++ v).IsSuffix (w.flatMap f) :=
    ⟨u, by simpa [List.append_assoc] using huv⟩
  obtain ⟨pre, a, r, pa, A, hw, hfa, htail, hA⟩ :=
    croch_suffix_cover f hne hz hs
  rcases List.append_eq_append_iff.mp htail with ⟨d, hAd, -⟩ | ⟨z, hxxz, hr⟩
  · have hin : (x ++ x).IsInfix (f a) :=
      ⟨pa, d, by rw [hfa, hAd]; simp [List.append_assoc]⟩
    exact (croch_not_squarefree_of_square_infix hx hin
      (croch_letter_image_squarefree f htest a)).elim
  · by_cases hz0 : z = []
    · subst z
      simp only [List.append_nil] at hxxz
      have hin : (x ++ x).IsInfix (f a) := ⟨pa, [], by simp [hfa, hxxz]⟩
      exact (croch_not_squarefree_of_square_infix hx hin
        (croch_letter_image_squarefree f htest a)).elim
    · obtain ⟨mid, c, post, C, sc, hrword, hfc, hzcover, hC⟩ :=
        croch_prefix_cover f hne hz0 ⟨v, hr.symm⟩
      refine ⟨pre, a, mid, c, post, pa, A, C, sc, ?_, hfa, hfc, ?_, hA, hC⟩
      · rw [hw, hrword]
      · rw [hxxz, hzcover]
        simp [List.append_assoc]

private theorem croch_middle_length {T : Type*} (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {a c : TernaryAlphabet} {mid : List TernaryAlphabet}
    {pa A C sc x : List T} (hx : x ≠ []) (hq : IsSquareFreeWord (a :: mid ++ [c]))
    (hfa : f a = pa ++ A) (hfc : f c = C ++ sc)
    (hxx : x ++ x = A ++ mid.flatMap f ++ C) : 4 ≤ mid.length := by
  by_contra hlen
  have hle : (a :: mid ++ [c]).length ≤ 5 := by simp; omega
  have hout := htest (a :: mid ++ [c]) hle hq
  have hin : (x ++ x).IsInfix ((a :: mid ++ [c]).flatMap f) := by
    refine ⟨pa, sc, ?_⟩
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil]
    rw [hfa, hfc, hxx]
    simp [List.append_assoc]
  exact croch_not_squarefree_of_square_infix hx hin hout

private theorem croch_midpoint_cover {T : Type*} (f : TernaryAlphabet → List T)
    (hne : ∀ a, f a ≠ [])
    {a c : TernaryAlphabet} {mid : List TernaryAlphabet}
    {pa A C sc x : List T} (hx : x ≠ []) (hq : IsSquareFreeWord (a :: mid ++ [c]))
    (hmidlen : 4 ≤ mid.length) (hfa : f a = pa ++ A) (hfc : f c = C ++ sc)
    (hxx : x ++ x = A ++ mid.flatMap f ++ C) :
    ∃ U b V P S, mid = U ++ b :: V ∧ f b = P ++ S ∧
      x = A ++ U.flatMap f ++ P ∧ x = S ++ V.flatMap f ++ C ∧ S ≠ [] := by
  have hmid : IsSquareFreeWord mid := hq.of_isInfix ⟨[a], [c], by simp⟩
  have hxx' : x ++ x = A ++ (mid.flatMap f ++ C) := by
    simpa [List.append_assoc] using hxx
  rcases List.append_eq_append_iff.mp hxx' with ⟨d, hAx, hxrest⟩ |
    ⟨z, hxA, hrest⟩
  · have hmx : (mid.flatMap f).IsInfix x :=
      ⟨d, C, by simpa [List.append_assoc] using hxrest.symm⟩
    have hxa : x.IsInfix (f a) :=
      ⟨pa, d, by rw [hfa, hAx]; simp [List.append_assoc]⟩
    have hle := croch_at_most_three f hne hmid (hmx.trans hxa)
    omega
  · by_cases hz : z = []
    · subst z
      simp only [List.append_nil, List.nil_append] at hxA hrest
      have hmx : (mid.flatMap f).IsInfix x := ⟨[], C, by simpa using hrest⟩
      have hxa : x.IsInfix (f a) := ⟨pa, [], by simp [hfa, hxA]⟩
      have hle := croch_at_most_three f hne hmid (hmx.trans hxa)
      omega
    · rcases croch_proper_prefix_cut_or_tail f mid C hx hrest.symm with
        ⟨U, b, V, P, S, hmidword, hfb, hzcut, hSne⟩ |
        ⟨P, S, hC, hzcut, hSne⟩
      · refine ⟨U, b, V, P, S, hmidword, hfb, ?_, ?_, hSne⟩
        · rw [hxA, hzcut]
          simp [List.append_assoc]
        · have heq : (U.flatMap f ++ P) ++ (S ++ V.flatMap f ++ C) =
              (U.flatMap f ++ P) ++ x := by
            calc
              (U.flatMap f ++ P) ++ (S ++ V.flatMap f ++ C) =
                  mid.flatMap f ++ C := by
                    rw [hmidword]
                    simp only [List.flatMap_append, List.flatMap_cons]
                    rw [hfb]
                    simp [List.append_assoc]
              _ = z ++ x := hrest
              _ = (U.flatMap f ++ P) ++ x := by rw [hzcut]
          exact ((List.append_right_inj (U.flatMap f ++ P)).mp heq).symm
      · have heq : (mid.flatMap f ++ P) ++ S = (mid.flatMap f ++ P) ++ x := by
          calc
            (mid.flatMap f ++ P) ++ S = mid.flatMap f ++ C := by
              rw [hC]
              simp [List.append_assoc]
            _ = z ++ x := hrest
            _ = (mid.flatMap f ++ P) ++ x := by rw [hzcut]
        have hSx : S = x := (List.append_right_inj (mid.flatMap f ++ P)).mp heq
        have hmx : (mid.flatMap f).IsInfix x :=
          ⟨A, P, by rw [hxA, hzcut]; simp [List.append_assoc]⟩
        have hxc : x.IsInfix (f c) :=
          ⟨P, sc, by rw [hfc, hC, hSx]⟩
        have hle := croch_at_most_three f hne hmid (hmx.trans hxc)
        omega

private theorem croch_ne_of_pair_infix {α : Type*} {a b : α} {w : List α}
    (hw : IsSquareFreeWord w) (hab : [a, b].IsInfix w) : a ≠ b := by
  intro h
  subst b
  exact hw [a, a] hab ⟨[a], by simp, rfl⟩

/-- Overlap bound behind the endpoint bounds. Assume that `f` sends every squarefree word of length
at most five to a squarefree word, that the words `U γ` and `β V` are squarefree, and that `U` and
`V` are not both empty. If `S` is a suffix of `f β`, `P` is a prefix of `f γ`, and
`A ++ f(U) ++ P = S ++ f(V) ++ C`, then `S` is at most as long as `A ++ f(U)`. -/
private theorem croch_split_bound {T : Type*} (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {β γ : TernaryAlphabet} {U V : List TernaryAlphabet} {A P S C : List T}
    (hUγ : IsSquareFreeWord (U ++ [γ])) (hβV : IsSquareFreeWord (β :: V))
    (hlen : 0 < U.length + V.length) (hS : S.IsSuffix (f β)) (hP : P.IsPrefix (f γ))
    (heq : A ++ U.flatMap f ++ P = S ++ V.flatMap f ++ C) :
    S.length ≤ (A ++ U.flatMap f).length := by
  by_contra hshort
  obtain ⟨d, rfl⟩ : (A ++ U.flatMap f).IsPrefix S :=
    List.prefix_of_prefix_length_le ⟨P, heq⟩ ⟨V.flatMap f ++ C, by simp⟩ (by omega)
  have hd : d ≠ [] := by
    rintro rfl
    simp at hshort
  obtain rfl : P = d ++ V.flatMap f ++ C := by simpa [List.append_assoc] using heq
  rcases List.eq_nil_or_concat' U with rfl | ⟨U, z, rfl⟩
  · cases V with
    | nil => simp at hlen
    | cons z V =>
      exact croch_no_prefix_overlap f htest (z := z)
        (croch_ne_of_pair_infix hβV ⟨[], V, by simp⟩) hd
        ((List.suffix_append _ _).trans hS)
        (List.IsPrefix.trans ⟨V.flatMap f ++ C, by simp⟩ hP)
  · exact croch_no_suffix_overlap f htest (z := z)
      (croch_ne_of_pair_infix hUγ ⟨U, [], by simp⟩) hd
      (List.IsPrefix.trans ⟨V.flatMap f ++ C, by simp⟩ hP)
      (List.IsSuffix.trans ⟨A ++ U.flatMap f, by simp⟩ hS)

private theorem croch_endpoint_bounds {T : Type*} (f : TernaryAlphabet → List T)
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {a b c : TernaryAlphabet} {U V : List TernaryAlphabet}
    {pa A P S C sc x : List T} (hq : IsSquareFreeWord (a :: U ++ b :: V ++ [c]))
    (hlen : 3 ≤ U.length + V.length) (hfa : f a = pa ++ A) (hfb : f b = P ++ S)
    (hfc : f c = C ++ sc) (hx₁ : x = A ++ U.flatMap f ++ P)
    (hx₂ : x = S ++ V.flatMap f ++ C) :
    S.length + P.length ≤ x.length ∧ A.length + C.length ≤ x.length := by
  have hS := croch_split_bound f htest (hq.of_isInfix ⟨[a], V ++ [c], by simp⟩)
    (hq.of_isInfix ⟨a :: U, [c], by simp⟩) (by omega) ⟨P, hfb.symm⟩ ⟨S, hfb.symm⟩
    (hx₁.symm.trans hx₂)
  have hA := croch_split_bound f htest (hq.of_isInfix ⟨a :: U ++ [b], [], by simp⟩)
    (hq.of_isInfix ⟨[], b :: V ++ [c], by simp⟩) (by omega) ⟨pa, hfa.symm⟩ ⟨sc, hfc.symm⟩
    (hx₂.symm.trans hx₁)
  have hx₁len := congrArg List.length hx₁
  have hx₂len := congrArg List.length hx₂
  simp only [List.length_append] at hS hA hx₁len hx₂len
  omega

private theorem croch_midpoint_cover_prefix {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {a c : TernaryAlphabet} {mid : List TernaryAlphabet}
    {pa A C sc x : List T} (hx : x ≠ []) (hC : C ≠ [])
    (hq : IsSquareFreeWord (a :: mid ++ [c])) (hmidlen : 4 ≤ mid.length)
    (hfa : f a = pa ++ A) (hfc : f c = C ++ sc)
    (hxx : x ++ x = A ++ mid.flatMap f ++ C) :
    ∃ U b V P S, mid = U ++ b :: V ∧ f b = P ++ S ∧
      x = A ++ U.flatMap f ++ P ∧ x = S ++ V.flatMap f ++ C ∧ P ≠ [] := by
  obtain ⟨U, b, V, P, S, hmid, hfb, hx₁, hx₂, hSne⟩ :=
    croch_midpoint_cover f hne hx hq hmidlen hfa hfc hxx
  by_cases hP : P = []
  · subst P
    simp only [List.append_nil] at hfb hx₁
    by_cases hU : U = []
    · subst U
      simp only [List.flatMap_nil, List.append_nil] at hx₁
      simp only [List.nil_append] at hmid
      have hlen : 3 ≤ V.length := by
        have hmidlen' := hmidlen
        rw [hmid] at hmidlen'
        simp only [List.length_cons] at hmidlen'
        omega
      have hq' : IsSquareFreeWord (a :: [] ++ b :: V ++ [c]) := by
        simpa [hmid] using hq
      have hbound := (croch_endpoint_bounds f htest hq' (by simpa using hlen)
        hfa hfb hfc (by simpa using hx₁) hx₂).2
      have hxlen := congrArg List.length hx₁
      have : C = [] := List.length_eq_zero_iff.mp (by omega)
      exact (hC this).elim
    · let z := U.getLast hU
      have hflat : U.flatMap f = U.dropLast.flatMap f ++ f z := by
        rw [← List.dropLast_append_getLast hU]
        simp [z]
      refine ⟨U.dropLast, z, b :: V, f z, [], ?_, by simp, ?_, ?_, hne z⟩
      · rw [hmid, ← List.dropLast_append_getLast hU]
        simp [z, List.append_assoc]
      · rw [hx₁, hflat]
        simp [List.append_assoc]
      · simpa [List.flatMap_cons, hfb, List.append_assoc] using hx₂
  · exact ⟨U, b, V, P, S, hmid, hfb, hx₁, hx₂, hP⟩

/-- If `f a = pa ++ A`, `f b = P ++ S`, `f c = C ++ sc`, `x = A ++ f(U) ++ P` and
`x = S ++ f(V) ++ C`, then the image of the word `a U b V c` is `pa ++ (x ++ x) ++ sc`. -/
private theorem croch_image_eq_square {T : Type*} (f : TernaryAlphabet → List T)
    {a b c : TernaryAlphabet} {U V : List TernaryAlphabet} {pa A P S C sc x : List T}
    (hfa : f a = pa ++ A) (hfb : f b = P ++ S) (hfc : f c = C ++ sc)
    (hx₁ : x = A ++ U.flatMap f ++ P) (hx₂ : x = S ++ V.flatMap f ++ C) :
    (a :: U ++ b :: V ++ [c]).flatMap f = pa ++ (x ++ x) ++ sc := by
  calc
    (a :: U ++ b :: V ++ [c]).flatMap f =
        pa ++ ((A ++ U.flatMap f ++ P) ++ (S ++ V.flatMap f ++ C)) ++ sc := by
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
            List.append_nil]
          rw [hfa, hfb, hfc]
          simp [List.append_assoc]
    _ = pa ++ (x ++ x) ++ sc := by rw [← hx₁, ← hx₂]

/-- Assume that every `f a` is nonempty, that `f` sends every squarefree word of length at most five
to a squarefree word, and that `V` is squarefree. If the nonempty word `d` is a suffix of `f(V)` and
`f γ = d ++ E ++ R` with `E` nonempty, then `f(V) ++ E ++ R` contains a square `t ++ t` with `t`
nonempty and shorter than `f(V)`. -/
private theorem croch_square_of_suffix_overlap {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {γ : TernaryAlphabet} {V : List TernaryAlphabet} {d E R : List T}
    (hV : IsSquareFreeWord V) (hd : d ≠ []) (hE : E ≠ [])
    (hdV : d.IsSuffix (V.flatMap f)) (hγ : f γ = d ++ E ++ R) :
    ∃ t : List T, t ≠ [] ∧ t.length < (V.flatMap f).length ∧
      (t ++ t).IsInfix (V.flatMap f ++ E ++ R) := by
  obtain ⟨V₀, z, D, t, s, rfl, hfz, rfl, hsne⟩ := croch_suffix_cover f hne hd hdV
  cases D with
  | cons y D =>
    exact (croch_no_prefix_overlap f htest (z := y) (γ := γ)
      (croch_ne_of_pair_infix hV ⟨V₀, D, by simp⟩) hsne ⟨t, hfz.symm⟩
      ⟨D.flatMap f ++ E ++ R, by simp [hγ]⟩).elim
  | nil =>
    simp only [List.flatMap_nil, List.append_nil] at hγ
    obtain rfl : z = γ := by
      by_contra hzγ
      exact croch_no_image_overlap f htest hzγ hsne ⟨t, hfz.symm⟩ ⟨E ++ R, by simp [hγ]⟩
    have hrel : t ++ s = s ++ E ++ R := hfz.symm.trans hγ
    have hlen := congrArg List.length hrel
    have hspos := List.length_pos_iff.mpr hsne
    have hEpos := List.length_pos_iff.mpr hE
    simp only [List.length_append] at hlen
    refine ⟨t, List.length_pos_iff.mp (by omega), ?_, V₀.flatMap f, s, ?_⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
        hfz]
      omega
    · simpa [hfz] using hrel

private theorem croch_short_final_prefix {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {W : List T} {a b c : TernaryAlphabet} {U V : List TernaryAlphabet}
    {pa A P S C sc x : List T}
    (hq : IsSquareFreeWord (a :: U ++ b :: V ++ [c]))
    (hqW : ((a :: U ++ b :: V ++ [c]).flatMap f).IsInfix W)
    (hmin : ∀ {z : List T}, z ≠ [] → (z ++ z).IsInfix W → x.length ≤ z.length)
    (hlen : 3 ≤ U.length + V.length) (hCne : C ≠ [])
    (hfa : f a = pa ++ A) (hfb : f b = P ++ S) (hfc : f c = C ++ sc)
    (hx₁ : x = A ++ U.flatMap f ++ P) (hx₂ : x = S ++ V.flatMap f ++ C)
    (hshort : C.length < P.length) : False := by
  have hP : P.IsSuffix x :=
    ⟨A ++ U.flatMap f, by simpa [List.append_assoc] using hx₁.symm⟩
  have hC : C.IsSuffix x :=
    ⟨S ++ V.flatMap f, by simpa [List.append_assoc] using hx₂.symm⟩
  obtain ⟨d, rfl⟩ := List.suffix_of_suffix_length_le hC hP (Nat.le_of_lt hshort)
  have hd : d ≠ [] := by
    rintro rfl
    simp at hshort
  have hbound := (croch_endpoint_bounds f htest hq hlen hfa hfb hfc hx₁ hx₂).1
  have hxlen := congrArg List.length hx₂
  simp only [List.length_append] at hxlen hbound
  have hdV : d.IsSuffix (V.flatMap f) := by
    refine List.suffix_of_suffix_length_le (l₃ := S ++ V.flatMap f) ⟨A ++ U.flatMap f, ?_⟩
      (List.suffix_append _ _) (by omega)
    apply (List.append_left_inj C).mp
    simpa [List.append_assoc] using hx₁.symm.trans hx₂
  obtain ⟨t, ht, htlen, htt⟩ := croch_square_of_suffix_overlap f hne htest
    (hq.of_isInfix ⟨a :: U ++ [b], [c], by simp⟩) hd hCne hdV hfb
  have hin : (V.flatMap f ++ C ++ S).IsInfix ((a :: U ++ b :: V ++ [c]).flatMap f) := by
    refine ⟨pa ++ S, V.flatMap f ++ C ++ sc, ?_⟩
    rw [croch_image_eq_square f hfa hfb hfc hx₁ hx₂, hx₂]
    simp [List.append_assoc]
  have := hmin ht ((htt.trans hin).trans hqW)
  omega

private theorem croch_middle_final_prefix {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {W : List T} {a b c : TernaryAlphabet} {U V : List TernaryAlphabet}
    {pa A P S C sc x : List T}
    (hq : IsSquareFreeWord (a :: U ++ b :: V ++ [c]))
    (hqW : ((a :: U ++ b :: V ++ [c]).flatMap f).IsInfix W)
    (hmin : ∀ {z : List T}, z ≠ [] → (z ++ z).IsInfix W → x.length ≤ z.length)
    (hAne : A ≠ []) (hPne : P ≠ [])
    (hfa : f a = pa ++ A) (hfb : f b = P ++ S) (hfc : f c = C ++ sc)
    (hx₁ : x = A ++ U.flatMap f ++ P) (hx₂ : x = S ++ V.flatMap f ++ C)
    (hmiddle : P.length ≤ C.length ∧ C.length ≤ (U.flatMap f ++ P).length) : False := by
  have hP : P.IsSuffix x :=
    ⟨A ++ U.flatMap f, by simpa [List.append_assoc] using hx₁.symm⟩
  have hC : C.IsSuffix x :=
    ⟨S ++ V.flatMap f, by simpa [List.append_assoc] using hx₂.symm⟩
  obtain ⟨d, rfl⟩ := List.suffix_of_suffix_length_le hP hC hmiddle.1
  have hUP : (U.flatMap f ++ P).IsSuffix x :=
    ⟨A, by simpa [List.append_assoc] using hx₁.symm⟩
  by_cases hd : d = []
  · subst d
    simp only [List.nil_append] at hfc hx₂
    have hcancel : A ++ U.flatMap f = S ++ V.flatMap f := by
      apply (List.append_left_inj P).mp
      calc
        (A ++ U.flatMap f) ++ P = x := by simpa [List.append_assoc] using hx₁.symm
        _ = (S ++ V.flatMap f) ++ P := by simpa [List.append_assoc] using hx₂
    rcases croch_suffix_parse f hne (croch_eq_of_image_suffix f hne htest)
        ⟨pa, hfa.symm⟩ ⟨P, hfb.symm⟩ hcancel with hsame | hextra | hextra
    · rcases hsame with ⟨rfl, rfl⟩
      have hab : a ≠ b := by
        intro hab
        subst b
        apply hq ((a :: U) ++ (a :: U))
        · exact ⟨[], [c], by simp [List.append_assoc]⟩
        · exact ⟨a :: U, by simp, rfl⟩
      have hbc : b ≠ c := by
        intro hbc
        subst c
        apply hq ((U ++ [b]) ++ (U ++ [b]))
        · exact ⟨[a], [], by simp [List.append_assoc]⟩
        · exact ⟨U ++ [b], by simp, rfl⟩
      have hout := htest [a, b, c] (by simp) (croch_squarefree_triple hab hbc)
      apply hout ((A ++ P) ++ (A ++ P))
      · refine ⟨pa, sc, ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hfa, hfb, hfc]
        simp [List.append_assoc]
      · exact ⟨A ++ P, by simp [hPne], rfl⟩
    · rcases hextra with ⟨rfl, rfl, rfl⟩
      have hbc : b ≠ c := by
        intro hbc
        subst c
        apply hq ((a :: U ++ [b]) ++ (a :: U ++ [b]))
        · exact ⟨[], [], by simp [List.append_assoc]⟩
        · exact ⟨a :: U ++ [b], by simp, rfl⟩
      have hout := htest [b, c] (by simp) (croch_squarefree_pair hbc)
      apply hout (P ++ P)
      · refine ⟨[], sc, ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
        rw [hfb, hfc]
        simp
      · exact ⟨P, hPne, rfl⟩
    · exact hAne hextra.2.1
  · have hdU : d.IsSuffix (U.flatMap f) :=
      List.suffix_append_self_iff.mp (List.suffix_of_suffix_length_le hC hUP hmiddle.2)
    obtain ⟨t, ht, htlen, htt⟩ := croch_square_of_suffix_overlap f hne htest
      (hq.of_isInfix ⟨[a], b :: V ++ [c], by simp⟩) hd hPne hdU hfc
    have hin : (U.flatMap f ++ P ++ sc).IsInfix ((a :: U ++ b :: V ++ [c]).flatMap f) := by
      refine ⟨pa ++ x ++ A, [], ?_⟩
      rw [croch_image_eq_square f hfa hfb hfc hx₁ hx₂, hx₁]
      simp [List.append_assoc]
    have := hmin ht ((htt.trans hin).trans hqW)
    have hxlen := congrArg List.length hx₁
    simp only [List.length_append] at hxlen
    omega

private theorem croch_synchronize_minimal_square {T : Type*}
    (f : TernaryAlphabet → List T) (hne : ∀ a, f a ≠ [])
    (htest : ∀ w : List TernaryAlphabet, w.length ≤ 5 →
      IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f))
    {W : List T} {a c : TernaryAlphabet} {mid : List TernaryAlphabet}
    {pa A C sc x : List T} (hx : x ≠ [])
    (hq : IsSquareFreeWord (a :: mid ++ [c]))
    (hqW : ((a :: mid ++ [c]).flatMap f).IsInfix W)
    (hmin : ∀ {z : List T}, z ≠ [] → (z ++ z).IsInfix W → x.length ≤ z.length)
    (hfa : f a = pa ++ A) (hfc : f c = C ++ sc)
    (hxx : x ++ x = A ++ mid.flatMap f ++ C) (hAne : A ≠ []) (hCne : C ≠ []) : False := by
  have hmidlen := croch_middle_length f htest hx hq hfa hfc hxx
  obtain ⟨U, b, V, P, S, hmid, hfb, hx₁, hx₂, hPne⟩ :=
    croch_midpoint_cover_prefix f hne htest hx hCne hq hmidlen hfa hfc hxx
  subst mid
  have hlen : 3 ≤ U.length + V.length := by
    simp only [List.length_append, List.length_cons] at hmidlen
    omega
  by_cases hshort : C.length < P.length
  · exact croch_short_final_prefix f hne htest hq hqW hmin hlen hCne
      hfa hfb hfc hx₁ hx₂ hshort
  have hbound := (croch_endpoint_bounds f htest hq hlen hfa hfb hfc hx₁ hx₂).2
  have hxlen := congrArg List.length hx₁
  simp only [List.length_append] at hxlen
  exact croch_middle_final_prefix f hne htest hq hqW hmin hAne hPne
    hfa hfb hfc hx₁ hx₂ ⟨Nat.le_of_not_gt hshort, by rw [List.length_append]; omega⟩

/-- **Crochemore's square-freeness test.** Let $f$ map each letter of the three-letter alphabet
$\{a, b, c\}$ to a finite word over a set $T$, and extend $f$ to words by concatenation,
$f(x_1 \cdots x_n) = f(x_1) \cdots f(x_n)$. Then $f$ maps every square-free word over
$\{a, b, c\}$ to a square-free word if and only if it maps every square-free word over
$\{a, b, c\}$ of length at most $5$ to a square-free word.

A word is square-free when no factor has the form $uu$ with $u$ nonempty. No non-erasing
hypothesis is assumed: the image of a letter may be empty.

Proof: reduce erasing morphisms first, then apply Currie's synchronization
method to a shortest square occurrence and its shortest source-word cover.

Proves `Wanted` entry `crochemore_squarefree_test_set`.

Source: Currie, lines 99-100 of
`https://cs.uwaterloo.ca/journals/JIS/VOL22/Currie/currie20.tex`, span SHA-256
`ae0ba8107ccc5dfcd1a4065609be8a31f1a809ea3f1f9b37ce7a2cd762dd5bf9`; primary reference
Crochemore, Theoret. Comput. Sci. 18(2) (1982), DOI 10.1016/0304-3975(82)90023-8.
-/
public theorem crochemore_squarefree_test_set
    {T : Type*} (f : TernaryAlphabet → List T) :
    (∀ w : List TernaryAlphabet, IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f)) ↔
      ∀ w : List TernaryAlphabet, w.length ≤ 5 →
        IsSquareFreeWord w → IsSquareFreeWord (w.flatMap f) := by
  classical
  constructor
  · intro hall w _ hw
    exact hall w hw
  · intro htest w hw
    rcases croch_empty_or_nonempty f htest with hall | hne
    · have himage : w.flatMap f = [] :=
        List.flatMap_eq_nil_iff.mpr fun a _ => hall a
      rw [himage]
      exact croch_squarefree_of_length_le_three [] (by simp) (by simp)
    · by_contra hbad
      rw [IsSquareFreeWord] at hbad
      push Not at hbad
      obtain ⟨s, hs, y, hy, hsy⟩ := hbad
      subst s
      let p : Nat → Prop := fun n => ∃ z : List T,
        z ≠ [] ∧ z.length = n ∧ (z ++ z).IsInfix (w.flatMap f)
      have hp : ∃ n, p n := ⟨y.length, y, hy, rfl, hs⟩
      obtain ⟨x, hx, hxlen, hxx⟩ := Nat.find_spec hp
      have hmin : ∀ {z : List T}, z ≠ [] → (z ++ z).IsInfix (w.flatMap f) →
          x.length ≤ z.length := by
        intro z hz hzz
        rw [hxlen]
        exact Nat.find_min' hp ⟨z, hz, rfl, hzz⟩
      obtain ⟨pre, a, mid, c, post, pa, A, C, sc, hwcover, hfa, hfc,
          hxxeq, hAne, hCne⟩ := croch_square_cover f hne htest hx hxx
      have hqinf : (a :: mid ++ [c]).IsInfix w := by
        refine ⟨pre, post, ?_⟩
        rw [hwcover]
        simp [List.append_assoc]
      exact croch_synchronize_minimal_square f hne htest hx
        (hw.of_isInfix hqinf) (hqinf.flatMap f) hmin hfa hfc hxxeq hAne hCne

end MetaMathlibExt
