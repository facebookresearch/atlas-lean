/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Words
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Crossings of two sequences in a free group and their images under automorphisms

Two sequences `X` and `Y` of elements of a free group cross at `(v, d)` if almost all terms of `Y`
and only finitely many terms of `X` lie in the direction `d` from `v`. Suppose that the lengths of
the terms of both sequences tend to infinity, and that for any two different letters there are `k`
vertices from which `X` points to the first and `Y` to the second. In rank at least three, this
module bounds from below the number of crossings of the images of `X` and `Y` under an automorphism,
with a better bound if the automorphism is not, up to a change of base point, a permutation of the
letters (`turnCount_mul_le`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ}

/-! ### Properties of finite depth and mixed words -/

/-- If `h` is strictly shorter than `g`, then the reduced words of `g * h` and `g` have the same
first letter. -/
private lemma head?_mul_of_norm_lt {g h : FreeRank n} (hgt : norm h < norm g) :
    (g * h).toWord.head? = g.toWord.head? := by
  obtain ⟨a, b, c, h₁, h₂, h₃⟩ := exists_tripod g h
  rw [h₁, h₃]
  cases a with
  | cons => rfl
  | nil =>
    simp only [norm, h₁, h₂, List.length_append, List.length_nil, invRev_length] at hgt
    omega

/-- The reduced word of `e g` starts with the letter `d`, where `g` is the element that the word `w`
represents. -/
private def ImageStartsWith (e : FreeRank n ≃* FreeRank n) (d : Letter n) (w : Word n) : Prop :=
  (e (FreeGroup.mk w)).toWord.head? = some d

/-- For every automorphism `e` and letter `d` there is an `N` such that, for every reduced word
`u ++ v` with `u` of length at least `N`, the reduced word of the image of `u ++ v` under `e` starts
with `d` exactly when that of the image of `u` does. -/
private lemma exists_depth (e : FreeRank n ≃* FreeRank n) (d : Letter n) :
    ∃ N : ℕ, ∀ u v : Word n, N ≤ u.length → IsReduced (u ++ v) →
      (ImageStartsWith e d (u ++ v) ↔ ImageStartsWith e d u) := by
  obtain ⟨A, ha⟩ := exists_norm_le_mul_norm e
  obtain ⟨B, hb⟩ := exists_norm_le_mul_norm e.symm
  refine ⟨B * A + 1, fun u v => ?_⟩
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    intro h hu
    rw [← List.append_assoc] at hu ⊢
    have hw : IsReduced (u ++ w) := hu.infix ⟨[], [a], rfl⟩
    refine Iff.trans ?_ (ih h hw)
    have h₁ : norm (e (FreeGroup.mk [a])) ≤ A := by
      simpa [norm] using ha (FreeGroup.mk [a])
    have h₂ := hb (e (FreeGroup.mk (u ++ w)))
    rw [MulEquiv.symm_apply_apply, show norm (FreeGroup.mk (u ++ w)) = u.length + w.length by
      rw [norm, toWord_mk, hw.reduce_eq, List.length_append]] at h₂
    have h₃ : norm (e (FreeGroup.mk [a])) < norm (e (FreeGroup.mk (u ++ w))) := by
      by_contra! he
      have := h₂.trans (Nat.mul_le_mul_left B (he.trans h₁))
      omega
    unfold ImageStartsWith
    rw [← mul_mk, map_mul, head?_mul_of_norm_lt h₃]

/-- The word `w` is mixed for `C` and `N`: it has two reduced extensions `w ++ v` of length at least
`N`, one with the property `C` and one without it. -/
private def IsMixed (C : Word n → Prop) (N : ℕ) (w : Word n) : Prop :=
  (∃ v, N ≤ (w ++ v).length ∧ IsReduced (w ++ v) ∧ C (w ++ v)) ∧
  (∃ v, N ≤ (w ++ v).length ∧ IsReduced (w ++ v) ∧ ¬ C (w ++ v))

/-- Suppose that `C` holds for a reduced word `u ++ v` exactly when it holds for `u`, whenever `u`
has length at least `N`. Then every word `w` that is mixed for `C` and `N` has a mixed extension
`w ++ z` such that no word `w ++ z ++ [a]` is mixed. -/
private lemma exists_maximal_isMixed {C : Word n → Prop} {N : ℕ}
    (bound : ∀ u v : Word n, N ≤ u.length → IsReduced (u ++ v) → (C (u ++ v) ↔ C u)) (w : Word n)
    (hw : IsMixed C N w) :
    ∃ z : Word n, IsMixed C N (w ++ z) ∧ ∀ a, ¬ IsMixed C N ((w ++ z) ++ [a]) := by
  have hlt : w.length < N := by
    obtain ⟨⟨x, _, hx, hx'⟩, ⟨y, _, hy, hy'⟩⟩ := hw
    by_contra! he
    exact hy' ((bound _ _ he hy).mpr ((bound _ _ he hx).mp hx'))
  by_cases he : ∃ a, IsMixed C N (w ++ [a])
  · obtain ⟨a, ha⟩ := he
    obtain ⟨z, hz, hz'⟩ := exists_maximal_isMixed bound (w ++ [a]) ha
    exact ⟨[a] ++ z, by rw [← List.append_assoc]; exact ⟨hz, hz'⟩⟩
  · exact ⟨[], by simpa using And.intro hw (not_exists.mp he)⟩
termination_by N - w.length
decreasing_by simp; omega

/-- For every automorphism `e`, letter `d` and `N`, the empty word is mixed for the property that
the reduced word of the image under `e` starts with `d`. -/
private lemma isMixed_nil (e : FreeRank n ≃* FreeRank n) (d : Letter n) (N : ℕ) :
    IsMixed (ImageStartsWith e d) N [] := by
  obtain ⟨C, hc⟩ := exists_norm_le_mul_norm e
  have mkSide (a : Letter n) : ∃ w : Word n, N ≤ w.length ∧ IsReduced w ∧
      (e (FreeGroup.mk w)).toWord.head? = some a := by
    let k := C * N + 1
    let g := if a.2 then (FreeGroup.of a.1 : FreeRank n) ^ k else
      ((FreeGroup.of a.1 : FreeRank n) ^ k)⁻¹
    have hg : g.toWord = List.replicate k a := by
      obtain ⟨i, b⟩ := a
      cases b <;> simp [g, toWord_inv, toWord_of_pow, invRev]
    refine ⟨(e.symm g).toWord, ?_, isReduced_toWord, ?_⟩
    · have ht := hc (e.symm g)
      rw [MulEquiv.apply_symm_apply, norm, hg, List.length_replicate] at ht
      change N ≤ norm (e.symm g)
      by_contra! hn
      have := ht.trans (Nat.mul_le_mul_left C hn.le)
      unfold k at this
      omega
    · rw [mk_toWord, MulEquiv.apply_symm_apply, hg]
      simp [k, List.replicate_succ]
  obtain ⟨x, hx, hx', hx''⟩ := mkSide d
  obtain ⟨y, hy, hy', hy''⟩ := mkSide (invLetter d)
  refine ⟨⟨x, hx, hx', hx''⟩, y, hy, hy', ?_⟩
  simp [ImageStartsWith, hy'', invLetter, Prod.ext_iff]

/-! ### Stars of pure directions -/

/-- The direction `a` at `v` is pure for `C`, with the value `b`: for all long enough `x` whose
reduced word starts with `a`, `C (v * x)` holds exactly when `b` does. -/
private def PureDirection (C : FreeRank n → Prop) (v : FreeRank n) (a : Letter n) (b : Prop) :
    Prop :=
  ∃ N, ∀ x : FreeRank n, N ≤ norm x → x.toWord.head? = some a → (C (v * x) ↔ b)

/-- The vertex `v` is the centre of a star of `C` that leaves out `excluded`: every direction at `v`
other than `excluded` is pure for `C`, and both truth values occur among the values of these
directions. -/
private def IsStar (C : FreeRank n → Prop) (v : FreeRank n) (excluded : Option (Letter n)) : Prop :=
  ∃ f : Letter n → Prop, (∃ a, some a ≠ excluded ∧ f a) ∧ (∃ b, some b ≠ excluded ∧ ¬ f b) ∧
    ∀ a, some a ≠ excluded → PureDirection C v a (f a)

/-- The property `C` has depth `N`: for every reduced word `u ++ v` with `u` of length at least `N`,
`C` holds for the element that `u ++ v` represents exactly when it holds for the one that `u`
represents. -/
private def HasDepth (C : FreeRank n → Prop) (N : ℕ) : Prop :=
  ∀ u v : Word n, N ≤ u.length → IsReduced (u ++ v) →
    (C (FreeGroup.mk (u ++ v)) ↔ C (FreeGroup.mk u))

/-- If `C` has depth `N`, then the property `C (x * g)` of `g` has depth `norm x + N`. -/
private lemma hasDepth_translate {C : FreeRank n → Prop} {N : ℕ} (h : HasDepth C N)
    (x : FreeRank n) : HasDepth (fun g => C (x * g)) (norm x + N) := by
  intro u v hl hu
  have hr := hu.infix (L₁ := u) ⟨[], v, rfl⟩
  obtain ⟨a, b, c, hx, hy, hz⟩ := exists_tripod x (FreeGroup.mk u)
  rw [toWord_mk, hr.reduce_eq] at hy
  have ha : N ≤ (a ++ c).length := by
    rw [norm, hx] at hl
    rw [hy] at hl
    simp only [List.length_append, invRev_length] at hl ⊢
    omega
  have hac : IsReduced ((a ++ c) ++ v) := by
    by_cases hc : c = []
    · subst c
      rw [List.append_nil] at hy
      rw [hy] at hu hl
      simp only [norm, hx, List.length_append, invRev_length] at hl
      by_cases hb : b = []
      · subst b
        simp only [invRev, List.reverse_nil, List.map_nil] at hu
        simp only [List.append_nil] at hx ⊢
        have : a = [] := List.length_eq_zero_iff.mp (by omega)
        simpa [this] using hu
      · have : a = [] := List.length_eq_zero_iff.mp (by omega)
        simpa [this] using hu.infix (L₁ := v) ⟨invRev b, [], by simp⟩
    · have ht : IsReduced (a ++ c) := hz ▸ isReduced_toWord (x := x * FreeGroup.mk u)
      rw [hy, List.append_assoc] at hu
      exact ht.append_overlap (hu.infix ⟨invRev b, [], by simp⟩) hc
  have he : x * FreeGroup.mk u = FreeGroup.mk (a ++ c) := by rw [← hz, mk_toWord]
  change C (x * FreeGroup.mk (u ++ v)) ↔ C (x * FreeGroup.mk u)
  rw [← mul_mk, ← mul_assoc, he, mul_mk]
  exact h _ _ ha hac

/-- Let `C` have depth `N`. Let `w` be a word that is mixed for `C`, taken at the elements that
words represent, and for `N`, and let no word `w ++ [a]` be mixed. Then `w` is reduced, and the
element it represents is the centre of a star of `C` that leaves out the first letter of `invRev w`,
or nothing if `w` is empty. -/
private lemma isStar_of_maximal {C : FreeRank n → Prop} {N : ℕ} (h : HasDepth C N) {w : Word n}
    (hm : IsMixed (fun u => C (FreeGroup.mk u)) N w)
    (he : ∀ a, ¬ IsMixed (fun u => C (FreeGroup.mk u)) N (w ++ [a])) :
    IsReduced w ∧ IsStar C (FreeGroup.mk w) (invRev w).head? := by
  have hlt : w.length < N := by
    obtain ⟨⟨x, _, hx, hx'⟩, ⟨y, _, hy, hy'⟩⟩ := hm
    by_contra! hn
    exact hy' ((h _ _ hn hy).mpr ((h _ _ hn hx).mp hx'))
  let f := fun a : Letter n => ∃ v, N ≤ (w ++ a :: v).length ∧ IsReduced (w ++ a :: v) ∧
    C (FreeGroup.mk (w ++ a :: v))
  have mono (a : Letter n) (v : Word n) (hv : N ≤ (w ++ a :: v).length)
      (hr : IsReduced (w ++ a :: v)) : C (FreeGroup.mk (w ++ a :: v)) ↔ f a := by
    refine ⟨fun hh => ⟨v, hv, hr, hh⟩, ?_⟩
    rintro ⟨x, hx⟩
    by_contra hh
    exact he a ⟨⟨x, by simpa using hx⟩,
      v, by simpa using And.intro hv (And.intro hr hh)⟩
  obtain ⟨⟨_ | ⟨a, x⟩, ha, hx, hx'⟩, ⟨_ | ⟨b, y⟩, hb, hy, hy'⟩⟩ := hm
  all_goals try simp at ha hb; omega
  have hw : IsReduced w := hx.infix ⟨[], a :: x, rfl⟩
  refine ⟨hw, f,
    ⟨a, (isReduced_append_singleton_iff hw a).mp (hx.infix ⟨[], x, by simp⟩), x, ha, hx, hx'⟩,
    ⟨b, (isReduced_append_singleton_iff hw b).mp (hy.infix ⟨[], y, by simp⟩),
      mt (mono b y hb hy).mpr hy'⟩, ?_⟩
  intro d hd
  refine ⟨N, fun z hz he' => ?_⟩
  obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp he'
  have hr : IsReduced (d :: v) := hv ▸ isReduced_toWord (x := z)
  have hr' : IsReduced (w ++ d :: v) := by
    simpa using ((isReduced_append_singleton_iff hw d).mpr hd).append_overlap (L₃ := v) hr (by simp)
  rw [norm, hv] at hz
  have ht := mono d v (by rw [List.length_append]; omega) hr'
  rwa [← mul_mk, ← hv, mk_toWord] at ht

/-- If `C` has depth `N`, then every word `w` that is mixed for `C`, taken at the elements that
words represent, and for `N` has a reduced extension `w ++ z` that represents the centre of a star
of `C` leaving out the first letter of `invRev (w ++ z)`, or nothing if `w ++ z` is empty. -/
private lemma exists_isStar_of_isMixed {C : FreeRank n → Prop} {N : ℕ} (h : HasDepth C N)
    {w : Word n} (hm : IsMixed (fun u => C (FreeGroup.mk u)) N w) :
    ∃ z, IsReduced (w ++ z) ∧ IsStar C (FreeGroup.mk (w ++ z)) (invRev (w ++ z)).head? := by
  obtain ⟨z, hz, he⟩ :=
    exists_maximal_isMixed (C := fun u : Word n => C (FreeGroup.mk u)) (N := N) h w hm
  exact ⟨z, isStar_of_maximal h hz he⟩

/-- If `C` has depth `N` and the empty word is mixed for `C`, taken at the elements that words
represent, and for `N`, then `C` has a star that leaves out nothing, or two stars with different
centres, each leaving out the direction from its centre to the other one. -/
private lemma exists_isStar_or_pair {C : FreeRank n → Prop} {N : ℕ} (h : HasDepth C N)
    (hm : IsMixed (fun u => C (FreeGroup.mk u)) N []) :
    (∃ v, IsStar C v none) ∨ (∃ v w, v ≠ w ∧ IsStar C v (v⁻¹ * w).toWord.head? ∧
      IsStar C w (w⁻¹ * v).toWord.head?) := by
  obtain ⟨z, hz, hs⟩ := exists_isStar_of_isMixed h hm
  rw [List.nil_append] at hz hs
  let v := FreeGroup.mk z
  cases ho : (invRev z).head? with
  | none => exact Or.inl ⟨v, by rwa [ho] at hs⟩
  | some a =>
    rw [ho] at hs
    by_cases he : ∃ b, PureDirection C v a b
    · obtain ⟨b, hb⟩ := he
      obtain ⟨f, ⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, hf⟩ := hs
      simp only [ne_eq, Option.some.injEq] at hi hj
      refine Or.inl ⟨v, (fun d => if d = a then b else f d),
        ⟨i, by simp, by simpa [hi]⟩, ⟨j, by simp, by simpa [hj]⟩, ?_⟩
      intro d _
      by_cases hd : d = a
      · subst d; simpa using hb
      · simpa [hd] using hf d (by simpa)
    · let K := norm v + N
      have witness (b : Prop) : ∃ u : Word n, K ≤ ([a] ++ u).length ∧ IsReduced ([a] ++ u) ∧
          (C (v * FreeGroup.mk ([a] ++ u)) ↔ b) := by
        by_contra hh
        apply he
        refine ⟨¬ b, K, fun x hx ht => ?_⟩
        obtain ⟨u, hu⟩ := List.head?_eq_some_iff.mp ht
        have hr : IsReduced (a :: u) := hu ▸ isReduced_toWord (x := x)
        have hne : ¬(C (v * x) ↔ b) := by
          intro hh'
          exact hh ⟨u, by simpa [norm, hu] using hx, hr, by
            change C (v * FreeGroup.mk (a :: u)) ↔ b
            rwa [← hu, mk_toWord]⟩
        tauto
      obtain ⟨x, hx⟩ := witness True
      obtain ⟨y, hy⟩ := witness False
      have ht : IsMixed (fun u => C (v * FreeGroup.mk u)) K [a] :=
        ⟨⟨x, by simpa using hx⟩, y, by simpa using hy⟩
      obtain ⟨u, hu, hu'⟩ := exists_isStar_of_isMixed (hasDepth_translate h v) ht
      let g := FreeGroup.mk ([a] ++ u)
      have hg : g.toWord = [a] ++ u := by rw [toWord_mk, hu.reduce_eq]
      refine Or.inr ⟨v, v * g, ?_, ?_, ?_⟩
      · intro hv
        have hg' : g = 1 := mul_left_cancel (show v * g = v * 1 by rw [← hv, mul_one])
        simp [hg'] at hg
      · rw [inv_mul_cancel_left, hg]; exact hs
      · rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, toWord_inv, hg]
        obtain ⟨f, h₁, h₂, h₃⟩ := hu'
        exact ⟨f, h₁, h₂, fun d hd => by simpa [PureDirection, mul_assoc, g] using h₃ d hd⟩

/-- The property that the reduced word of `e g` starts with `d` has a star that leaves out nothing,
or two stars with different centres, each leaving out the direction from its centre to the other
one. -/
private lemma exists_isStar_or_pair_image (e : FreeRank n ≃* FreeRank n) (d : Letter n) :
    let C := fun g => (e g).toWord.head? = some d
    (∃ v, IsStar C v none) ∨ (∃ v w, v ≠ w ∧ IsStar C v (v⁻¹ * w).toWord.head? ∧
      IsStar C w (w⁻¹ * v).toWord.head?) := by
  obtain ⟨N, h⟩ := exists_depth e d
  exact exists_isStar_or_pair (C := fun g => (e g).toWord.head? = some d) (N := N) h
    (isMixed_nil e d N)

/-! ### Counting the turns of a property -/

/-- The property `C` is an edge cut: at some vertex `v` every direction is pure for `C`, and there
is a letter `a` such that the value of the direction `a` is the opposite of the value of all the
others. -/
private def IsEdgeCut (C : FreeRank n → Prop) : Prop :=
  ∃ (v : FreeRank n) (a : Letter n),
    (∀ b, PureDirection C v b (b = a)) ∨ (∀ b, PureDirection C v b (b ≠ a))

/-- A turn: a vertex with an ordered pair of letters. -/
private abbrev Turn (n : ℕ) : Type := FreeRank n × Letter n × Letter n

/-- The set `T` is a packet of `C`: it consists of turns `(v, x, y)` with these two properties. In
each of them `x ≠ y`, and the directions `x` and `y` at `v` are pure for `C`, with the values false
and true. For two turns of `T` with different vertices `v` and `v'`, neither letter of the first is
the direction from `v` to `v'`. -/
private structure IsPacket (C : FreeRank n → Prop) (T : Finset (Turn n)) : Prop where
  forces : ∀ t ∈ T, t.2.1 ≠ t.2.2 ∧ PureDirection C t.1 t.2.1 False ∧ PureDirection C t.1 t.2.2 True
  apart : ∀ t ∈ T, ∀ s ∈ T, t.1 ≠ s.1 →
    some t.2.1 ≠ (t.1⁻¹ * s.1).toWord.head? ∧ some t.2.2 ≠ (t.1⁻¹ * s.1).toWord.head?

open Finset in
/-- Let `v` be the centre of a star of `C` that leaves out `o`. There is a finite set `T` of turns
`(v, x, y)` at `v` such that `x` and `y` differ from each other and from `o`, and are pure with the
values false and true. It has at least `2 * n - 2` elements, at least `2 * n - 1` if `o = none`, and
at least `2 * n` if `o = none` and `C` is not an edge cut. -/
private lemma exists_turns_of_isStar {C : FreeRank n → Prop} {v : FreeRank n}
    {o : Option (Letter n)} (h : IsStar C v o) :
    ∃ T : Finset (Turn n), (∀ t ∈ T, t.1 = v ∧ some t.2.1 ≠ o ∧ some t.2.2 ≠ o) ∧
      (∀ t ∈ T, t.2.1 ≠ t.2.2 ∧ PureDirection C t.1 t.2.1 False ∧ PureDirection C t.1 t.2.2 True) ∧
        2 * n ≤ T.card + 2 ∧ (o = none → 2 * n ≤ T.card + 1 ∧ (¬IsEdgeCut C → 2 * n ≤ T.card)) := by
  classical
  obtain ⟨f, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hf⟩ := h
  let U := univ.filter fun d : Letter n => some d ≠ o
  let P := U.filter f
  let Q := U.filter fun d => ¬ f d
  have hp : a ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, ha'⟩
  have hq : b ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb⟩, hb'⟩
  have hc : P.card + Q.card = U.card := card_filter_add_card_filter_not _
  have hc₁ : 1 ≤ P.card := card_pos.mpr ⟨a, hp⟩
  have hc₂ : 1 ≤ Q.card := card_pos.mpr ⟨b, hq⟩
  have hu : U.card + (if o = none then 0 else 1) = 2 * n := by
    cases o with
    | none => simp [U, Letter, Nat.mul_comm]
    | some d =>
      have he : U = univ.erase d := by ext x; simp [U]
      rw [he, card_erase_of_mem (mem_univ _)]
      have hn : 0 < Fintype.card (Letter n) := Fintype.card_pos_iff.mpr ⟨d⟩
      simp [Letter] at hn ⊢
      omega
  refine ⟨({v} : Finset (FreeRank n)) ×ˢ (Q ×ˢ P), ?_, ?_, ?_⟩
  · rintro ⟨x, i, j⟩ ht
    simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and, P, Q, U] at ht
    exact ⟨ht.1, ht.2.1.1, ht.2.2.1⟩
  · rintro ⟨x, i, j⟩ ht
    simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and, P, Q, U] at ht
    obtain ⟨rfl, ⟨hi, hi'⟩, hj, hj'⟩ := ht
    exact ⟨fun (he : i = j) => hi' (he.symm ▸ hj'), by simpa [hi'] using hf i hi,
      by simpa [hj'] using hf j hj⟩
  · rw [card_product, card_product, card_singleton, one_mul]
    have ht : P.card + Q.card ≤ Q.card * P.card + 1 := by
      nlinarith [Nat.mul_le_mul_left (Q.card - 1) hc₁, Nat.sub_add_cancel hc₂]
    constructor
    · split at hu <;> omega
    intro he
    rw [ite_eq_left he] at hu
    refine ⟨by omega, ?_⟩
    intro hns
    have hp₂ : 2 ≤ P.card := by
      by_contra! h₁
      have heP : P = {a} := card_eq_one.mp (show P.card = 1 by omega) |>.elim fun x hx => by
        rw [hx] at hp ⊢; rw [mem_singleton.mp hp]
      apply hns
      refine ⟨v, a, Or.inl fun d => ?_⟩
      have heq : f d ↔ d = a := by
        simpa [P, U, he] using (show d ∈ P ↔ d ∈ ({a} : Finset _) by rw [heP])
      rw [← heq]
      exact hf d (by simp [he])
    have hq₂ : 2 ≤ Q.card := by
      by_contra! h₁
      have heQ : Q = {b} := card_eq_one.mp (show Q.card = 1 by omega) |>.elim fun x hx => by
        rw [hx] at hq ⊢; rw [mem_singleton.mp hq]
      apply hns
      refine ⟨v, b, Or.inr fun d => ?_⟩
      have heq : ¬f d ↔ d = b := by
        simpa [Q, U, he] using (show d ∈ Q ↔ d ∈ ({b} : Finset _) by rw [heQ])
      have heq' : f d ↔ d ≠ b := by tauto
      rw [← heq']
      exact hf d (by simp [he])
    have := Nat.mul_le_mul_left P.card hq₂
    have := Nat.mul_le_mul_left Q.card hp₂
    nlinarith

/-- If `n ≥ 3`, then the property that the reduced word of `e g` starts with `d` has a packet of at
least `2 * n - 1` turns, and this packet has at least `2 * n` turns if the property is not an edge
cut. -/
private lemma exists_isPacket (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n) (d : Letter n) :
    let C := fun g => (e g).toWord.head? = some d
    ∃ T : Finset (Turn n), IsPacket C T ∧ 2 * n ≤ T.card + 1 ∧ (¬IsEdgeCut C → 2 * n ≤ T.card) := by
  let C := fun g => (e g).toWord.head? = some d
  rcases exists_isStar_or_pair_image e d with ⟨v, hv⟩ | ⟨v, w, hne, hv, hw⟩
  · obtain ⟨T, hT, hf, _, hc⟩ := exists_turns_of_isStar hv
    refine ⟨T, ⟨hf, ?_⟩, hc rfl⟩
    intro t ht s hs he
    exact False.elim (he ((hT _ ht).1.trans (hT _ hs).1.symm))
  · obtain ⟨T, hT, hf, hc, _⟩ := exists_turns_of_isStar hv
    obtain ⟨U, hU, hg, hd, _⟩ := exists_turns_of_isStar hw
    have hdis : Disjoint T U := Finset.disjoint_left.mpr fun t ht hu =>
      hne ((hT t ht).1.symm.trans (hU t hu).1)
    have hsum : 2 * n ≤ (T ∪ U).card := by rw [Finset.card_union_of_disjoint hdis]; omega
    refine ⟨T ∪ U, ⟨?_, ?_⟩, by omega, fun _ => hsum⟩
    · intro t ht
      exact (Finset.mem_union.mp ht).elim (hf t) (hg t)
    · intro t ht s hs he
      rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hs with hs | hs
      · exact False.elim (he ((hT _ ht).1.trans (hT _ hs).1.symm))
      · rw [(hT _ ht).1, (hU _ hs).1]; exact (hT _ ht).2
      · rw [(hU _ ht).1, (hT _ hs).1]; exact (hU _ ht).2
      · exact False.elim (he ((hU _ ht).1.trans (hU _ hs).1.symm))

/-- If `n ≥ 3`, then for every automorphism `e` and letter `d` there are a vertex `v` and two
different letters `x` and `y` such that, for all long enough `g`, the reduced word of `e (v * g)`
does not start with `d` if that of `g` starts with `x`, and starts with `d` if that of `g` starts
with `y`. -/
lemma exists_separating_turn (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n) (d : Letter n) :
    ∃ (v : FreeRank n) (x y : Letter n) (N : ℕ), x ≠ y ∧ ∀ g : FreeRank n, N ≤ norm g →
      (g.toWord.head? = some x → (e (v * g)).toWord.head? ≠ some d) ∧
        (g.toWord.head? = some y → (e (v * g)).toWord.head? = some d) := by
  obtain ⟨T, hT, ht, _⟩ := exists_isPacket hn e d
  obtain ⟨t, ht'⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hne, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := hT.forces _ ht'
  exact ⟨t.1, t.2.1, t.2.2, max c c', hne, fun g hg =>
    ⟨fun h => (hc g ((le_max_left ..).trans hg) h).mp,
      fun h => (hc' g ((le_max_right ..).trans hg) h).mpr trivial⟩⟩

/-! ### Crossings of two sequences -/

/-- A sequence of elements of the free group of rank `n`. -/
abbrev ElementSeq (n : ℕ) : Type := ℕ → FreeRank n

/-- The sequence `X` escapes: the word lengths of its terms tend to infinity. -/
def Escapes (X : ElementSeq n) : Prop := ∀ k, ∃ m, ∀ j ≥ m, k ≤ norm (X j)

/-- The sequence `X` points from `v` to `d`: all but finitely many of its terms lie in the direction
`d` from `v`. -/
def PointsTo (X : ElementSeq n) (v : FreeRank n) (d : Letter n) : Prop :=
  ∃ m, ∀ j ≥ m, (v⁻¹ * X j).toWord.head? = some d

/-- The pair `(v, d)` is a crossing of `X` and `Y`: all but finitely many terms of `Y` lie in the
direction `d` from `v`, and only finitely many terms of `X` do. -/
def Crosses (X Y : ElementSeq n) (v : FreeRank n) (d : Letter n) : Prop :=
  PointsTo Y v d ∧ ∃ m, ∀ j ≥ m, (v⁻¹ * X j).toWord.head? ≠ some d

/-- For any two different letters `a` and `b` there are `k` different vertices from which `X` points
to `a` and `Y` points to `b`. -/
def IsWide (X Y : ElementSeq n) (k : ℕ) : Prop :=
  ∀ a b : Letter n, a ≠ b → ∃ f : Fin k → FreeRank n,
    Function.Injective f ∧ ∀ i, PointsTo X (f i) a ∧ PointsTo Y (f i) b

/-- The sequences `X` and `Y` have at most `N` crossings. -/
def CrossingsLE (X Y : ElementSeq n) (N : ℕ) : Prop :=
  ∃ S : Finset (FreeRank n × Letter n), S.card ≤ N ∧ ∀ v d, Crosses X Y v d → (v, d) ∈ S

/-- If a sequence points from `v` to `a` and to `b`, then `a = b`. -/
private lemma PointsTo.unique {X : ElementSeq n} {v : FreeRank n} {a b : Letter n}
    (ha : PointsTo X v a) (hb : PointsTo X v b) : a = b := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨l, hl⟩ := hb
  exact Option.some.inj ((hm _ (le_max_left m l)).symm.trans (hl _ (le_max_right m l)))

/-- If `X` points from `v` to a letter `a` that is not the direction from `v` to `w`, and `w ≠ v`,
then from `w` all but finitely many terms of `X` lie in the direction of `v`. -/
private lemma PointsTo.eventually_direction_eq {X : ElementSeq n} {v w : FreeRank n} {a : Letter n}
    (h : PointsTo X v a) (hne : v ≠ w) (hd : some a ≠ (v⁻¹ * w).toWord.head?) :
    ∃ m, ∀ j ≥ m, (w⁻¹ * X j).toWord.head? = (w⁻¹ * v).toWord.head? := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun j hj => ?_⟩
  have ht := head?_inv_mul (x := v⁻¹ * w) (y := v⁻¹ * X j)
    (by rw [Ne, inv_mul_eq_one]; exact hne) (by rw [hm j hj]; exact hd.symm)
  simpa [mul_assoc] using ht

/-- Let `v ≠ w`, let `X` and `Y` point from `v` to `a` and `b`, and let them point from `w` to two
different letters. Then `a` or `b` is the direction from `v` to `w`. -/
private lemma eq_direction_or_eq_direction {X Y : ElementSeq n} {v w : FreeRank n}
    {a b c d : Letter n} (hx : PointsTo X v a) (hy : PointsTo Y v b) (hx' : PointsTo X w c)
    (hy' : PointsTo Y w d) (hne : v ≠ w) (hcd : c ≠ d) :
    some a = (v⁻¹ * w).toWord.head? ∨ some b = (v⁻¹ * w).toWord.head? := by
  by_contra! hh
  obtain ⟨m, hm⟩ := hx.eventually_direction_eq hne hh.1
  obtain ⟨l, hl⟩ := hy.eventually_direction_eq hne hh.2
  obtain ⟨u, hu⟩ := hx'
  obtain ⟨z, hz⟩ := hy'
  apply hcd
  exact Option.some.inj (((hu _ (le_max_left u m)).symm.trans (hm _ (le_max_right u m))).trans
    ((hl _ (le_max_right z l)).symm.trans (hz _ (le_max_left z l))))

/-- Let `X` escape and point from `p` to `a`, and let the direction `a` at `v` be pure for `C` with
the value `b`. Then `C (v * (p⁻¹ * X j))` holds exactly when `b` does, for all but finitely many
`j`. -/
private lemma eventually_iff_of_pointsTo {X : ElementSeq n} (hX : Escapes X) {p : FreeRank n}
    {a : Letter n} (hx : PointsTo X p a) {C : FreeRank n → Prop} {v : FreeRank n} {b : Prop}
    (hr : PureDirection C v a b) : ∃ m, ∀ j ≥ m, (C (v * (p⁻¹ * X j)) ↔ b) := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨m, hm⟩ := hx
  obtain ⟨l, hl⟩ := hX (norm p + k)
  refine ⟨max m l, fun j hj => hk _ ?_ (hm j ((le_max_left ..).trans hj))⟩
  have h := norm_mul_le p (p⁻¹ * X j)
  rw [mul_inv_cancel_left] at h
  exact Nat.le_of_add_le_add_left ((hl j ((le_max_right ..).trans hj)).trans h)

/-- Let `X` and `Y` escape, let `(v, x, y)` be a turn of a packet of the property that the reduced
word of `e g` starts with `d`, and let `X` and `Y` point from `u` to `x` and `y`. Then
`(e (u * v⁻¹), d)` is a crossing of the images of `X` and `Y` under `e`. -/
private lemma crosses_of_isPacket {X Y : ElementSeq n} (hX : Escapes X) (hY : Escapes Y)
    (e : FreeRank n ≃* FreeRank n) (d : Letter n) {T : Finset (Turn n)}
    (ht : IsPacket (fun g => (e g).toWord.head? = some d) T) {t : Turn n} (h : t ∈ T)
    {u : FreeRank n} (hx : PointsTo X u t.2.1) (hy : PointsTo Y u t.2.2) :
    Crosses (e ∘ X) (e ∘ Y) (e (u * t.1⁻¹)) d := by
  obtain ⟨_, ha, hb⟩ := ht.forces t h
  obtain ⟨m, hm⟩ := eventually_iff_of_pointsTo hX hx ha
  obtain ⟨l, hl⟩ := eventually_iff_of_pointsTo hY hy hb
  refine ⟨⟨l, fun j hj => ?_⟩, m, fun j hj => ?_⟩
  · simpa [mul_assoc] using (hl j hj).mpr trivial
  · simpa [mul_assoc] using (hm j hj).mp

open Finset in
/-- Let `X` and `Y` escape, let `T` be a packet of the property that the reduced word of `e g`
starts with `d`, let any two different letters have `k` different vertices from which `X` points to
the first and `Y` to the second, and let the finite set `S` contain every crossing of the images of
`X` and `Y` under `e`. Then `S` has at least `T.card * k` elements with the letter `d`. -/
private lemma card_mul_le_card_filter {X Y : ElementSeq n} (hX : Escapes X) (hY : Escapes Y)
    (e : FreeRank n ≃* FreeRank n) (d : Letter n) {T : Finset (Turn n)}
    (ht : IsPacket (fun g => (e g).toWord.head? = some d) T) {k : ℕ} (hw : IsWide X Y k)
    (S : Finset (FreeRank n × Letter n)) (hs : ∀ v d, Crosses (e ∘ X) (e ∘ Y) v d → (v, d) ∈ S) :
    T.card * k ≤ (S.filter (fun z => z.2 = d)).card := by
  classical
  have hf (t : ↥T) := hw t.val.2.1 t.val.2.2 (ht.forces _ t.property).1
  choose f hi hp using hf
  let lift := fun z : ↥T × Fin k => (e (f z.1 z.2 * z.1.val.1⁻¹), d)
  have hin : Function.Injective lift := by
    rintro ⟨t, i⟩ ⟨s, j⟩ he
    have he' : f t i * t.val.1⁻¹ = f s j * s.val.1⁻¹ := e.injective (congrArg Prod.fst he)
    obtain ⟨ha, hb⟩ := hp t i
    obtain ⟨hc, hd⟩ := hp s j
    have hv : t.val.1 = s.val.1 := by
      by_contra hn
      have h₁ : f t i ≠ f s j := by
        intro h
        rw [h] at he'
        exact hn (inv_injective (mul_left_cancel he'))
      have h₂ : (f t i)⁻¹ * f s j = t.val.1⁻¹ * s.val.1 := by
        calc
          _ = (f t i)⁻¹ * ((f s j * s.val.1⁻¹) * s.val.1) := by group
          _ = _ := by rw [← he']; group
      have h₃ := eq_direction_or_eq_direction ha hb hc hd h₁ (ht.forces _ s.property).1
      rw [h₂] at h₃
      exact h₃.elim (ht.apart _ t.property _ s.property hn).1
        (ht.apart _ t.property _ s.property hn).2
    rw [hv] at he'
    have hp' := mul_right_cancel he'
    rw [hp'] at ha hb
    have heq : t = s := Subtype.ext (Prod.ext hv (Prod.ext (ha.unique hc) (hb.unique hd)))
    subst s
    exact Prod.ext rfl (hi t hp')
  have hc : (univ : Finset (↥T × Fin k)).card ≤ (S.filter (fun z => z.2 = d)).card := by
    refine card_le_card_of_injOn lift ?_ hin.injOn
    rintro ⟨t, i⟩ _
    exact mem_filter.mpr ⟨hs _ _ (crosses_of_isPacket hX hY e d ht t.property
      (hp t i).1 (hp t i).2), rfl⟩
  simpa using hc

/-- The number `2 * n * (2 * n - 1)` of ordered pairs of different letters. -/
def turnCount (n : ℕ) : ℕ := (2 * n) * (2 * n - 1)

/-- The automorphism `e` is ordinary: for every letter `d`, the property that the reduced word of
`e g` starts with `d` is an edge cut. -/
private def IsOrdinary (e : FreeRank n ≃* FreeRank n) : Prop :=
  ∀ d : Letter n, IsEdgeCut (fun g => (e g).toWord.head? = some d)

open Finset in
/-- Let `n ≥ 3`, let `e` be an automorphism, and let `X` and `Y` escape. If any two different
letters have `k` different vertices from which `X` points to the first and `Y` to the second, and
the images of `X` and `Y` under `e` have at most `N` crossings, then `turnCount n * k ≤ N`, and
`turnCount n * k + k ≤ N` if `e` is not ordinary. -/
private lemma turnCount_mul_le_of_isWide (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n)
    {X Y : ElementSeq n} (hX : Escapes X) (hY : Escapes Y) {k N : ℕ} (hw : IsWide X Y k)
    (hb : CrossingsLE (e ∘ X) (e ∘ Y) N) :
    turnCount n * k ≤ N ∧ (¬IsOrdinary e → turnCount n * k + k ≤ N) := by
  classical
  obtain ⟨S, hS, hs⟩ := hb
  let count := fun d : Letter n => (S.filter fun z => z.2 = d).card
  have ht : (∑ d, count d) ≤ N := by
    have he : S.card = ∑ d, count d := card_eq_sum_card_fiberwise
      (f := Prod.snd) (fun _ _ => mem_univ _)
    exact he ▸ hS
  have h (d : Letter n) : (2 * n - 1) * k ≤ count d ∧
      (¬ IsEdgeCut (fun g => (e g).toWord.head? = some d) → 2 * n * k ≤ count d) := by
    obtain ⟨T, hT, h₁, h₂⟩ := exists_isPacket hn e d
    have he := card_mul_le_card_filter hX hY e d hT hw S hs
    exact ⟨(Nat.mul_le_mul_right k (show 2 * n - 1 ≤ T.card by omega)).trans he,
      fun hns => (Nat.mul_le_mul_right k (h₂ hns)).trans he⟩
  have hh : ∑ _d : Letter n, (2 * n - 1) * k = turnCount n * k := by
    simp [Letter, turnCount, mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  constructor
  · rw [← hh]
    exact (sum_le_sum fun d _ => (h d).1).trans ht
  intro hne
  unfold IsOrdinary at hne
  push Not at hne
  obtain ⟨d, hd⟩ := hne
  let f := fun i : Letter n => if i = d then k else 0
  have hf : ∑ i, f i = k := by
    rw [sum_eq_single d]
    · simp [f]
    · intro i _ hi; simp [f, hi]
    · simp
  have hm : (∑ i, ((2 * n - 1) * k + f i)) ≤ N := by
    refine (sum_le_sum ?_).trans ht
    intro i _
    by_cases h' : i = d
    · subst i
      simp only [f, ite_true]
      have : 2 * n = 2 * n - 1 + 1 := by omega
      have hh' : 2 * n * k = (2 * n - 1) * k + k := by
        rw [← Nat.succ_mul]
        exact congrArg (· * k) this
      rw [← hh']; exact (h d).2 hd
    · simpa [f, h'] using (h i).1
  rwa [sum_add_distrib, hh, hf] at hm

/-- If `X` escapes, so does its image under an automorphism. -/
lemma Escapes.map {X : ElementSeq n} (hX : Escapes X) (e : FreeRank n ≃* FreeRank n) :
    Escapes (e ∘ X) := by
  obtain ⟨B, hB⟩ := exists_norm_le_mul_norm e.symm
  intro k
  obtain ⟨m, hm⟩ := hX (B * k + 1)
  refine ⟨m, fun j hj => ?_⟩
  have he := hB (e (X j))
  rw [MulEquiv.symm_apply_apply] at he
  by_contra! h
  have h' := ((hm j hj).trans he).trans (Nat.mul_le_mul_left B h.le)
  omega

/-! ### Automorphisms that relabel the letters -/

/-- For all long enough `g`, the property `C g` holds exactly when `g` lies in the direction `a`
from `v`. -/
private def IsHalfSpace (C : FreeRank n → Prop) (v : FreeRank n) (a : Letter n) : Prop :=
  ∃ N, ∀ g, N ≤ norm g → (C g ↔ direction v g = some a)

/-- For every edge cut `C` there are a vertex `v` and a letter `a` such that, for all long enough
`g`, `C g` holds exactly when `g` lies in the direction `a` from `v`. -/
private lemma IsEdgeCut.exists_isHalfSpace {C : FreeRank n → Prop} (h : IsEdgeCut C) :
    ∃ v a, IsHalfSpace C v a := by
  classical
  obtain ⟨v, a, h⟩ := h
  have aux (f : Letter n → Prop) (hf : ∀ b, PureDirection C v b (f b)) :
      ∃ N, ∀ g, N ≤ norm g → ∃ b, direction v g = some b ∧ (C g ↔ f b) := by
    unfold PureDirection at hf
    choose m hm using hf
    let K := Finset.univ.sup m
    refine ⟨norm v + K + 1, fun g hg => ?_⟩
    have he := norm_mul_le v (v⁻¹ * g)
    rw [mul_inv_cancel_left] at he
    have hne : v⁻¹ * g ≠ 1 := by intro hh; rw [hh, norm_one] at he; omega
    obtain ⟨b, hb⟩ := exists_head?_eq_some hne
    refine ⟨b, hb, ?_⟩
    have hk : m b ≤ K := Finset.le_sup (f := m) (Finset.mem_univ b)
    simpa using hm b (v⁻¹ * g) (by omega) hb
  rcases h with h | h
  · obtain ⟨N, hN⟩ := aux (· = a) h
    refine ⟨v, a, N, fun g hg => ?_⟩
    obtain ⟨b, hb, he⟩ := hN g hg
    rw [hb, Option.some.injEq, he]
  · obtain ⟨N, hN⟩ := aux (· ≠ a) h
    refine ⟨v * FreeGroup.mk [a], invLetter a, N, fun g hg => ?_⟩
    obtain ⟨b, hb, he⟩ := hN g hg
    rw [direction, mul_inv_rev, mul_assoc, head?_inv_letter_mul_iff, ← direction, hb, ne_eq,
      Option.some.injEq, he]

/-- If `n ≥ 3` and `e` is ordinary, there are a vertex `v` and a permutation `σ` of the letters such
that, for all long enough `g`, the first letter of the reduced word of `e g` is the image under `σ`
of the direction from `v` to `g`. -/
private lemma exists_direction_map (hn : 3 ≤ n) {e : FreeRank n ≃* FreeRank n} (he : IsOrdinary e) :
    ∃ (v : FreeRank n) (σ : Equiv.Perm (Letter n)) (N : ℕ), ∀ g : FreeRank n, N ≤ norm g →
      (e g).toWord.head? = (direction v g).map σ := by
  classical
  choose u a h using fun d => (he d).exists_isHalfSpace
  unfold IsHalfSpace at h
  choose K hK using h
  let d₀ : Letter n := (⟨0, by omega⟩, true)
  let v := u d₀
  let N := Finset.univ.sup K + norm v + 1
  have cover (g : FreeRank n) (hg : N ≤ norm g) (d : Letter n) :
      (e g).toWord.head? = some d ↔ direction (u d) g = some (a d) := by
    have hu := Finset.le_sup (f := K) (Finset.mem_univ d)
    exact hK d g (by unfold N at hg; omega)
  have see (g : FreeRank n) (hg : N ≤ norm g) : ∃ b, direction v g = some b := by
    have hne : v ≠ g := by unfold N at hg; intro heq; rw [← heq] at hg; omega
    exact exists_head?_eq_some (by rw [Ne, inv_mul_eq_one]; exact hne)
  have onto (d : Letter n) : ∃ g : FreeRank n, N ≤ norm g ∧ (e g).toWord.head? = some d := by
    obtain ⟨B, hB⟩ := exists_norm_le_mul_norm e
    obtain ⟨g, hg, hd⟩ := exists_lt_norm_head?_eq d (B * N)
    refine ⟨e.symm g, ?_, by simpa⟩
    have ht := hB (e.symm g)
    rw [e.apply_symm_apply] at ht
    by_contra! hn'
    exact (not_le.mpr hg) (ht.trans (Nat.mul_le_mul_left B hn'.le))
  have hv (d : Letter n) : ∃ b : Letter n, ∀ g : FreeRank n, N ≤ norm g →
      (e g).toWord.head? = some d → direction v g = some b := by
    by_cases h₁ : v = u d
    · exact ⟨a d, fun g hg hd => h₁.symm ▸ (cover g hg d).mp hd⟩
    obtain ⟨b, hb⟩ := exists_head?_eq_some (g := v⁻¹ * u d) (by rw [Ne, inv_mul_eq_one]; exact h₁)
    have hd₀ : d ≠ d₀ := by rintro rfl; exact h₁ rfl
    have hout (g : FreeRank n) (hg : N ≤ norm g) (hne : direction v g ≠ some b) :
        (e g).toWord.head? = some d ↔ direction (u d) v = some (a d) := by
      have hh := head?_inv_mul (x := v⁻¹ * u d) (y := v⁻¹ * g)
        (by rw [Ne, inv_mul_eq_one]; exact h₁) (by rw [hb]; exact hne.symm)
      have hdir : direction (u d) g = direction (u d) v := by simpa [direction, mul_assoc] using hh
      rw [cover g hg, hdir]
    refine ⟨b, fun g hg hd => ?_⟩
    by_contra hne
    have htrue := (hout g hg hne).mp hd
    have ho (c : Letter n) (hc : c ≠ d) : b = a d₀ ↔ c = d₀ := by
      obtain ⟨x, hx, hx'⟩ := onto c
      have hs : direction v x = some b := by
        by_contra hne'
        exact hc (Option.some.inj (hx'.symm.trans ((hout x hx hne').mpr htrue)))
      have ht := cover x hx d₀
      change (e x).toWord.head? = some d₀ ↔ direction v x = some (a d₀) at ht
      rw [hs, hx', Option.some.injEq, Option.some.injEq] at ht
      exact ht.symm
    obtain ⟨c, hc, hc'⟩ := exists_letter_ne_ne hn (some d) (some d₀)
    exact hc' (congrArg some ((ho c (fun h => hc (congrArg some h))).mp
      ((ho d₀ hd₀.symm).mpr rfl)))
  choose f hf using hv
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨x, hx, hb⟩ := exists_lt_norm_head?_eq b (norm v + N)
    have hg : N ≤ norm (v * x) := by
      have ht := norm_mul_le v⁻¹ (v * x)
      rw [inv_mul_cancel_left, norm_inv_eq] at ht
      omega
    have hne : e (v * x) ≠ 1 := by
      rw [Ne, map_eq_one_iff _ e.injective]
      intro hh; rw [hh, norm_one] at hg; unfold N at hg; omega
    obtain ⟨d, hd⟩ := exists_head?_eq_some hne
    have hs := hf d (v * x) hg hd
    rw [direction, inv_mul_cancel_left, hb] at hs
    exact ⟨d, (Option.some.inj hs).symm⟩
  let σ := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp surj)
  refine ⟨v, σ.symm, N, fun g hg => ?_⟩
  have hne : e g ≠ 1 := by
    rw [Ne, map_eq_one_iff _ e.injective]
    intro hh; rw [hh, norm_one] at hg; unfold N at hg; omega
  obtain ⟨d, hd⟩ := exists_head?_eq_some hne
  rw [hf d g hg hd, hd, Option.map_some, show f d = σ d from rfl, σ.symm_apply_apply]

/-- Let `n ≥ 3`, and suppose that for all long enough `g` the first letter of the reduced word of
`e g` is the image under `σ` of the direction from `v` to `g`. Then for every `g` the first letter
of the reduced word of `e (v * g * v⁻¹)` is the image under `σ` of the first letter of that of
`g`. -/
private lemma head?_conj_eq_map (hn : 3 ≤ n) {e : FreeRank n ≃* FreeRank n} {v : FreeRank n}
    {σ : Equiv.Perm (Letter n)} {N : ℕ}
    (ht : ∀ g : FreeRank n, N ≤ norm g → (e g).toWord.head? = (direction v g).map σ)
    (g : FreeRank n) : (e (v * g * v⁻¹)).toWord.head? = g.toWord.head?.map σ := by
  by_cases he : g = 1
  · simp [he]
  let u := e (v * g * v⁻¹)
  have hu : u ≠ 1 := by simp [u, map_eq_one_iff _ e.injective, mul_inv_eq_one, he]
  obtain ⟨a, ha, ha'⟩ := exists_letter_ne_ne hn g⁻¹.toWord.head? (u⁻¹.toWord.head?.map σ.symm)
  obtain ⟨x, hx, hx'⟩ := exists_lt_norm_head?_eq a (norm v + norm (v * g) + N)
  have hl (p : FreeRank n) (h : norm p + N ≤ norm x) : N ≤ norm (p * x) := by
    have := norm_mul_le p⁻¹ (p * x)
    rw [inv_mul_cancel_left, norm_inv_eq] at this
    omega
  have h₁ := ht (v * x) (hl v (by omega))
  rw [direction, inv_mul_cancel_left, hx', Option.map_some] at h₁
  have h₂ := ht (v * g * x) (hl (v * g) (by omega))
  rw [mul_assoc, direction, inv_mul_cancel_left] at h₂
  have h₃ : (g * x).toWord.head? = g.toWord.head? := by
    simpa only [inv_inv] using head?_inv_mul (x := g⁻¹) (y := x)
      (inv_ne_one.mpr he) (by rw [hx']; exact ha.symm)
  have h₄ : u⁻¹.toWord.head? ≠ (e (v * x)).toWord.head? := by
    intro h
    apply ha'
    rw [h, h₁, Option.map_some, σ.symm_apply_apply]
  have h₅ := head?_inv_mul (inv_ne_one.mpr hu) h₄
  rw [inv_inv,
    show u * e (v * x) = e (v * (g * x)) by unfold u; rw [← map_mul]; congr 1; group] at h₅
  rw [h₃] at h₂
  exact h₅.symm.trans h₂

/-- If the first letter of the reduced word of `f g` is, for every `g`, the image under `σ` of the
first letter of that of `g`, then the automorphism `f` maps every letter `a` to the letter `σ a`. -/
private lemma map_letter_eq (f : FreeRank n ≃* FreeRank n) (σ : Equiv.Perm (Letter n))
    (ht : ∀ g, (f g).toWord.head? = g.toWord.head?.map σ) (a : Letter n) :
    f (FreeGroup.mk [a]) = FreeGroup.mk [σ a] := by
  let u := f (FreeGroup.mk [a])
  have hhead : u.toWord.head? = some (σ a) := by rw [ht]; rfl
  obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hhead
  have hlen : norm u ≤ 1 := by
    by_contra! hn
    let z := FreeGroup.mk [σ a]
    have he := head?_mul_of_norm_lt (g := u⁻¹) (h := z) (by rw [norm_inv_eq]; exact hn)
    let y := f.symm z
    have hy : f y = z := f.apply_symm_apply _
    have hh : y.toWord.head? = some a := by
      have h : y.toWord.head?.map σ = some (σ a) := by rw [← ht, hy]; rfl
      apply Option.map_injective σ.injective
      exact h
    have hj : (f ((FreeGroup.mk [a])⁻¹ * y)).toWord.head? = some (σ (invLetter a)) := by
      rw [map_mul, map_inv, hy, he, show u⁻¹ = f (FreeGroup.mk [a])⁻¹ by rw [map_inv], ht]
      rfl
    rw [ht] at hj
    have hk : ((FreeGroup.mk [a])⁻¹ * y).toWord.head? = some (invLetter a) := by
      apply Option.map_injective σ.injective
      exact hj
    exact (head?_inv_letter_mul_iff _ _).mp hk hh
  rw [norm, hw, List.length_cons] at hlen
  have he : w = [] := List.length_eq_zero_iff.mp (by omega)
  subst w
  exact toWord_injective hw

/-- The automorphism `e` is a relabelling: there are a vertex `v` and a permutation `σ` of the
letters such that `e (v * a * v⁻¹) = σ a` for every letter `a` and, for all long enough `g`, the
first letter of the reduced word of `e g` is the image under `σ` of the direction from `v` to
`g`. -/
def IsRelabelling (e : FreeRank n ≃* FreeRank n) : Prop :=
  ∃ (v : FreeRank n) (σ : Equiv.Perm (Letter n)) (N : ℕ),
    (∀ a, e (v * FreeGroup.mk [a] * v⁻¹) = FreeGroup.mk [σ a]) ∧
      ∀ g : FreeRank n, N ≤ norm g → (e g).toWord.head? = (direction v g).map σ

/-- If `n ≥ 3`, every ordinary automorphism is a relabelling. -/
private lemma IsOrdinary.isRelabelling (hn : 3 ≤ n) {e : FreeRank n ≃* FreeRank n}
    (he : IsOrdinary e) : IsRelabelling e := by
  obtain ⟨v, σ, N, ht⟩ := exists_direction_map hn he
  exact ⟨v, σ, N, map_letter_eq ((MulAut.conj v).trans e) σ (head?_conj_eq_map hn ht), ht⟩

/-- Let `n ≥ 3`, let `e` be an automorphism, and let `X` and `Y` escape. If any two different
letters have `k` different vertices from which `X` points to the first and `Y` to the second, and
the images of `X` and `Y` under `e` have at most `N` crossings, then `turnCount n * k ≤ N`, and
`turnCount n * k + k ≤ N` if `e` is not a relabelling. -/
lemma turnCount_mul_le (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n) {X Y : ElementSeq n}
    (hX : Escapes X) (hY : Escapes Y) {k N : ℕ} (hw : IsWide X Y k)
    (hb : CrossingsLE (e ∘ X) (e ∘ Y) N) :
    turnCount n * k ≤ N ∧ (¬IsRelabelling e → turnCount n * k + k ≤ N) :=
  have h := turnCount_mul_le_of_isWide hn e hX hY hw hb
  ⟨h.1, fun he => h.2 fun ho => he (ho.isRelabelling hn)⟩

end MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
