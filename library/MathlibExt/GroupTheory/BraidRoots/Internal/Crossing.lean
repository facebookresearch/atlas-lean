/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Order
public import MathlibExt.GroupTheory.Permutation.Separation
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Iterate

/-!
# Crossing pairs in a free group

Two pairs cross if they separate each other in the cyclic order. Only finitely many translates of
a pair cross a given pair (`finite_crossing`), and an increasing automorphism that fixes `w` fixes
each `g` for which the pair `{1, w}` crosses its translate `{g, g w}` (`fixes_crossing`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup

/-- The word of `a` begins with `u`. -/
def pre {n : ℕ} (u : List (Ltr n)) (a : Fr n) : Prop := u <+: a.toWord

/-- The lexicographic order compares first entries first. -/
theorem cons_le_cons_iff' {α : Type*} [LinearOrder α] {a b : α} {l m : List α} :
    a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [← not_lt, List.cons_lt_cons_iff, ← not_lt]
  constructor
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', not_lt.mpr (h.2 h'.symm)⟩
  · rintro (h | ⟨rfl, h⟩) (h' | ⟨h', h''⟩)
    · exact lt_asymm h h'
    · exact absurd h (h' ▸ lt_irrefl _)
    · exact lt_irrefl _ h'
    · exact h h''

private theorem key_convex {n : ℕ} {β : ℕ} (hβ : β < 2 * n + 1) (u a b c : List (Ltr n))
    (h₁ : key β (u ++ a) ≤ key β b) (h₂ : key β b ≤ key β (u ++ c)) : u <+: b := by
  induction u generalizing β b with
  | nil => exact List.nil_prefix
  | cons x u ih =>
    obtain ⟨t, ht⟩ := key_head β b
    simp only [List.cons_append, key] at h₁ h₂
    have e : rk n β (hd b) = rk n β (cd x) := by
      rw [ht, cons_le_cons_iff'] at h₁ h₂
      rcases h₁ with h | h <;> rcases h₂ with h' | h' <;> omega
    have e' := rk_inj hβ (hd_lt b) (cd_lt x) e
    cases b with
    | nil => have := cd_pos x; simp [hd] at e'; omega
    | cons y b =>
      have : y = x := cd_inj e'
      subst this
      simp only [key, cons_le_cons_iff', lt_irrefl, true_and, false_or] at h₁ h₂
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (cd_lt _) b h₁ h₂⟩

/-- The elements that begin with a given word form an interval. -/
theorem pre_convex {n : ℕ} {u : List (Ltr n)} {a b c : Fr n} (ha : pre u a) (hc : pre u c)
    (h₁ : a ≤ b) (h₂ : b ≤ c) : pre u b := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hc
  have h₁' : key 0 a.toWord ≤ key 0 b.toWord := h₁
  have h₂' : key 0 b.toWord ≤ key 0 c.toWord := h₂
  rw [← hs] at h₁'
  rw [← ht] at h₂'
  exact key_convex (by omega) u s b.toWord t h₁' h₂'

/-- Two elements in a cone lie on the same side of an element outside it. -/
theorem pre_side {n : ℕ} {u : List (Ltr n)} {a b s : Fr n} (ha : pre u a) (hb : pre u b)
    (hs : ¬ pre u s) : a < s ↔ b < s := by
  constructor
  · intro h
    by_contra h'
    exact hs (pre_convex ha hb h.le (not_lt.mp h'))
  · intro h
    by_contra h'
    exact hs (pre_convex hb ha h.le (not_lt.mp h'))

/-- Elements with a common prefix lie on the same side of an element without it. -/
theorem pre_side' {n : ℕ} {u : List (Ltr n)} {a b s : Fr n} (ha : pre u a) (hb : pre u b)
    (hs : ¬ pre u s) : s < a ↔ s < b := by
  constructor
  · intro h
    by_contra h'
    exact hs (pre_convex hb ha (not_lt.mp h') h.le)
  · intro h
    by_contra h'
    exact hs (pre_convex ha hb (not_lt.mp h') h.le)

private theorem mul_el_word {n : ℕ} (h : Fr n) (c : Ltr n) :
    (h * el c).toWord = h.toWord ++ [c] ∨ h.toWord = (h * el c).toWord ++ [bar c] := by
  have e := toWord_mul_mk_eq c.1 c.2 h
  have e' : (h * el c).toWord = if h.toWord.getLast? = some (c.1, !c.2) then h.toWord.dropLast
      else h.toWord ++ [c] := by rw [← List.concat_eq_append]; exact e
  split_ifs at e' with hl
  · right
    rw [e']
    obtain ⟨l, hl'⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hl']
    simp [bar]
  · exact Or.inl e'

private theorem step_side {n : ℕ} {h s : Fr n} {c : Ltr n} (h₁ : ¬ pre h.toWord s)
    (h₂ : ¬ pre (h * el c).toWord s) : h < s ↔ h * el c < s := by
  rcases mul_el_word h c with e | e
  · exact pre_side (u := h.toWord) (List.prefix_refl _)
      (by rw [pre, e]; exact List.prefix_append _ _)
      h₁
  · exact pre_side (u := (h * el c).toWord) (by rw [pre, e]; exact List.prefix_append _ _)
      (List.prefix_refl _) h₂

/-- The pairs `{a, b}` and `{c, d}` cross in the cyclic order. -/
abbrev crosses {α : Type*} [LinearOrder α] (a b c d : α) : Prop :=
  MetaMathlibExt.circularSeparates a b c d

/-- In the circular order induced by a linear order, crossing separates the two pairs in one of
these two orientations, both read from `a`. -/
theorem crosses_iff_sbtw {α : Type*} [LinearOrder α] {a b c d : α} :
    crosses a b c d ↔ (sbtw a c b ∧ sbtw a b d) ∨ (sbtw a d b ∧ sbtw a b c) :=
  or_congr (and_congr_right fun _ => sbtw_cyclic) (and_congr_right fun _ => sbtw_cyclic)

/-- Crossing is unchanged by multiplication on the left. -/
theorem crosses_mul {n : ℕ} (g : Fr n) {a b c d : Fr n} :
    crosses (g * a) (g * b) (g * c) (g * d) ↔ crosses a b c d := by
  simp only [crosses_iff_sbtw, cyc_mul_iff]

/-- Three elements in cyclic order are pairwise different. -/
theorem cyc_ne {α : Type*} [LinearOrder α] {a b c : α} (h : sbtw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact sbtw_irrefl_left h
  · exact sbtw_irrefl_right h
  · exact sbtw_irrefl_left_right h

/-- The elements of the prefixes of the word of `s`. -/
private def stem {n : ℕ} (s : Fr n) : Set (Fr n) := {v | pre v.toWord s}

private theorem stem_finite {n : ℕ} (s : Fr n) : (stem s).Finite := by
  have : stem s ⊆ (fun l => FreeGroup.mk l) '' {l | l ∈ s.toWord.inits} := by
    intro v hv
    exact ⟨v.toWord, (List.mem_inits _ _).mpr hv, mk_toWord⟩
  exact ((List.finite_toSet s.toWord.inits).image _).subset this

/-- If the walk from `g` along `l` avoids all prefixes of `s`, its endpoints lie on the same side
of `s`. -/
private theorem walk_side {n : ℕ} (s g : Fr n) (l : List (Ltr n))
    (h : ∀ k ≤ l.length, g * FreeGroup.mk (l.take k) ∉ stem s) :
    g < s ↔ g * FreeGroup.mk l < s := by
  induction l using List.reverseRecOn with
  | nil => rw [← FreeGroup.one_eq_mk, mul_one]
  | append_singleton l c ih =>
    have ih' := ih (fun k hk => by
      have := h k (by simp; omega)
      rwa [List.take_append_of_le_length hk] at this)
    rw [ih']
    have e : g * FreeGroup.mk (l ++ [c]) = g * FreeGroup.mk l * el c := by
      rw [el, mul_assoc, FreeGroup.mul_mk]
    rw [e]
    apply step_side
    · have := h l.length (by simp)
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at this
    · have := h (l ++ [c]).length le_rfl
      rwa [List.take_length, e] at this

/-- Only finitely many translates of `{1, t}` cross `{1, s}`. -/
theorem finite_crossing {n : ℕ} (s t : Fr n) : {g : Fr n | crosses 1 s g (g * t)}.Finite := by
  have hf : ((fun p : Fr n × List (Ltr n) => p.1 * (FreeGroup.mk p.2)⁻¹) ''
      (stem s ×ˢ {l | l ∈ t.toWord.inits})).Finite :=
    ((stem_finite s).prod (List.finite_toSet _)).image _
  refine hf.subset ?_
  intro g hg
  by_contra hn
  have hall : ∀ k ≤ t.toWord.length, g * FreeGroup.mk (t.toWord.take k) ∉ stem s := by
    intro k _ hk
    apply hn
    refine ⟨(g * FreeGroup.mk (t.toWord.take k), t.toWord.take k), ⟨hk, ?_⟩,
      mul_inv_cancel_right _ _⟩
    exact (List.mem_inits _ _).mpr (List.take_prefix _ _)
  have hs := walk_side s g t.toWord hall
  rw [mk_toWord] at hs
  rcases crosses_iff_sbtw.mp hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have n₁ := cyc_ne h₁
    have n₂ := cyc_ne h₂
    rw [cyc_one n₁.1.symm] at h₁
    rw [cyc_one n₂.1.symm] at h₂
    exact absurd (hs.mp h₁) (not_lt.mpr h₂.le)
  · have n₁ := cyc_ne h₁
    have n₂ := cyc_ne h₂
    rw [cyc_one n₁.1.symm] at h₁
    rw [cyc_one n₂.1.symm] at h₂
    exact absurd (hs.mpr h₁) (not_lt.mpr h₂.le)

private theorem cyc_iff {n : ℕ} {f : Fr n ≃* Fr n} (hf : StrictMono f) {a b c : Fr n} :
    sbtw (f a) (f b) (f c) ↔ sbtw a b c := by
  simp only [sbtw_iff, hf.lt_iff_lt]

private theorem crosses_iff {n : ℕ} {f : Fr n ≃* Fr n} (hf : StrictMono f) {a b c d : Fr n} :
    crosses (f a) (f b) (f c) (f d) ↔ crosses a b c d := by
  simp only [crosses_iff_sbtw, cyc_iff hf]

/-- A strictly increasing self-map of a linear order fixes every finite forward-invariant set
pointwise. -/
private theorem fixed_of_finite {α : Type*} [LinearOrder α] {f : α → α} (hf : StrictMono f)
    {X : Set α}
    (hX : X.Finite) (h : ∀ a ∈ X, f a ∈ X) : ∀ a ∈ X, f a = a := by
  intro a ha
  have hit : ∀ k : ℕ, f^[k] a ∈ X := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  rcases lt_trichotomy (f a) a with hlt | he | hlt
  · exfalso
    have hs : StrictAnti (fun k : ℕ => f^[k] a) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      rw [Function.iterate_succ_apply]
      exact hf.iterate k hlt
    exact Set.infinite_range_of_injective hs.injective
      (hX.subset (by rintro _ ⟨k, rfl⟩; exact hit k))
  · exact he
  · exfalso
    have hs : StrictMono (fun k : ℕ => f^[k] a) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [Function.iterate_succ_apply]
      exact hf.iterate k hlt
    exact Set.infinite_range_of_injective hs.injective
      (hX.subset (by rintro _ ⟨k, rfl⟩; exact hit k))

/-- An increasing automorphism fixing `w` fixes `g` if `{1, w}` crosses its translate by `g`. -/
theorem fixes_crossing {n : ℕ} {f : Fr n ≃* Fr n} (hf : StrictMono f) {w g : Fr n} (hw : f w = w)
    (h : crosses 1 w g (g * w)) : f g = g := by
  refine fixed_of_finite hf (finite_crossing w w) ?_ g h
  intro a ha
  have := (crosses_iff hf).mpr ha
  simpa [hw] using this

/-- A positive power of an increasing automorphism has no new fixed points. -/
theorem fixed_of_pow {n : ℕ} {f : Fr n ≃* Fr n} (hf : StrictMono f) {k : ℕ} (hk : 0 < k) {a : Fr n}
    (h : f^[k] a = a) : f a = a := by
  apply (Function.Commute.id_right.iterate_pos_eq_iff_map_eq hf.monotone strictMono_id hk).mp
  simpa using h

/-- If `w = u * v` with `u, v ≠ 1` and `hc w` strictly between `hc u⁻¹` and `hc v`, then `{1, w}`
crosses `{u, u * w}`. -/
theorem local_crossing {n : ℕ} {w u v : Fr n} (hw : w = u * v) (hu : u ≠ 1) (hv : v ≠ 1)
    (h : (hc u⁻¹ < hc w ∧ hc w < hc v) ∨ (hc v < hc w ∧ hc w < hc u⁻¹)) :
    crosses 1 w u (u * w) := by
  rw [← crosses_mul u⁻¹, crosses_iff_sbtw]
  have e₁ : u⁻¹ * w = v := by rw [hw, inv_mul_cancel_left]
  rw [mul_one, inv_mul_cancel, inv_mul_cancel_left, e₁]
  have hp : 0 < hc u⁻¹ := by
    have : hc u⁻¹ ≠ 0 := by rw [Ne, hc_eq_zero]; simpa using hu
    omega
  have hq : 0 < hc v := by
    have : hc v ≠ 0 := by rwa [Ne, hc_eq_zero]
    omega
  have h1 : hc (1 : Fr n) = 0 := hc_one
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · right
    exact ⟨Or.inl ⟨lt_of_hc_lt h₁, lt_of_hc_lt h₂⟩, Or.inr (Or.inr ⟨lt_of_hc_lt (by omega),
      lt_of_hc_lt (by omega)⟩)⟩
  · left
    exact ⟨Or.inr (Or.inl ⟨lt_of_hc_lt (by omega), lt_of_hc_lt (by omega)⟩),
      Or.inr (Or.inl ⟨lt_of_hc_lt h₁, lt_of_hc_lt h₂⟩)⟩

end MathlibExt.GroupTheory.BraidRoots.Internal
