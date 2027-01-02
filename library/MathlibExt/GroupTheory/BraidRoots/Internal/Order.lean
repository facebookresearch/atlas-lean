/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Words
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Circular
public import Mathlib.Data.Fintype.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Order

/-!
# The planar order on a free group

Elements of the free group `Fr n` are compared by the way their words turn at the vertices of the
Cayley tree. The module defines this linear order and shows that left multiplication preserves
its induced strict circular order `sbtw`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup
open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted (Letter FreeRank)

/-- Letters of the free group on `n` generators: a generator and a sign. -/
abbrev Ltr (n : ℕ) := Letter n

/-- The free group on `n` generators. -/
abbrev Fr (n : ℕ) := FreeRank n

/-- Inverting a letter twice gives it back. -/
@[simp] theorem bar_bar {n : ℕ} (c : Ltr n) : bar (bar c) = c := by simp [bar]

private theorem bar_ne {n : ℕ} (c : Ltr n) : bar c ≠ c := by
  intro h
  have := congrArg Prod.snd h
  simp [bar] at this

/-- The place of a letter among the directions at a vertex; the place `0` is the base leaf. -/
def cd {n : ℕ} (c : Ltr n) : ℕ := 2 * c.1.val + (if c.2 then 1 else 2)

/-- Codes of letters are positive. -/
theorem cd_pos {n : ℕ} (c : Ltr n) : 0 < cd c := by unfold cd; split_ifs <;> omega

/-- Codes of letters are bounded. -/
theorem cd_lt {n : ℕ} (c : Ltr n) : cd c < 2 * n + 1 := by
  have := c.1.isLt
  unfold cd; split_ifs <;> omega

/-- Different letters have different codes. -/
theorem cd_inj {n : ℕ} {c d : Ltr n} (h : cd c = cd d) : c = d := by
  obtain ⟨i, b⟩ := c
  obtain ⟨j, e⟩ := d
  unfold cd at h
  have hij : i = j := by
    apply Fin.ext
    cases b <;> cases e <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> omega
  subst hij
  cases b <;> cases e <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
    first | rfl | omega

/-- The place of `d` counted from the direction `β`. -/
def rk (n β d : ℕ) : ℕ := if β ≤ d then d - β else d + (2 * n + 1) - β

/-- The place of the first letter of a word, `0` for the empty word. -/
def hd {n : ℕ} : List (Ltr n) → ℕ
  | [] => 0
  | c :: _ => cd c

/-- The list of places read along a word, with the base leaf at the end. -/
def key {n : ℕ} : ℕ → List (Ltr n) → List ℕ
  | β, [] => [rk n β 0]
  | β, c :: l => rk n β (cd c) :: key (cd (bar c)) l

/-- The direction pointing back after a word, `β` for the empty word. -/
def bk {n : ℕ} : ℕ → List (Ltr n) → ℕ
  | β, [] => β
  | _, c :: l => bk (cd (bar c)) l

/-- The code of the first letter of a word is bounded. -/
theorem hd_lt {n : ℕ} (l : List (Ltr n)) : hd l < 2 * n + 1 := by
  cases l with
  | nil => simp [hd]
  | cons c l => exact cd_lt c

/-- For `β, d, e < 2 * n + 1`, equal ranks of `d` and `e` from `β` imply `d = e`. -/
theorem rk_inj {n β d e : ℕ} (hβ : β < 2 * n + 1) (hd : d < 2 * n + 1) (he : e < 2 * n + 1)
    (h : rk n β d = rk n β e) : d = e := by
  unfold rk at h; split_ifs at h <;> omega

/-- If `β < 2 * n + 1`, the code of the way back is also below `2 * n + 1`. -/
theorem bk_lt {n : ℕ} {β : ℕ} (hβ : β < 2 * n + 1) (l : List (Ltr n)) : bk β l < 2 * n + 1 := by
  induction l generalizing β with
  | nil => exact hβ
  | cons c l ih => exact ih (cd_lt _)

/-- A key starts with the rank of the head code, using `0` for the empty word. -/
theorem key_head {n : ℕ} (β : ℕ) (l : List (Ltr n)) : ∃ t, key β l = rk n β (hd l) :: t := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons c l => exact ⟨_, rfl⟩

/-- Keys of words with a common prefix are compared after it. -/
theorem key_append_lt {n : ℕ} (β : ℕ) (m u v : List (Ltr n)) :
    key β (m ++ u) < key β (m ++ v) ↔ key (bk β m) u < key (bk β m) v := by
  induction m generalizing β with
  | nil => rfl
  | cons c m ih =>
    simp only [List.cons_append, key, bk, List.cons_lt_cons_iff, lt_irrefl, true_and, false_or]
    exact ih _

private theorem key_lt_of_hd {n : ℕ} {β : ℕ} (hβ : β < 2 * n + 1) {u v : List (Ltr n)}
    (h : hd u ≠ hd v) :
    key β u < key β v ↔ rk n β (hd u) < rk n β (hd v) := by
  obtain ⟨s, hs⟩ := key_head β u
  obtain ⟨t, ht⟩ := key_head β v
  rw [hs, ht, List.cons_lt_cons_iff]
  constructor
  · rintro (h' | ⟨h', _⟩)
    · exact h'
    · exact (h (rk_inj hβ (hd_lt _) (hd_lt _) h')).elim
  · exact Or.inl

/-- At a fixed `β < 2 * n + 1`, the key determines the word. -/
private theorem key_inj {n : ℕ} {β : ℕ} (hβ : β < 2 * n + 1) {u v : List (Ltr n)}
    (h : key β u = key β v) : u = v := by
  induction u generalizing β v with
  | nil =>
    cases v with
    | nil => rfl
    | cons d v =>
      simp only [key, List.cons.injEq] at h
      have := rk_inj hβ (by omega) (cd_lt d) h.1
      have := cd_pos d
      omega
  | cons c u ih =>
    cases v with
    | nil =>
      simp only [key, List.cons.injEq] at h
      have := rk_inj hβ (cd_lt c) (by omega) h.1
      have := cd_pos c
      omega
    | cons d v =>
      simp only [key, List.cons.injEq] at h
      have h₁ := cd_inj (rk_inj hβ (cd_lt c) (cd_lt d) h.1)
      subst h₁
      rw [ih (cd_lt _) h.2]

/-- The planar order: elements are compared at the place where their words part. -/
noncomputable instance frOrder (n : ℕ) : LinearOrder (Fr n) :=
  LinearOrder.lift' (fun a => key 0 a.toWord)
    (by intro u v h; exact toWord_injective (key_inj (by omega) h))

/-- The order of the free group compares keys. -/
theorem lt_def {n : ℕ} (a b : Fr n) : a < b ↔ key 0 a.toWord < key 0 b.toWord := Iff.rfl

/-- The element of a single letter. -/
abbrev el {n : ℕ} (c : Ltr n) : Fr n := FreeGroup.mk [c]

/-- The inverse of a letter is the inverse letter. -/
theorem el_inv {n : ℕ} (c : Ltr n) : (el c)⁻¹ = el (bar c) := by
  simp [el, FreeGroup.inv_mk, FreeGroup.invRev, bar]

/-- Multiplying by a letter puts it in front of the word. -/
theorem el_mul_mk {n : ℕ} (c : Ltr n) (l : List (Ltr n)) :
    el c * FreeGroup.mk l = FreeGroup.mk (c :: l) := by
  simp [el, FreeGroup.mul_mk]

/-- The code of the first letter of an element. -/
def hc {n : ℕ} (a : Fr n) : ℕ := hd a.toWord

/-- A letter can be put in front of a reduced word unless it cancels. -/
theorem red_cons {n : ℕ} {c : Ltr n} {l : List (Ltr n)} (hl : IsReduced l)
    (h : hd l ≠ cd (bar c)) : IsReduced (c :: l) := by
  cases l with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons d l =>
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨fun h1 => ?_, hl⟩
    by_contra h2
    apply h
    change cd d = _
    congr 1
    refine Prod.ext h1.symm ?_
    simp only [bar]
    cases h3 : c.2 <;> cases h4 : d.2 <;> simp_all

/-- A reduced nonempty word has reduced tail whose head cannot cancel the first letter. -/
theorem red_cons_ne {n : ℕ} {c : Ltr n} {l : List (Ltr n)} (h : IsReduced (c :: l)) :
    IsReduced l ∧ hd l ≠ cd (bar c) := by
  cases l with
  | nil => exact ⟨FreeGroup.IsReduced.nil, by have := cd_pos (bar c); simp only [hd]; omega⟩
  | cons d l =>
    rw [FreeGroup.isReduced_cons_cons] at h
    refine ⟨h.2, fun h' => ?_⟩
    have h'' : d = bar c := cd_inj h'
    subst h''
    have := h.1 rfl
    simp [bar] at this

/-- A reduced word is the word of its element. -/
theorem toWord_mk_red {n : ℕ} {l : List (Ltr n)} (h : IsReduced l) :
    (FreeGroup.mk l).toWord = l := by rw [toWord_mk, h.reduce_eq]

/-- Splitting off the first letter. -/
theorem word_cases {n : ℕ} (a : Fr n) : a = 1 ∨ ∃ (c : Ltr n) (b : Fr n),
    a = el c * b ∧ a.toWord = c :: b.toWord ∧ hc b ≠ cd (bar c) := by
  rcases h : a.toWord with _ | ⟨c, l⟩
  · exact Or.inl (toWord_eq_nil_iff.mp h)
  · right
    have hr : IsReduced (c :: l) := h ▸ isReduced_toWord
    have hl := red_cons_ne hr
    refine ⟨c, FreeGroup.mk l, ?_, ?_, ?_⟩
    · rw [el_mul_mk, ← h, mk_toWord]
    · rw [toWord_mk_red hl.1]
    · rw [hc, toWord_mk_red hl.1]; exact hl.2

/-- Without cancellation a letter is put in front of the reduced word. -/
theorem toWord_el_mul {n : ℕ} {c : Ltr n} {b : Fr n} (h : hc b ≠ cd (bar c)) :
    (el c * b).toWord = c :: b.toWord := by
  obtain ⟨i, e⟩ := c
  rw [el, FreeGroup.toWord_mk_mul_eq, ite_eq_right]
  intro he
  apply h
  rw [hc]
  cases hw : b.toWord with
  | nil => simp [hw] at he
  | cons d ds =>
    rw [hw, List.head?_cons, Option.some.injEq] at he
    rw [he]; rfl

/-- The trivial element has head code zero. -/
theorem hc_one {n : ℕ} : hc (1 : Fr n) = 0 := by simp [hc, hd]

/-- Without cancellation the first letter is the new one. -/
theorem hc_el_mul {n : ℕ} {c : Ltr n} {b : Fr n} (h : hc b ≠ cd (bar c)) :
    hc (el c * b) = cd c := by rw [hc, toWord_el_mul h]; rfl

private theorem hc_lt {n : ℕ} (a : Fr n) : hc a < 2 * n + 1 := hd_lt _

/-- Only the trivial element has head code zero. -/
theorem hc_eq_zero {n : ℕ} {a : Fr n} : hc a = 0 ↔ a = 1 := by
  rcases word_cases a with rfl | ⟨c, b, rfl, hw, hb⟩
  · simp [hc_one]
  · have := cd_pos c
    constructor
    · intro h; rw [hc_el_mul hb] at h; omega
    · intro h; rw [h, hc_one]

/-- Elements with different first letters are ordered by these letters. -/
theorem lt_of_hc {n : ℕ} {a b : Fr n} (h : hc a ≠ hc b) : a < b ↔ hc a < hc b := by
  rw [lt_def, key_lt_of_hd (by omega) h]
  simp [rk, hc]

/-- A smaller first letter makes an element smaller. -/
theorem lt_of_hc_lt {n : ℕ} {a b : Fr n} (h : hc a < hc b) : a < b := (lt_of_hc h.ne).mpr h

/-- The trivial element is the least one. -/
theorem one_le' {n : ℕ} (a : Fr n) : 1 ≤ a := by
  by_cases h : a = 1
  · rw [h]
  · apply le_of_lt
    apply lt_of_hc_lt
    rw [hc_one]
    have := mt hc_eq_zero.mp h
    omega

/-- When prepending `c` cancels on neither side, compare the tails from direction `cd (bar c)`. -/
theorem el_mul_lt {n : ℕ} {c : Ltr n} {a b : Fr n} (ha : hc a ≠ cd (bar c))
    (hb : hc b ≠ cd (bar c)) :
    el c * a < el c * b ↔ key (cd (bar c)) a.toWord < key (cd (bar c)) b.toWord := by
  rw [lt_def, toWord_el_mul ha, toWord_el_mul hb]
  simp [key]

/-- For `β < 2 * n + 1` distinct from both head codes, comparison from `β` puts codes above `β`
first and preserves the order on each side. -/
theorem key_change {n : ℕ} {β : ℕ} (hβ : β < 2 * n + 1) {a b : Fr n} (ha : hc a ≠ β)
    (hb : hc b ≠ β) :
    key β a.toWord < key β b.toWord ↔
      (β < hc a ∧ β < hc b ∧ a < b) ∨ (hc a < β ∧ hc b < β ∧ a < b) ∨ (β < hc a ∧ hc b < β) := by
  have h₁ := hc_lt a
  have h₂ := hc_lt b
  by_cases h : hc a = hc b
  · have e : key β a.toWord < key β b.toWord ↔ a < b := by
      rw [lt_def]
      unfold hc at h
      revert h
      cases a.toWord with
      | nil =>
        cases b.toWord with
        | nil => simp
        | cons d v => intro h; have := cd_pos d; simp [hd] at h; omega
      | cons c u =>
        cases b.toWord with
        | nil => intro h; have := cd_pos c; simp [hd] at h; omega
        | cons d v =>
          intro h
          have hcd : c = d := cd_inj h
          subst hcd
          simp [key]
    rw [e]
    constructor
    · intro hl
      rcases lt_or_gt_of_ne ha with h' | h'
      · exact Or.inr (Or.inl ⟨h', h ▸ h', hl⟩)
      · exact Or.inl ⟨h', h ▸ h', hl⟩
    · rintro (⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨h', h''⟩)
      · exact h'
      · exact h'
      · omega
  · rw [key_lt_of_hd hβ h, lt_of_hc h]
    change rk n β (hc a) < rk n β (hc b) ↔ _
    unfold rk
    split_ifs <;> omega

/-- Splitting an element according to whether its word begins with a given letter. -/
theorem split_at {n : ℕ} (c : Ltr n) (a : Fr n) : hc a ≠ cd c ∨
    ∃ b : Fr n, a = el c * b ∧ hc b ≠ cd (bar c) := by
  by_cases h : hc a = cd c
  · right
    rcases word_cases a with rfl | ⟨d, b, rfl, hw, hb⟩
    · rw [hc_one] at h
      have := cd_pos c
      omega
    · rw [hc_el_mul hb] at h
      have := cd_inj h
      subst this
      exact ⟨b, rfl, hb⟩
  · exact Or.inl h

private theorem cd_bar_ne {n : ℕ} (c : Ltr n) : cd (bar c) ≠ cd c := fun h => bar_ne c (cd_inj h)

/-- A letter cancels its inverse. -/
theorem el_bar_mul {n : ℕ} (c : Ltr n) (b : Fr n) : el c * (el (bar c) * b) = b := by
  rw [← el_inv, mul_inv_cancel_left]

/-- Left multiplication by a letter preserves the order within the elements below its inverse and
within the rest, but reverses the relative order of the two parts. -/
private theorem el_mul_order {n : ℕ} (c : Ltr n) {a b : Fr n} (h : a < b) :
    (a < el (bar c) ∧ el (bar c) ≤ b ∧ el c * b < el c * a) ∨
    ((b < el (bar c) ∨ el (bar c) ≤ a) ∧ el c * a < el c * b) := by
  have hC := cd_lt c
  have hC' := cd_lt (bar c)
  have hp := cd_pos c
  have hp' := cd_pos (bar c)
  have hne := cd_bar_ne c
  have ht : hc (el (bar c) : Fr n) = cd (bar c) := by
    have := hc_el_mul (c := bar c) (b := (1 : Fr n)) (by rw [hc_one, bar_bar]; omega)
    rwa [mul_one] at this
  have ht₁ : (el (bar c) : Fr n) = el (bar c) * 1 := (mul_one _).symm
  -- position of an element with first letter `bar c` with respect to `el (bar c)`
  have key₁ : ∀ x : Fr n, hc x ≠ cd c → (el (bar c) * x < el (bar c) ↔ cd c < hc x) := by
    intro x hx
    conv_lhs => rw [ht₁, mul_assoc, one_mul]
    rw [el_mul_lt (by rwa [bar_bar]) (by rw [hc_one, bar_bar]; omega), bar_bar,
      key_change hC hx (by rw [hc_one]; omega), hc_one]
    constructor
    · rintro (h | h | h)
      · omega
      · have := one_le' x
        exact absurd h.2.2 (not_lt.mpr this)
      · exact h.1
    · intro h
      exact Or.inr (Or.inr ⟨h, hp⟩)
  rcases split_at (bar c) a with ha | ⟨x, rfl, hx⟩
  · have hca : hc (el c * a) = cd c := hc_el_mul ha
    have hal : a < el (bar c) ↔ hc a < cd (bar c) := by rw [lt_of_hc (by rwa [ht]), ht]
    rcases split_at (bar c) b with hb | ⟨y, rfl, hy⟩
    · have hbl : b < el (bar c) ↔ hc b < cd (bar c) := by rw [lt_of_hc (by rwa [ht]), ht]
      have hba : el (bar c) ≤ b ↔ cd (bar c) < hc b := by
        rw [← not_lt, hbl]; omega
      have haa : el (bar c) ≤ a ↔ cd (bar c) < hc a := by
        rw [← not_lt, hal]; omega
      rw [hal, hba, hbl, haa, el_mul_lt hb ha, el_mul_lt ha hb, key_change hC' hb ha,
        key_change hC' ha hb]
      have hle : hc a ≤ hc b := by
        by_contra hh
        exact absurd h (not_lt.mpr (le_of_lt (lt_of_hc_lt (by omega))))
      rcases lt_or_gt_of_ne ha with h₁ | h₁ <;> rcases lt_or_gt_of_ne hb with h₂ | h₂
      · right; exact ⟨Or.inl h₂, Or.inr (Or.inl ⟨h₁, h₂, h⟩)⟩
      · left; exact ⟨h₁, h₂, Or.inr (Or.inr ⟨h₂, h₁⟩)⟩
      · omega
      · right; exact ⟨Or.inr h₁, Or.inl ⟨h₁, h₂, h⟩⟩
    · rw [bar_bar] at hy
      have hyc : hc (el (bar c) * y) = cd (bar c) := hc_el_mul (by rwa [bar_bar])
      have hlt : hc a < cd (bar c) := by
        have : hc a ≠ hc (el (bar c) * y) := by rwa [hyc]
        rwa [lt_of_hc this, hyc] at h
      rw [el_bar_mul, hal]
      have hy' : hc (el c * a) ≠ hc y := by rw [hca]; exact hy.symm
      rw [lt_of_hc hy'.symm, lt_of_hc hy', hca, ← not_lt, key₁ y hy]
      rcases lt_or_gt_of_ne hy with h₁ | h₁
      · left; exact ⟨hlt, by omega, h₁⟩
      · right; exact ⟨Or.inl h₁, h₁⟩
  · rw [bar_bar] at hx
    have hxc : hc (el (bar c) * x) = cd (bar c) := hc_el_mul (by rwa [bar_bar])
    rw [el_bar_mul, key₁ x hx, ← not_lt (a := el (bar c) * x), key₁ x hx]
    rcases split_at (bar c) b with hb | ⟨y, rfl, hy⟩
    · have hcb : hc (el c * b) = cd c := hc_el_mul hb
      have hbl : b < el (bar c) ↔ hc b < cd (bar c) := by rw [lt_of_hc (by rwa [ht]), ht]
      have hlt : cd (bar c) < hc b := by
        have : hc (el (bar c) * x) ≠ hc b := by rw [hxc]; exact hb.symm
        rwa [lt_of_hc this, hxc] at h
      rw [← not_lt, hbl]
      have hx' : hc (el c * b) ≠ hc x := by rw [hcb]; exact hx.symm
      rw [lt_of_hc hx'.symm, lt_of_hc hx', hcb]
      rcases lt_or_gt_of_ne hx with h₁ | h₁
      · right; exact ⟨Or.inr (by omega), h₁⟩
      · left; exact ⟨h₁, by omega, h₁⟩
    · rw [bar_bar] at hy
      rw [el_bar_mul, ← not_lt, key₁ y hy]
      rw [el_mul_lt (by rwa [bar_bar]) (by rwa [bar_bar]), bar_bar, key_change hC hx hy] at h
      rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
      · right; exact ⟨Or.inl h₂, h₃⟩
      · right; exact ⟨Or.inr (by omega), h₃⟩
      · left; exact ⟨h₁, by omega, lt_of_hc_lt (by omega)⟩

/-- Three different elements are in one of the two cyclic orders. -/
theorem cyc_total {α : Type*} [LinearOrder α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : sbtw a b c ∨ sbtw a c b := by
  by_cases h : sbtw a b c
  · exact Or.inl h
  right
  apply sbtw_cyclic_right
  have h₁ : btw c b a := of_not_not (mt sbtw_iff_not_btw.mpr h)
  apply sbtw_of_btw_not_btw h₁
  intro h₂
  exact (btw_antisymm h₂ h₁).elim hab (fun t => t.elim hbc hac.symm)

/-- For `a ≠ 1`, the triple `1, a, b` is cyclically ordered exactly when `a < b`. -/
theorem cyc_one {n : ℕ} {a b : Fr n} (ha : a ≠ 1) : sbtw 1 a b ↔ a < b := by
  have h₁ : (1 : Fr n) < a := lt_of_le_of_ne (one_le' a) ha.symm
  constructor
  · rintro (h | h | h)
    · exact h.2
    · exact h.1
    · exact absurd h.1 (not_lt.mpr (one_le' b))
  · intro h; exact Or.inl ⟨h₁, h⟩

private theorem cyc_el {n : ℕ} (x : Ltr n) {a b c : Fr n} (h : sbtw a b c) :
    sbtw (el x * a) (el x * b) (el x * c) := by
  have aux : ∀ {a b c : Fr n}, a < b → b < c → sbtw (el x * a) (el x * b) (el x * c) := by
    intro a b c h₁ h₂
    simp only [sbtw_iff]
    rcases el_mul_order x h₁ with ⟨p, q, r⟩ | ⟨p, r⟩ <;>
      rcases el_mul_order x h₂ with ⟨p', q', r'⟩ | ⟨p', r'⟩
    · order
    · rcases el_mul_order x (h₁.trans h₂) with ⟨p'', q'', r''⟩ | ⟨p'', r''⟩
      · right; left; exact ⟨r', r''⟩
      · rcases p'' with p'' | p'' <;> order
    · rcases el_mul_order x (h₁.trans h₂) with ⟨p'', q'', r''⟩ | ⟨p'', r''⟩
      · right; right; exact ⟨r'', r⟩
      · rcases p'' with p'' | p'' <;> order
    · left; exact ⟨r, r'⟩
  rcases h with h | h | h
  · exact aux h.1 h.2
  · exact sbtw_cyclic_right (aux h.1 h.2)
  · exact sbtw_cyclic_left (aux h.1 h.2)

/-- Left multiplication preserves the cyclic order. -/
theorem cyc_mul {n : ℕ} (g : Fr n) {a b c : Fr n} (h : sbtw a b c) :
    sbtw (g * a) (g * b) (g * c) := by
  suffices H : ∀ (l : List (Ltr n)) (a b c : Fr n), sbtw a b c →
      sbtw (FreeGroup.mk l * a) (FreeGroup.mk l * b) (FreeGroup.mk l * c) by
    simpa [mk_toWord] using H g.toWord a b c h
  intro l
  induction l with
  | nil => intro a b c h; simpa [← FreeGroup.one_eq_mk] using h
  | cons x l ih =>
    intro a b c h
    rw [← el_mul_mk]
    simp only [mul_assoc]
    exact cyc_el x (ih a b c h)

/-- The cyclic order is unchanged by multiplication on the left. -/
theorem cyc_mul_iff {n : ℕ} (g : Fr n) {a b c : Fr n} :
    sbtw (g * a) (g * b) (g * c) ↔ sbtw a b c :=
  ⟨fun h => by simpa using cyc_mul g⁻¹ h, cyc_mul g⟩

end MathlibExt.GroupTheory.BraidRoots.Internal
