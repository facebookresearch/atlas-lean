/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Shade in compositions of integers

Statement from Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6.

A composition `x₁ + ⋯ + x_k` is drawn as a bargraph whose `i`-th column holds `x_i` stacked
unit cells.  With the sun at infinity in the northwest, a cell outside the bargraph (in a column
of the bargraph or to the right of it, at height `≥ 1`) is shaded when the diagonal ray towards
the northwest meets the bargraph: the cell in column `c` at height `h` is shaded iff
`h > x_c` and some earlier column `j < c` has `x_j ≥ h + (c - j)`.  For example the
composition `4` has `3 + 2 + 1 = 6` shaded cells, and the compositions of `4` have `13` shaded
cells in total (Section 1 and Figure 5 of the paper).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Shade of a composition.** Let $x = (x_0, x_1, \ldots, x_{k-1})$ be a finite list of
natural numbers (the parts of a composition), drawn as a bargraph whose column $c$ has height
$x_c$, with $x_c = 0$ for $c \ge k$. A cell $(c, h)$ with column $c \ge 0$ and height $h \ge 1$
is shaded when $h > x_c$ and $x_j \ge h + (c - j)$ for some column $j < c$. The shade of $x$
is the number of shaded cells.

Every shaded cell satisfies $c < k + s$ and $h \le s$, where $s = x_0 + \cdots + x_{k-1}$,
so the number of shaded cells is finite.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Section 1. -/
def compositionShade (x : List ℕ) : ℕ :=
  ∑ c ∈ Finset.range (x.length + x.sum), ∑ h ∈ Finset.Icc 1 x.sum,
    if x.getD c 0 < h ∧ ∃ j < c, h + (c - j) ≤ x.getD j 0 then 1 else 0

/-- **Total shade of compositions.** For a natural number $n$, the total shade $c(n)$ is the
sum of the shades of all compositions of $n$.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Section 2. -/
def totalCompositionShade (n : ℕ) : ℕ :=
  ∑ x : Composition n, compositionShade x.blocks

/-- **Shade of the composition 4.** The one-part composition $4$ has shade $6$: its
bargraph has $6$ shaded cells.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Figure 5. -/
theorem compositionShade_four : compositionShade [4] = 6 := by decide

/-- **Shade of the composition 1 + 3.** The composition $1 + 3$ has shade $3$: its bargraph
has $3$ shaded cells.

All three shaded cells lie to the right of the bargraph.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Figure 5. -/
theorem compositionShade_one_three : compositionShade [1, 3] = 3 := by decide

/-- **The total shade bounds the shade of each composition.** For every natural number $n$
and every composition $x$ of $n$, the shade of $x$ is at most the total shade $c(n)$ of the
compositions of $n$.

For example, since the composition $4$ has shade $6$, this gives $c(4) \ge 6$.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Section 2. -/
theorem compositionShade_le_totalCompositionShade {n : ℕ} (x : Composition n) :
    compositionShade x.blocks ≤ totalCompositionShade n :=
  Finset.single_le_sum (f := fun y : Composition n => compositionShade y.blocks)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-- **Total shade of the compositions of zero.** The total shade $c(0)$ of the compositions
of $0$ is zero: $c(0) = 0$.

The only composition of $0$ is the empty one, whose bargraph has no shaded cells.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Section 2. -/
theorem totalCompositionShade_zero : totalCompositionShade 0 = 0 := by
  simp [totalCompositionShade, compositionShade]

end

namespace Shade

open Finset

/-! The incoming shadow covers the first `b` levels. A column strictly higher than
it starts a new interval. `zone` charges only the current interval, up to but not
including the next such record. `mark` charges an interval starting at column `i`. -/

def zone : ℕ → List ℕ → ℕ
  | b, [] => (b + 1).choose 2
  | b, a :: x => if a ≤ b then b - a + zone (b - 1) x else 0

def mark : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | 0, b, a :: x => if b < a then zone (a - 1) x else 0
  | i + 1, b, a :: x => mark i (max b a - 1) x

theorem mark_vanish {i : ℕ} {x : List ℕ} (h : x.length ≤ i) (b : ℕ) : mark i b x = 0 := by
  induction x generalizing i b with
  | nil => simp [mark]
  | cons a x ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih (by simpa using h) _

theorem zone_le (b : ℕ) (x : List ℕ) : zone b x ≤ (b + 1).choose 2 := by
  induction x generalizing b with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [zone]
    split
    · cases b with
      | zero => simpa using ih 0
      | succ b =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_le_add (Nat.sub_le _ _) (ih b)
    · exact Nat.zero_le _

-- A section of the bargraph counts precisely the missing levels below the shadow.
def column (x : List ℕ) (b u c : ℕ) : ℕ :=
  ∑ h ∈ Icc 1 u, if x.getD c 0 < h ∧
    (h + c ≤ b ∨ ∃ j < c, h + (c - j) ≤ x.getD j 0) then 1 else 0

theorem column_zero (x : List ℕ) {b u : ℕ} (h : b ≤ u) :
    column x b u 0 = b - x.getD 0 0 := by
  simp only [column, Nat.add_zero, Nat.not_lt_zero, false_and, exists_false, or_false,
    ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [show {i ∈ Icc 1 u | x.getD 0 0 < i ∧ i ≤ b} = Icc (x.getD 0 0 + 1) b by
    ext; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]
  omega

theorem column_succ (a b u c : ℕ) (x : List ℕ) :
    column (a :: x) b u (c + 1) = column x (max b a - 1) u c := by
  refine sum_congr rfl fun h hh => ?_
  rw [List.getD_cons_succ]
  have hp := (mem_Icc.mp hh).1
  have he : (∃ j < c + 1, h + (c + 1 - j) ≤ (a :: x).getD j 0) ↔
      h + (c + 1) ≤ a ∨ ∃ j < c, h + (c - j) ≤ x.getD j 0 := by
    constructor
    · rintro ⟨_ | j, hj, hj'⟩
      · left; simpa using hj'
      · right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, by simpa using hj'⟩
    · rintro (ha | ⟨j, hj, hj'⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using ha⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hj'⟩
  simp only [he, ← or_assoc, show h + (c + 1) ≤ b ∨ h + (c + 1) ≤ a ↔
    h + c ≤ max b a - 1 by omega]

theorem columns (x : List ℕ) {t b : ℕ} (hb : b ≤ t) (hx : ∀ a ∈ x, a ≤ t) :
    ∑ c ∈ range (x.length + t), column x b t c =
      zone b x + ∑ i ∈ range x.length, mark i b x := by
  induction x generalizing b with
  | nil =>
    simp only [List.length_nil, zero_add, zone, range_zero, sum_empty, add_zero]
    suffices ∀ k z : ℕ, z ≤ t → z ≤ k →
        ∑ c ∈ range k, column [] z t c = (z + 1).choose 2 from this t b hb hb
    intro k
    induction k with
    | zero => intro z _ hz; simp [Nat.eq_zero_of_le_zero hz]
    | succ k ih =>
      intro z hz hzk
      rw [sum_range_succ', column_zero _ hz, List.getD_nil, Nat.sub_zero]
      have hs (c : ℕ) : column [] z t (c + 1) = column [] (z - 1) t c := by
        refine sum_congr rfl fun h hh => ?_
        have hp := (mem_Icc.mp hh).1
        simp only [List.getD_nil, show h + (c + 1) ≤ z ↔ h + c ≤ z - 1 by omega]
        simp [show ∀ d, ¬h + d ≤ 0 by intro; omega]
      simp_rw [hs]
      rw [ih _ (by omega) (by omega)]
      cases z with
      | zero => simp
      | succ z => rw [Nat.choose_succ_succ (z + 1), Nat.choose_one_right]; simp [add_comm]
  | cons a x ih =>
    simp only [List.forall_mem_cons] at hx
    rw [List.length_cons, Nat.succ_add, sum_range_succ', column_zero _ hb, List.getD_cons_zero,
      sum_range_succ']
    simp_rw [column_succ, mark]
    rw [ih (by omega) hx.2, zone]
    by_cases ha : a ≤ b
    · simp only [ite_eq_left ha, ite_eq_right (not_lt.mpr ha), max_eq_left ha]; omega
    · simp only [ite_eq_right ha, ite_eq_left (not_le.mp ha), max_eq_right (not_le.mp ha).le]
      omega

theorem shade_eq (x : List ℕ) : compositionShade x =
    ∑ i ∈ range x.length, mark i 0 x := by
  have h := columns x (Nat.zero_le x.sum)
    (List.single_le_sum fun _ _ => Nat.zero_le _)
  have hz : zone 0 x = 0 := Nat.eq_zero_of_le_zero (by simpa using zone_le 0 x)
  rw [hz, zero_add] at h
  rw [← h]
  refine sum_congr rfl fun c _ => sum_congr rfl fun k hk => ?_
  have := (mem_Icc.mp hk).1
  simp [show ¬ k + c ≤ 0 by omega]

/-! Summing over all compositions. Convergence is checked before each change of order.
The head decomposition below leaves an unrestricted composition as its tail. -/

noncomputable section

abbrev Word := Σ n, Composition n

def term (q : ℝ) (f : List ℕ → ℕ) (w : Word) := q ^ w.1 * f w.2.blocks

def W (q : ℝ) (f : List ℕ → ℕ) := ∑' w, term q f w

def U (q : ℝ) := W q (fun _ => 1)

variable {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 4)

include hq0 in
theorem term_nn (f : List ℕ → ℕ) (w : Word) : 0 ≤ term q f w := by
  unfold term; positivity

include hq0 hq in
theorem converges (f : List ℕ → ℕ) (K : ℕ)
    (h : ∀ n (c : Composition n), f c.blocks ≤ K + 2 * n ^ 2) : Summable (term q f) := by
  rw [summable_sigma_of_nonneg (term_nn hq0 f)]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have hr : ‖2 * q‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  refine ((summable_geometric_of_norm_lt_one hr).mul_left (K : ℝ) |>.add
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 2)).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => term_nn hq0 _ _)) fun n => ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Composition n, q ^ n * ((K : ℝ) + 2 * n ^ 2) := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast h n c
    _ = (2 : ℝ) ^ (n - 1) * (q ^ n * (K + 2 * (n : ℝ) ^ 2)) := by
      simp [composition_card]
    _ ≤ 2 ^ n * (q ^ n * (K + 2 * (n : ℝ) ^ 2)) := by
      gcongr; · norm_num
      exact Nat.sub_le _ _
    _ = _ := by simp only [mul_pow]; ring

include hq0 hq in
theorem mass_sum : Summable (term q (fun _ => 1)) :=
  converges hq0 hq _ 1 (by intros; omega)

include hq0 hq in
theorem zone_sum (b : ℕ) : Summable (term q (zone b)) :=
  converges hq0 hq _ ((b + 1).choose 2) fun _ _ =>
    (zone_le _ _).trans (Nat.le_add_right _ _)

include hq0 hq in
theorem shade_sum : Summable (term q compositionShade) := by
  apply converges hq0 hq _ 0
  intro n c
  unfold compositionShade
  rw [c.blocks_sum]
  calc
    _ ≤ ∑ _ ∈ range (c.blocks.length + n), ∑ _ ∈ Icc 1 n, 1 := by
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
    _ = (c.blocks.length + n) * n := by simp [Nat.card_Icc]
    _ ≤ (n + n) * n := Nat.mul_le_mul_right _ (Nat.add_le_add_right c.length_le _)
    _ = _ := by ring

theorem mark_le (i b : ℕ) (x : List ℕ) : mark i b x ≤ x.sum ^ 2 := by
  induction x generalizing i b with
  | nil => simp [mark]
  | cons a x ih =>
    rw [List.sum_cons]
    cases i with
    | zero =>
      rw [mark]
      split
      · apply (zone_le _ _).trans
        rw [Nat.choose_two_right, show a - 1 + 1 = a by omega, sq]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
      · exact Nat.zero_le _
    | succ i =>
      rw [mark]
      exact (ih _ _).trans (Nat.pow_le_pow_left (by omega) _)

include hq0 hq in
theorem mark_sum (i b : ℕ) : Summable (term q (mark i b)) := by
  apply converges hq0 hq _ 0
  intro n c
  have := mark_le i b c.blocks
  rw [c.blocks_sum] at this
  omega

def prepend : Unit ⊕ (ℕ × Word) → Word
  | .inl _ => ⟨0, ⟨[], by simp, rfl⟩⟩
  | .inr (a, w) => ⟨a + 1 + w.1, ⟨(a + 1) :: w.2.blocks, by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact w.2.blocks_pos hi, by simp⟩⟩

theorem prepend_bij : Function.Bijective prepend := by
  constructor
  · rintro (⟨⟩ | ⟨a, w⟩) (⟨⟩ | ⟨b, v⟩) h <;>
      rw [Composition.sigma_eq_iff_blocks_eq] at h <;>
      simp [prepend, Composition.sigma_eq_iff_blocks_eq] at h ⊢
    exact h
  · rintro ⟨n, x, hp, hs⟩
    cases x with
    | nil => exact ⟨.inl (), Composition.sigma_eq_iff_blocks_eq.mpr rfl⟩
    | cons a x =>
      cases a with
      | zero => exact False.elim ((lt_irrefl 0) (hp (by simp)))
      | succ a =>
        refine ⟨.inr (a, ⟨x.sum, ⟨x, fun h => hp (List.mem_cons_of_mem _ h), rfl⟩⟩), ?_⟩
        exact Composition.sigma_eq_iff_blocks_eq.mpr rfl

theorem peel {f : List ℕ → ℕ} (h : Summable (term q f)) :
    Summable (fun a : ℕ => q ^ (a + 1) * W q (fun x => f ((a + 1) :: x))) ∧
    W q f = f [] + ∑' a : ℕ, q ^ (a + 1) * W q (fun x => f ((a + 1) :: x)) := by
  let g := term q f ∘ prepend
  have hg : Summable g := h.comp_injective prepend_bij.1
  have hr := hg.comp_injective Sum.inr_injective
  have ht (a : ℕ) : ∑' w, (g ∘ Sum.inr) (a, w) =
      q ^ (a + 1) * W q (fun x => f ((a + 1) :: x)) := by
    simp only [W, g, Function.comp_apply, prepend, term, pow_add, mul_assoc, tsum_mul_left]
  constructor
  · simp_rw [← ht]; exact hr.prod
  · rw [W, ← (Equiv.ofBijective prepend prepend_bij).tsum_eq]
    change ∑' w, g w = _
    rw [Summable.tsum_sum (f := g) (hasSum_fintype _).summable hr]
    congr 1
    · simp [g, prepend, term]
    · exact hr.tsum_prod.trans (tsum_congr ht)

-- Reassemble nonnegative rows, retaining summability as well as the value.
theorem transpose {α β : Type} {f : α → β → ℝ} {g : α → ℝ} {s : ℝ}
    (hn : ∀ a b, 0 ≤ f a b) (hr : ∀ a, HasSum (f a) (g a)) (hg : HasSum g s) :
    HasSum (fun b => ∑' a, f a b) s := by
  have h : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f) (fun p => hn p.1 p.2)).mpr
    refine ⟨fun a => (hr a).summable, ?_⟩
    exact hg.summable.congr (fun a => (hr a).tsum_eq.symm)
  apply h.prod_symm.prod.hasSum_iff.mpr
  exact h.tsum_comm.trans ((tsum_congr fun a => (hr a).tsum_eq).trans hg.tsum_eq)

include hq0 hq in
theorem by_record : HasSum (fun i => W q (mark i 0))
    (∑' n : ℕ, (totalCompositionShade n : ℝ) * q ^ n) := by
  have hs := shade_sum hq0 hq
  have ht : HasSum (term q compositionShade) (∑' n : ℕ, (totalCompositionShade n : ℝ) * q ^ n) := by
    apply hs.hasSum_iff.mpr
    rw [hs.tsum_sigma]
    refine tsum_congr fun n => ?_
    simp only [tsum_fintype, totalCompositionShade, Nat.cast_sum, term, ← mul_sum, mul_comm]
  refine transpose (f := fun w i => term q (mark i 0) w) (fun _ _ => term_nn hq0 _ _) ?_ ht
  intro w
  have he : term q compositionShade w =
      ∑ i ∈ range w.2.blocks.length, term q (mark i 0) w := by simp [term, shade_eq, mul_sum]
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  simp [term, mark_vanish (le_of_not_gt (mt mem_range.mpr hi))]

-- Single-column weights, and the prefix weight of a record of height `a+1`
-- following `i` columns. Its r-th predecessor has height at most `a+r`.
def G (q : ℝ) (d : ℕ) := ∑ a ∈ range d, q ^ (a + 1)

def pre (q : ℝ) (i a : ℕ) := q ^ (a + 1) * ∏ r ∈ Icc 1 i, G q (a + r)

include hq0 in
theorem pre_nn (i a : ℕ) : 0 ≤ pre q i a := by
  exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => sum_nonneg fun _ _ => by positivity))

include hq0 hq in
theorem marked (i b : ℕ) :
    HasSum (fun a => if b ≤ a + i then pre q i a * W q (zone a) else 0) (W q (mark i b)) := by
  induction i generalizing b with
  | zero =>
    obtain ⟨h, he⟩ := peel (mark_sum hq0 hq 0 b)
    rw [he, mark, Nat.cast_zero, zero_add]
    refine h.hasSum.congr_fun fun a => ?_
    by_cases ha : b ≤ a
    · simp [pre, mark, ha]
    · simp [mark, ha, W, term]
  | succ i ih =>
    obtain ⟨h, he⟩ := peel (mark_sum hq0 hq (i + 1) b)
    rw [he, mark, Nat.cast_zero, zero_add]
    let f (k a : ℕ) := q ^ (k + 1) *
      (if max b (k + 1) - 1 ≤ a + i then pre q i a * W q (zone a) else 0)
    have hn (k a) : 0 ≤ f k a := by
      have hw : 0 ≤ W q (zone a) := tsum_nonneg (term_nn hq0 _)
      have := pre_nn hq0 i a
      unfold f; split <;> positivity
    have ht := transpose hn (fun k => (ih (max b (k + 1) - 1)).mul_left (q ^ (k + 1)))
      (by simpa only [mark] using h.hasSum)
    refine ht.congr_fun fun a => ?_
    rw [tsum_eq_sum (s := range (a + (i + 1))) (fun k hk => by
      simp only [mem_range] at hk
      simp only [f, ite_eq_right (show ¬max b (k + 1) - 1 ≤ a + i by omega), mul_zero])]
    have hf (k : ℕ) (hk : k ∈ range (a + (i + 1))) : f k a = q ^ (k + 1) *
        (if b ≤ a + (i + 1) then pre q i a * W q (zone a) else 0) := by
      rw [mem_range] at hk
      simp only [f, show max b (k + 1) - 1 ≤ a + i ↔ b ≤ a + (i + 1) by omega]
    rw [sum_congr rfl hf, ← sum_mul]
    split
    · rw [pre, pre, prod_Icc_succ_top (by omega)]
      unfold G; ring
    · simp

end

end Shade

end MetaMathlibExt
