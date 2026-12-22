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

## Proof of the generating function

Number columns from one in the series. Mark each strict record of `s = xᵢ + i - 1`.
Until the next record, the shadow in column `r > i` reaches level `s + 1 - r`.
The proof first sums over marked columns (`by_record`) and then over their heights
(`marked`). The earlier columns only enter through upper bounds on their heights.

`zone_split` separates the two ways the marked interval can end. If there is no
later record, subtract the area of the remaining columns from the full triangular
shadow (`right_eq`). Otherwise condition on the first column strictly below the
shadow boundary (`first_gap`): earlier ties have fixed heights, and the tail after
the next record is unrestricted (`left_eq`). Finally `generating` adds the two
nonnegative series using summability of the total shade.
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
      rw [Composition.sigma_eq_iff_blocks_eq] at h
    · contradiction
    · contradiction
    · change (a + 1) :: w.2.blocks = (b + 1) :: v.2.blocks at h
      obtain ⟨hab, hwv⟩ := List.cons.inj h
      rw [Nat.succ.inj hab, Composition.sigma_eq_iff_blocks_eq.mpr hwv]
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

/-! The weighted sum within one interval. `P` is the mass of the allowed columns,
`V` their total deficit below the sloping ceiling, including an initial deficit `z`.
The two possible ways the interval ends are treated separately. -/

def H (q : ℝ) (d : ℕ) := ∑ a ∈ range d, q ^ (a + 1) * (↑(d - (a + 1)) : ℝ)

def P (q : ℝ) (d : ℕ) (s : Finset ℕ) := ∏ j ∈ s, G q (d - j)

def V (q : ℝ) (d : ℕ) (s : Finset ℕ) (z : ℝ) :=
  z * P q d s + ∑ j ∈ s, P q d (s.erase j) * H q (d - j)

def stop (q : ℝ) (b : ℕ) := ∑' k : ℕ, q ^ (k + b + 1) * U q

def F (q : ℝ) (b : ℕ) (z : ℝ) := z * U q + W q (zone b)

include hq0 hq in
theorem zone_cons {a b : ℕ} (ha : a + 1 ≤ b) :
    W q (fun x => zone b ((a + 1) :: x)) = F q (b - 1) (b - (a + 1) : ℕ) := by
  unfold F U W
  rw [← tsum_mul_left, ← Summable.tsum_add ((mass_sum hq0 hq).mul_left _) (zone_sum hq0 hq _)]
  refine tsum_congr fun w => ?_
  simp only [term, zone, ite_eq_left ha, Nat.cast_add, Nat.cast_one]
  ring

include hq0 hq in
theorem F_step (b : ℕ) (z : ℝ) :
    F q b z = z + ↑((b + 1).choose 2) + z * stop q b +
      ∑ a ∈ range b, q ^ (a + 1) * F q (b - 1) (z + ↑(b - (a + 1))) := by
  obtain ⟨hu, eu⟩ := peel (mass_sum hq0 hq)
  obtain ⟨hw, ew⟩ := peel (zone_sum hq0 hq b)
  rw [← hu.sum_add_tsum_nat_add b] at eu
  rw [← hw.sum_add_tsum_nat_add b, zone] at ew
  have hz (k : ℕ) : W q (fun x => zone b ((k + b + 1) :: x)) = 0 := by
    simp only [W, term, zone, ite_eq_right (show ¬k + b + 1 ≤ b by omega), Nat.cast_zero,
      mul_zero, tsum_zero]
  simp_rw [hz, mul_zero, tsum_zero, add_zero] at ew
  have eu' : U q = 1 + ((∑ a ∈ range b, q ^ (a + 1) * U q) + stop q b) := by
    simpa only [U, stop, Nat.cast_one] using eu
  rw [F, ew, eu', mul_add, mul_add, mul_sum, mul_one]
  rw [show (∑ a ∈ range b, q ^ (a + 1) * F q (b - 1) (z + ↑(b - (a + 1)))) =
      ∑ a ∈ range b, (z * (q ^ (a + 1) * U q) +
        q ^ (a + 1) * W q (fun x => zone b ((a + 1) :: x))) by
        refine sum_congr rfl fun a ha => ?_
        rw [zone_cons hq0 hq (mem_range.mp ha), F, F]; ring, sum_add_distrib]
  ring

theorem V_step (q : ℝ) (d k t : ℕ) (h : k < t) (z : ℝ) :
    V q d (Ico k t) z = ∑ a ∈ range (d - k),
      q ^ (a + 1) * V q d (Ico (k + 1) t) (z + ↑(d - k - (a + 1))) := by
  let s := Ico (k + 1) t
  have hk : k ∉ s := by simp [s]
  have he : Ico k t = insert k s := by
    ext; simp only [s, mem_Ico, mem_insert]; omega
  have hp {u : Finset ℕ} (hu : k ∉ u) : P q d (insert k u) = G q (d - k) * P q d u :=
    prod_insert hu
  have hj (j : ℕ) (hj : j ∈ s) : P q d ((insert k s).erase j) * H q (d - j) =
      G q (d - k) * (P q d (s.erase j) * H q (d - j)) := by
    rw [erase_insert_of_ne (show k ≠ j by rintro rfl; contradiction),
      hp (by simp [hk]), mul_assoc]
  rw [V, he, hp hk, sum_insert hk, erase_insert hk, sum_congr rfl hj, ← mul_sum]
  simp only [V, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc]
  unfold G H s
  ring

-- The terminal triangular area counts the shadow beyond the last column.
def right (q : ℝ) (d k u : ℕ) :=
  ∑ t ∈ Icc k u, V q d (Ico k t) ((d - t + 1).choose 2)

def left (q : ℝ) (d k u : ℕ) :=
  ∑ t ∈ Icc k u, V q d (Ico k t) 0 * stop q (d - t)

include hq0 hq in
theorem expand_F {d k u : ℕ} (hd : d ≤ u) (hk : k ≤ u) (z : ℝ) :
    F q (d - k) z = ∑ t ∈ Icc k u,
      (V q d (Ico k t) (z + ↑((d - t + 1).choose 2)) + V q d (Ico k t) z * stop q (d - t)) := by
  induction hk using Nat.decreasingInduction generalizing z with
  | self =>
    rw [F_step hq0 hq]
    simp [Nat.sub_eq_zero_of_le hd, V, P]
  | of_succ k hk ih =>
    have he : Icc k u = insert k (Icc (k + 1) u) := by
      ext; simp only [mem_Icc, mem_insert]; omega
    rw [F_step hq0 hq, he, sum_insert (by simp)]
    simp only [Ico_self, show ∀ y, V q d ∅ y = y by simp [V, P], Nat.sub_sub]
    congr 1
    simp_rw [ih, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    have h := (mem_Icc.mp ht).1
    rw [V_step _ _ _ _ h, V_step _ _ _ _ h, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_add, mul_assoc, ← Nat.sub_sub]
    rw [add_right_comm z (↑(d - k - a - 1) : ℝ)]

theorem V_shift (q : ℝ) (d k t i : ℕ) (h : k ≤ t) (z : ℝ) :
    V q (i + d) (Ico (i + k) (i + t)) z = V q d (Ico k t) z := by
  induction h using Nat.decreasingInduction generalizing z with
  | self => simp [V, P]
  | of_succ k hk ih =>
    rw [V_step _ _ _ _ (Nat.add_lt_add_left hk i), V_step q d k t hk, Nat.add_sub_add_left]
    simp only [add_assoc i, ih]

theorem V_zero (q : ℝ) {d : ℕ} {s : Finset ℕ} (hd : d ∈ s) (z : ℝ) : V q d s z = 0 := by
  have hp {u : Finset ℕ} (hu : d ∈ u) : P q d u = 0 := prod_eq_zero hu (by simp [G])
  rw [V, hp hd, mul_zero, zero_add]
  refine sum_eq_zero fun j _ => ?_
  by_cases h : j = d
  · simp [h, H]
  · rw [hp (mem_erase.mpr ⟨Ne.symm h, hd⟩), zero_mul]

include hq0 in
theorem V_nn (d : ℕ) (s : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ V q d s z := by
  have hp (u : Finset ℕ) : 0 ≤ P q d u :=
    prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  exact add_nonneg (mul_nonneg hz (hp _)) <| sum_nonneg fun _ _ =>
    mul_nonneg (hp _) (sum_nonneg fun _ _ => by positivity)

include hq0 hq in
theorem zone_split {i s : ℕ} (hi : 1 ≤ i) (his : i ≤ s) :
    W q (zone (s - i)) = left q (s + 1) (i + 1) (s + 1) + right q (s - i + 1) 1 s := by
  have he := expand_F hq0 hq (d := s + 1) (u := i + s) (k := i + 1)
    (by omega) (by omega) 0
  simp only [F, zero_mul, zero_add, Nat.add_sub_add_right, sum_add_distrib] at he
  rw [he, add_comm]
  congr 1
  · unfold left
    symm
    apply sum_subset (Icc_subset_Icc_right (by omega))
    intro t ht h
    simp only [mem_Icc] at ht h
    rw [V_zero _ (mem_Ico.mpr (by omega)), zero_mul]
  · unfold right
    symm
    refine sum_bij' (fun t _ => i + t) (fun t _ => t - i) ?_ ?_ ?_ ?_ ?_
    all_goals intro t ht; simp only [mem_Icc] at ht ⊢
    all_goals try omega
    rw [show s + 1 = i + (s - i + 1) by omega, V_shift _ _ _ _ _ ht.1,
      Nat.add_sub_add_left]

theorem G_eq {q : ℝ} (hq : q < 1 / 4) (d : ℕ) : G q d = q / (1 - q) * (1 - q ^ d) := by
  have hn : 1 - q ≠ 0 := by linarith
  simp only [G, pow_succ, ← sum_mul]
  field_simp
  linear_combination -q * geom_sum_mul q d

theorem H_eq {q : ℝ} (hq : q < 1 / 4) (d : ℕ) :
    H q d = q / (1 - q) * (((d : ℝ) - 1 - d * q + q ^ d) / (1 - q)) := by
  induction d with
  | zero => simp [H]
  | succ d ih =>
    have hs : H q (d + 1) = H q d + G q d := by
      unfold H G
      rw [sum_range_succ, ← sum_add_distrib]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      refine sum_congr rfl fun a ha => ?_
      have := mem_range.mp ha
      rw [show d + 1 - (a + 1) = d - (a + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, ih, G_eq hq, Nat.cast_succ, pow_succ]
    have hn : 1 - q ≠ 0 := by linarith
    field_simp; ring

theorem P_eq {q : ℝ} (hq : q < 1 / 4) (d : ℕ) (s : Finset ℕ) :
    P q d s = (q / (1 - q)) ^ s.card * ∏ r ∈ s, (1 - q ^ (d - r)) := by
  simp only [P, G_eq hq, prod_mul_distrib, prod_const]

theorem pre_eq {q : ℝ} (hq : q < 1 / 4) (i a : ℕ) :
    pre q i a = (∏ r ∈ Icc 1 i, (1 - q ^ (i + 1 + a - r))) *
      (q ^ (i + 1 + a) / (1 - q) ^ i) := by
  have he : (∏ r ∈ Icc 1 i, G q (a + r)) = P q (i + 1 + a) (Icc 1 i) := by
    refine prod_bij' (fun r _ => i + 1 - r) (fun r _ => i + 1 - r) ?_ ?_ ?_ ?_ ?_
    all_goals intro r hr; simp only [mem_Icc] at hr ⊢
    all_goals try omega
    congr 1; omega
  rw [pre, he, P_eq hq, Nat.card_Icc, Nat.add_sub_cancel, div_pow,
    show i + 1 + a = a + 1 + i by omega, pow_add]
  rw [show a + 1 + i = i + 1 + a by omega]
  ring

/-! The terminal interval. Start with the full triangle and subtract the occupied
cells in each subsequent column. A zero factor kills all overlong intervals,
including the summand in which that factor is omitted. -/

def Z (q : ℝ) (i s j : ℕ) := 1 - q ^ ((s : ℤ) + 1 - i - j)

def E (q : ℝ) (i s j : ℕ) :=
  -1 - q ^ (1 - (i : ℤ) - j + s) * (-2 + i + j - s : ℝ) +
    q ^ (2 - (i : ℤ) - j + s) * (-1 + i + j - s : ℝ)

theorem triangle (d m : ℕ) :
    (↑((d - (m + 1) + 1).choose 2) : ℝ) + ∑ j ∈ Icc 1 m, (↑(d - j) : ℝ) = d.choose 2 := by
  induction m with
  | zero => cases d <;> simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, ← add_assoc, add_right_comm]
    by_cases h : m + 1 < d
    · rw [show d - (m + 1) = d - (m + 1 + 1) + 1 by omega,
        Nat.choose_succ_succ (d - (m + 1 + 1) + 1), Nat.choose_one_right]
      push_cast
      ring
    · simp [show d - (m + 1) = 0 by omega, show d - (m + 1 + 1) = 0 by omega]

theorem occupied (q : ℝ) (d m : ℕ) :
    V q d (Icc 1 m) ((d - (m + 1) + 1).choose 2) =
      ↑(d.choose 2) * P q d (Icc 1 m) + ∑ j ∈ Icc 1 m,
        P q d ((Icc 1 m).erase j) * (H q (d - j) - ↑(d - j) * G q (d - j)) := by
  rw [V, ← triangle d m, add_mul, sum_mul, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have he : P q d (Icc 1 m) = P q d ((Icc 1 m).erase j) * G q (d - j) :=
    (prod_erase_mul _ (fun k => G q (d - k)) hj).symm
  rw [he]; ring

theorem occupied_factor {i s j : ℕ} (hj : j ≤ s - i + 1) (hi : i ≤ s) :
    E q i s j = -1 + q ^ (s - i + 1 - j) * (↑(s - i + 1 - j) + 1 : ℝ) -
      q ^ (s - i + 1 - j + 1) * (↑(s - i + 1 - j) : ℝ) := by
  unfold E
  rw [show 1 - (i : ℤ) - j + s = ↑(s - i + 1 - j) by omega,
    show 2 - (i : ℤ) - j + s = ↑(s - i + 1 - j + 1) by omega, zpow_natCast, zpow_natCast,
    Nat.cast_sub hj, Nat.cast_add, Nat.cast_sub hi, Nat.cast_one]
  ring

include hq in
theorem right_term {i s : ℕ} (hi : i ≤ s) (m : ℕ) :
    V q (s - i + 1) (Icc 1 m) ((s - i + 1 - (m + 1) + 1).choose 2) =
      ↑((s - i + 1).choose 2) * (q ^ m / (1 - q) ^ m * ∏ j ∈ Icc 1 m, Z q i s j) +
      1 / (1 - q) ^ 2 * ∑ j ∈ Icc 1 m, q ^ m / (1 - q) ^ (m - 1) *
        (∏ r ∈ (Icc 1 m).erase j, Z q i s r) * E q i s j := by
  let d := s - i + 1
  have hz (r : ℕ) (hr : r ≤ d) : Z q i s r = 1 - q ^ (d - r) := by
    rw [Z, show (s : ℤ) + 1 - i - r = ↑(d - r) by omega, zpow_natCast]
  by_cases hm : d ≤ m
  · have hd : d ∈ Icc 1 m := mem_Icc.mpr ⟨by omega, hm⟩
    have he : Z q i s d = 0 := by simp [hz d le_rfl]
    rw [V_zero _ hd, prod_eq_zero hd he, mul_zero, mul_zero, zero_add]
    symm
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = d
    · subst j
      rw [occupied_factor (le_refl d) hi]
      simp [d]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, hd⟩) he, mul_zero, zero_mul]
  have hp (u : Finset ℕ) (hu : u ⊆ Icc 1 m) : P q d u =
      (q / (1 - q)) ^ u.card * ∏ r ∈ u, Z q i s r := by
    rw [P_eq hq]; congr 1
    exact prod_congr rfl fun r hr => (hz r ((mem_Icc.mp (hu hr)).2.trans (by omega))).symm
  rw [occupied, hp _ (Subset.refl _), Nat.card_Icc, Nat.add_sub_cancel, div_pow, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Icc.mp hj
  rw [hp _ (erase_subset _ _), card_erase_of_mem hj, Nat.card_Icc, Nat.add_sub_cancel,
    occupied_factor (by omega) hi, H_eq hq, G_eq hq, pow_succ, div_pow]
  have hn : 1 - q ≠ 0 := by linarith
  have hpow : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp
  ring

include hq in
theorem right_eq {i s : ℕ} (hi : i ≤ s) (hs : 1 ≤ s) :
    right q (s - i + 1) 1 s =
      ↑((s - i + 1).choose 2) * ∑ m ∈ range s, q ^ m / (1 - q) ^ m *
        ∏ j ∈ Icc 1 m, Z q i s j +
      1 / (1 - q) ^ 2 * ∑ m ∈ Icc 1 (s - 1), ∑ j ∈ Icc 1 m,
        q ^ m / (1 - q) ^ (m - 1) * (∏ r ∈ (Icc 1 m).erase j, Z q i s r) * E q i s j := by
  have he (f : ℕ → ℝ) : ∑ t ∈ Icc 1 s, f t = ∑ m ∈ range s, f (m + 1) := by
    refine sum_bij' (fun t _ => t - 1) (fun m _ => m + 1) ?_ ?_ ?_ ?_ ?_
    all_goals intro t ht; simp only [mem_Icc, mem_range] at ht ⊢
    all_goals first | omega | rw [Nat.sub_add_cancel ht.1]
  rw [right, he]
  simp_rw [show ∀ m : ℕ, Ico 1 (m + 1) = Icc 1 m from fun m => Ico_succ_right_eq_Icc 1 m,
    right_term hq hi, sum_add_distrib, ← mul_sum]
  congr 2
  symm
  refine sum_subset (fun m hm => mem_range.mpr (by have := mem_Icc.mp hm; omega)) ?_
  intro m hm h
  simp only [mem_range, mem_Icc] at hm h
  simp [show m = 0 by omega]

/-! A nonterminal interval contributes nothing until the first column strictly
below the ceiling. The columns before it are forced. The columns after it are
independent up to the next record. -/

def ties (s k j : ℕ) := ∑ r ∈ Ico k j, (s + 1 - r)

theorem first_gap (q : ℝ) {s k t : ℕ} (h : k ≤ t) (ht : t ≤ s + 1) :
    V q (s + 1) (Ico k t) 0 = ∑ j ∈ Ico k t, q ^ ties s k j *
      ∑ a ∈ range (s - j), q ^ (a + 1) *
        V q (s + 1) (Ico (j + 1) t) ↑(s - j - a) := by
  induction h using Nat.decreasingInduction with
  | self => simp [V, P]
  | of_succ k hk ih =>
    rw [V_step _ _ _ _ hk, show s + 1 - k = s - k + 1 by omega, sum_range_succ,
      sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, Nat.cast_zero, zero_add, Nat.add_sub_add_right,
      show ties s k k = 0 by simp [ties], pow_zero, one_mul, ih, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hkj : k < j := (mem_Ico.mp hj).1
    rw [show ties s k j = s + 1 - k + ties s (k + 1) j from
      sum_eq_sum_Ico_succ_bot hkj _, pow_add q (s + 1 - k),
      show s + 1 - k = s - k + 1 by omega]
    simp only [mul_assoc]

def A (q : ℝ) (t j s v : ℕ) :=
  ((s : ℝ) - v) * ∏ r ∈ Icc (j + 1) (t - 1), (1 - q ^ (s - r + 1)) +
    ∑ l ∈ Icc (j + 1) (t - 1),
      (∏ r ∈ (Icc (j + 1) (t - 1)).erase l, (1 - q ^ (s - r + 1))) *
        ((l * (q - 1) + q ^ (s + 1 - l) + s - q * (1 + s)) / (1 - q))

include hq in
theorem after_gap {s j t a : ℕ} (hjt : j < t) (ht : t ≤ s + 1) (ha : a < s - j) :
    V q (s + 1) (Ico (j + 1) t) ↑(s - j - a) =
      (q / (1 - q)) ^ (t - (j + 1)) * A q t j s (j + a) := by
  let u := Icc (j + 1) (t - 1)
  have he : Ico (j + 1) t = u := by ext; simp only [u, mem_Icc, mem_Ico]; omega
  have hp (w : Finset ℕ) (hw : w ⊆ u) : P q (s + 1) w =
      (q / (1 - q)) ^ w.card * ∏ r ∈ w, (1 - q ^ (s - r + 1)) := by
    rw [P_eq hq]; congr 1
    refine prod_congr rfl fun r hr => ?_
    have := mem_Icc.mp (hw hr)
    rw [show s + 1 - r = s - r + 1 by omega]
  have hc : u.card = t - (j + 1) := by unfold u; rw [Nat.card_Icc]; omega
  rw [he, V, hp u (Subset.refl _), hc, A, mul_add, mul_sum]
  congr 1
  · rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    unfold u; ring
  · refine sum_congr rfl fun l hl => ?_
    have := mem_Icc.mp hl
    rw [hp _ (erase_subset _ _), card_erase_of_mem hl, hc, H_eq hq,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hpow : (q / (1 - q)) ^ (t - (j + 1) - 1) * (q / (1 - q)) =
        (q / (1 - q)) ^ (t - (j + 1)) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [← hpow]
    unfold u; ring

-- Translate a sum indexed from a lower bound into an ordinary sequence.
theorem from_nat (k : ℕ) (f : Set.Ici k → ℝ) :
    ∑' n, f n = ∑' m : ℕ, f ⟨k + m, Nat.le_add_right k m⟩ := by
  let e : ℕ ≃ Set.Ici k := {
    toFun := fun m => ⟨k + m, Nat.le_add_right k m⟩
    invFun := fun n => n.1 - k
    left_inv := fun m => by simp
    right_inv := fun n => Subtype.ext (Nat.add_sub_of_le n.2) }
  exact (e.tsum_eq f).symm

def B (q : ℝ) (t : ℕ) :=
  1 + ∑' m : Set.Ici 1,
    q ^ (-((t : ℤ) * (m : ℕ)) - (((m : ℕ) : ℤ) * ((m : ℕ) - 1)) / 2) *
      (1 - q) ^ (-((m : ℕ) : ℤ)) *
      q ^ ((((m : ℕ) : ℤ) * (1 + 2 * t + (m : ℕ))) / 2)

theorem twice_half (n : ℤ) : n * (n - 1) / 2 * 2 = n * (n - 1) := by
  apply Int.ediv_mul_cancel
  convert Int.two_dvd_mul_add_one (n - 1) using 1
  ring

include hq0 hq in
theorem B_eq (t : ℕ) : B q t = U q := by
  have hq1 : q < 1 := by linarith
  have hpos : 0 < 1 - q := by linarith
  have hr : q / (1 - q) < 1 := (div_lt_one hpos).mpr (by linarith)
  have he := (peel (mass_sum hq0 hq)).2
  change U q = ↑(1 : ℕ) + ∑' a : ℕ, q ^ (a + 1) * U q at he
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1, Nat.cast_one] at he
  have hu : U q = (1 - q / (1 - q))⁻¹ := by
    rw [← one_div, eq_div_iff (by linarith : 1 - q / (1 - q) ≠ 0), div_eq_mul_inv]
    linarith
  let r := q / (1 - q)
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) hr
  rw [B, hu, ← hg.tsum_eq, hg.summable.tsum_eq_zero_add, pow_zero, from_nat]
  congr 1
  refine tsum_congr fun a => ?_
  let m := 1 + a
  have ht : -((t : ℤ) * m) - (m : ℤ) * (m - 1) / 2 +
      (m : ℤ) * (1 + 2 * t + m) / 2 = m := by
    have hm : (m : ℤ) * (1 + 2 * t + m) / 2 =
        (m : ℤ) * (m - 1) / 2 + m * (1 + (t : ℤ)) := by
      rw [show (m : ℤ) * (1 + 2 * t + m) =
        (m : ℤ) * (m - 1) + m * (1 + (t : ℤ)) * 2 by ring, Int.add_mul_ediv_right _ _ (by decide)]
    rw [hm]; ring
  rw [mul_right_comm, ← zpow_add₀ hq0.ne', ht, zpow_neg, zpow_natCast, zpow_natCast,
    ← div_eq_mul_inv, ← div_pow, show a + 1 = m by omega]

-- Sort the powers of q contributed by the prefix, ties, gap, free columns
-- and next record. The half-integers in the exponent are triangular numbers.
theorem ties_twice {s i j : ℕ} (h : i + 1 ≤ j) (hj : j ≤ s) :
    (ties s (i + 1) j : ℤ) * 2 =
      ((j : ℤ) - i - 1) * (2 * s + 2) - (j * (j - 1 : ℤ) - (i + 1 : ℤ) * i) := by
  unfold ties
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [sum_Ico_succ_top h, Nat.cast_add, Nat.cast_sub (by omega)]
    simp only [Nat.cast_succ]
    linear_combination ih (by omega)

theorem index_sum (n a : ℕ) {s i j t : ℕ} (h : i + 1 ≤ j) (hj : j < t) (ht : t ≤ s + 1) :
    (↑(s + ties s (i + 1) j + (a + 1) + (t - (j + 1)) + (n + (s + 1 - t) + 1)) : ℤ) =
      ((i : ℤ) * (i - 1) / 2 - i * (s : ℤ)) +
        (j * (s : ℤ) + ↑(s + 1 + n) + ↑(j + a) - ((j : ℤ) + (j : ℤ) ^ 2) / 2) := by
  have hj2 : ((j : ℤ) + (j : ℤ) ^ 2) / 2 * 2 = j + (j : ℤ) ^ 2 := by
    rw [show (j : ℤ) + (j : ℤ) ^ 2 = j * ((j : ℤ) + 1) by ring]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one _)
  apply mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  simp only [Nat.cast_add, Nat.cast_sub (show j + 1 ≤ t from hj), Nat.cast_sub ht, Nat.cast_succ]
  linear_combination ties_twice (s := s) h (by omega) - twice_half i + hj2

include hq0 hq in
theorem weights (n a : ℕ) {s i j t : ℕ} (hi : 1 ≤ i) (h : i + 1 ≤ j) (hj : j < t)
    (ht : t ≤ s + 1) :
    q ^ s / (1 - q) ^ (i - 1) * q ^ ties s (i + 1) j * q ^ (a + 1) *
        (q / (1 - q)) ^ (t - (j + 1)) * q ^ (n + (s + 1 - t) + 1) =
      (1 / (1 - q)) ^ ((i : ℤ) - 2) * q ^ ((i : ℤ) * (i - 1) / 2 - i * (s : ℤ)) *
        q ^ (j * (s : ℤ) + ↑(s + 1 + n) + ↑(j + a) - ((j : ℤ) + (j : ℤ) ^ 2) / 2) *
        (1 / (1 - q)) ^ (t - j) := by
  have hx := congrArg (fun x : ℤ => q ^ x) (index_sum n a h hj ht)
  simp only [zpow_natCast, zpow_add₀ hq0.ne', pow_add] at hx
  have hv : 1 / (1 - q) ≠ 0 := by
    have : 0 < 1 - q := by linarith
    positivity
  have hy : (1 / (1 - q)) ^ (i - 1) * (1 / (1 - q)) ^ (t - (j + 1)) =
      (1 / (1 - q)) ^ ((i : ℤ) - 2) * (1 / (1 - q)) ^ (t - j) := by
    rw [← pow_add, ← zpow_natCast, ← zpow_natCast _ (t - j), ← zpow_add₀ hv]
    congr 1; omega
  rw [show q / (1 - q) = q * (1 / (1 - q)) by ring, mul_pow,
    show q ^ s / (1 - q) ^ (i - 1) = q ^ s * (1 / (1 - q)) ^ (i - 1) by rw [one_div_pow]; ring]
  calc
    _ = (q ^ s * q ^ ties s (i + 1) j * q ^ (a + 1) * q ^ (t - (j + 1)) *
        q ^ (n + (s + 1 - t) + 1)) *
        ((1 / (1 - q)) ^ (i - 1) * (1 / (1 - q)) ^ (t - (j + 1))) := by ring
    _ = _ := by rw [hy]; simp only [pow_add]; rw [hx]; ring

-- The summand at a fixed record position and shifted height.
def recordMass (q : ℝ) (i s : ℕ) :=
  (∏ r ∈ Icc 1 (i - 1), (1 - q ^ (s - r))) * (q ^ s / (1 - q) ^ (i - 1))

def DL (q : ℝ) (i s : ℕ) :=
  (1 / (1 - q)) ^ ((i : ℤ) - 2) * (∏ r ∈ Icc 1 (i - 1), (1 - q ^ (s - r))) *
    q ^ ((i : ℤ) * (i - 1) / 2 - i * (s : ℤ)) *
    ∑ t ∈ Icc (i + 2) (s + 1), ∑' w : Set.Ici (s + 1),
      ∑ j ∈ Icc (i + 1) (t - 1), ∑ v ∈ Icc j (s - 1),
        q ^ (j * (s : ℤ) + (w : ℕ) + v - ((j : ℤ) + (j : ℤ) ^ 2) / 2) *
          (1 / (1 - q)) ^ (t - j) * A q t j s v * B q t

include hq0 hq in
theorem left_eq {s i : ℕ} (hi : 1 ≤ i) (hs : i ≤ s) :
    recordMass q i s * left q (s + 1) (i + 1) (s + 1) = DL q i s := by
  have he : Icc (i + 1) (s + 1) = insert (i + 1) (Icc (i + 2) (s + 1)) := by
    ext; simp only [mem_Icc, mem_insert]; omega
  rw [left, he, sum_insert (by simp), Ico_self, show V q (s + 1) ∅ 0 = 0 by simp [V],
    zero_mul, zero_add, DL, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hit, hts⟩ := mem_Icc.mp ht
  rw [stop, ← tsum_mul_left, ← tsum_mul_left, from_nat, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [first_gap _ (show i + 1 ≤ t by omega) hts,
    show Ico (i + 1) t = Icc (i + 1) (t - 1) by ext; simp only [mem_Ico, mem_Icc]; omega,
    sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hij, hjt⟩ := mem_Icc.mp hj
  have hj' : j < t := by omega
  rw [mul_sum, sum_mul, mul_sum, mul_sum]
  refine sum_bij' (fun a _ => j + a) (fun v _ => v - j) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha; simp only [mem_Icc, mem_range] at ha ⊢
  all_goals try omega
  rw [after_gap hq hj' hts ha, B_eq hq0 hq, recordMass]
  have hw := weights hq0 hq n a hi hij hj' hts
  calc
    _ = (q ^ s / (1 - q) ^ (i - 1) * q ^ ties s (i + 1) j * q ^ (a + 1) *
          (q / (1 - q)) ^ (t - (j + 1)) * q ^ (n + (s + 1 - t) + 1)) *
          (∏ r ∈ Icc 1 (i - 1), (1 - q ^ (s - r))) * A q t j s (j + a) * U q := by ring
    _ = _ := by rw [hw]; ring

theorem DL_zero {s i : ℕ} (hs : s < i + 2) : DL q i s = 0 := by
  by_cases h : s = i + 1
  · subst s
    simp [DL]
  · simp [DL, Icc_eq_empty_of_lt (show s + 1 < i + 2 by omega)]

def DR (q : ℝ) (i s : ℕ) :=
  recordMass q i s *
    (↑((s - i + 1).choose 2) * ∑ m ∈ range s,
        q ^ m / (1 - q) ^ m * ∏ r ∈ Icc 1 m, Z q i s r +
      1 / (1 - q) ^ 2 * ∑ m ∈ Icc 1 (s - 1), ∑ j ∈ Icc 1 m,
        q ^ m / (1 - q) ^ (m - 1) * (∏ r ∈ (Icc 1 m).erase j, Z q i s r) * E q i s j)

-- Each summand is nonnegative by its combinatorial interpretation, even though
-- the closed forms for the right interval contain subtractions.
include hq0 hq in
theorem split_term (i a : ℕ) :
    let s := i + 1 + a
    0 ≤ DL q (i + 1) s ∧ 0 ≤ DR q (i + 1) s ∧
      DL q (i + 1) s + DR q (i + 1) s = pre q i a * W q (zone a) := by
  intro s
  have hi : 1 ≤ i + 1 := by omega
  have hs : i + 1 ≤ s := by omega
  have hp : recordMass q (i + 1) s = pre q i a := (pre_eq hq i a).symm
  have hu : 0 ≤ U q := tsum_nonneg (term_nn hq0 _)
  rw [← left_eq hq0 hq hi hs, DR, ← right_eq hq hs (hi.trans hs), hp]
  refine ⟨mul_nonneg (pre_nn hq0 _ _) ?_, mul_nonneg (pre_nn hq0 _ _) ?_, ?_⟩
  · exact sum_nonneg fun _ _ => mul_nonneg (V_nn hq0 _ _ le_rfl)
      (tsum_nonneg fun _ => mul_nonneg (by positivity) hu)
  · exact sum_nonneg fun _ _ => V_nn hq0 _ _ (by positivity)
  · rw [← mul_add, ← zone_split hq0 hq hi hs, show s - (i + 1) = a by omega]

theorem split_sum {f g : ℕ → ℝ} {x : ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : HasSum (fun n => f n + g n) x) : (∑' n, f n) + (∑' n, g n) = x := by
  have h₁ := h.summable.of_nonneg_of_le hf fun n => le_add_of_nonneg_right (hg n)
  have h₂ := h.summable.of_nonneg_of_le hg fun n => le_add_of_nonneg_left (hf n)
  exact (h₁.tsum_add h₂).symm.trans h.tsum_eq

theorem shift_DL (q : ℝ) (i : ℕ) :
    ∑' s : Set.Ici (i + 2), DL q i s = ∑' a : ℕ, DL q i (i + a) := by
  rw [from_nat, tsum_subtype_eq_of_support_subset (f := fun a : ℕ => DL q i (i + a))
    (s := Set.Ici 2) (by
      intro a ha
      change 2 ≤ a
      by_contra h
      exact ha (DL_zero (by omega))) |>.symm, from_nat]
  exact tsum_congr fun a => congrArg (DL q i) (Nat.add_assoc i 2 a)

include hq0 hq in
theorem generating :
    ∑' n : ℕ, (totalCompositionShade n : ℝ) * q ^ n =
      (∑' i : Set.Ici 1, ∑' s : Set.Ici ((i : ℕ) + 2), DL q i s) +
      ∑' i : Set.Ici 1, ∑' s : Set.Ici (i : ℕ), DR q i s := by
  rw [from_nat, from_nat 1 (fun i => ∑' s : Set.Ici (i : ℕ), DR q i s)]
  simp_rw [shift_DL, from_nat, Nat.add_comm 1]
  symm
  refine split_sum (fun i => tsum_nonneg fun a => (split_term hq0 hq i a).1)
    (fun i => tsum_nonneg fun a => (split_term hq0 hq i a).2.1) ?_
  refine (by_record hq0 hq).congr_fun fun i => ?_
  refine split_sum (fun a => (split_term hq0 hq i a).1) (fun a => (split_term hq0 hq i a).2.1) ?_
  refine (marked hq0 hq i 0).congr_fun fun a => ?_
  rw [ite_eq_left (Nat.zero_le _)]
  exact (split_term hq0 hq i a).2.2

end

end Shade

@[expose] public section

/-- **Generating function for the total shade of compositions.** Let $c(n)$ be the total
shade of the compositions of $n$, and let $q$ be a real number with $0 < q < 1/4$. For natural
numbers $i_2, i_3, s_1, s_3$ put
$$A_{i_2, i_3, s_1, s_3} = (s_1 - s_3) \prod_{i_3 < i < i_2} (1 - q^{s_1 - i + 1}) +
\sum_{i_3 < j < i_2} \Big( \prod_{i_3 < i < i_2, i \ne j} (1 - q^{s_1 - i + 1}) \Big)
\frac{j(q - 1) + q^{s_1 + 1 - j} + s_1 - q(1 + s_1)}{1 - q},$$
$$B_{i_2} = 1 + \sum_{m \ge 1} q^{-i_2 m - m(m - 1)/2} (1 - q)^{-m} q^{m(1 + 2 i_2 + m)/2},$$
and for natural numbers $i, j, s$ put
$$E_{i, j, s} = -1 - q^{1 - i - j + s} (-2 + i + j - s) + q^{2 - i - j + s} (-1 + i + j - s).$$
Let
$$D_L(q) = \sum_{i_1 \ge 1} \sum_{s_1 \ge i_1 + 2} \Big( \frac{1}{1 - q} \Big)^{i_1 - 2}
\Big( \prod_{r=1}^{i_1 - 1} (1 - q^{s_1 - r}) \Big) q^{i_1 (i_1 - 1)/2 - i_1 s_1}
\sum_{i_2 = i_1 + 2}^{s_1 + 1} \sum_{s_2 \ge s_1 + 1} \sum_{i_3 = i_1 + 1}^{i_2 - 1}
\sum_{s_3 = i_3}^{s_1 - 1} q^{i_3 s_1 + s_2 + s_3 - (i_3 + i_3^2)/2}
\Big( \frac{1}{1 - q} \Big)^{i_2 - i_3} A_{i_2, i_3, s_1, s_3} B_{i_2},$$
$$D_R(q) = \sum_{i \ge 1} \sum_{s \ge i} \Big( \prod_{r=1}^{i-1} (1 - q^{s - r}) \Big)
\frac{q^s}{(1 - q)^{i-1}} \Big( \binom{s - i + 1}{2} \sum_{m=0}^{s-1} \frac{q^m}{(1 - q)^m}
\prod_{r=1}^{m} (1 - q^{s + 1 - i - r}) +
\frac{1}{(1 - q)^2} \sum_{m=1}^{s-1} \sum_{j=1}^{m} \frac{q^m}{(1 - q)^{m-1}}
\Big( \prod_{1 \le r \le m, r \ne j} (1 - q^{s + 1 - i - r}) \Big) E_{i, j, s} \Big).$$
Then
$$\sum_{n \ge 0} c(n) q^n = D_L(q) + D_R(q).$$

Empty sums are $0$ and empty products are $1$; all exponents are integers and may be
negative. For $0 < q < 1/4$ all these series converge absolutely.

This is Theorem 1 of the paper with two corrected readings. In the paper's display for
$D_L(q)$ the outer double sum over $i_1, s_1$ (and the left-hand side $L(x, q, u)$) is
duplicated, a typesetting slip; reading it once reproduces the printed expansion
$2q^6 + 6q^7 + 24q^8 + \cdots$. In the display for $D_R(q)$ the product in the double sum
over $m, j$ runs over $r \ne j$, as in the paper's display (R) from which it is obtained by
setting $x = 1$; with the product over all $r$ as printed, the coefficient of $q^4$ in
$D_R(q)$ is $14$ instead of the printed $13$, and $D_L + D_R$ no longer matches the total
shade.

Source: Aubrey Blecher, Arnold Knopfmacher and Michael Mays, *Shade in Compositions of
Integers*, Journal of Integer Sequences 27 (2024), Article 24.5.6, Theorem 1
(`jis-2024-24.5.6-thm-1`). -/
theorem totalCompositionShade_generatingFunction {q : ℝ} (hq0 : 0 < q)
    (hq : q < 1 / 4) :
    let DL : ℝ :=
      ∑' i₁ : Set.Ici 1, ∑' s₁ : Set.Ici ((i₁ : ℕ) + 2),
        (1 / (1 - q)) ^ (((i₁ : ℕ) : ℤ) - 2) *
          (∏ r ∈ Finset.Icc 1 ((i₁ : ℕ) - 1), (1 - q ^ ((s₁ : ℕ) - r))) *
          q ^ ((((i₁ : ℕ) : ℤ) * ((i₁ : ℕ) - 1)) / 2 - (i₁ : ℕ) * (s₁ : ℕ)) *
        ∑ i₂ ∈ Finset.Icc ((i₁ : ℕ) + 2) ((s₁ : ℕ) + 1), ∑' s₂ : Set.Ici ((s₁ : ℕ) + 1),
          ∑ i₃ ∈ Finset.Icc ((i₁ : ℕ) + 1) (i₂ - 1), ∑ s₃ ∈ Finset.Icc i₃ ((s₁ : ℕ) - 1),
            q ^ ((i₃ : ℤ) * (s₁ : ℕ) + (s₂ : ℕ) + s₃ - ((i₃ : ℤ) + (i₃ : ℤ) ^ 2) / 2) *
              (1 / (1 - q)) ^ (i₂ - i₃) *
              (((s₁ : ℕ) - (s₃ : ℝ)) *
                  ∏ i ∈ Finset.Icc (i₃ + 1) (i₂ - 1), (1 - q ^ ((s₁ : ℕ) - i + 1)) +
                ∑ j ∈ Finset.Icc (i₃ + 1) (i₂ - 1),
                  (∏ i ∈ (Finset.Icc (i₃ + 1) (i₂ - 1)).erase j,
                      (1 - q ^ ((s₁ : ℕ) - i + 1))) *
                    ((j * (q - 1) + q ^ ((s₁ : ℕ) + 1 - j) + (s₁ : ℕ) -
                      q * (1 + (s₁ : ℕ))) / (1 - q))) *
              (1 + ∑' m : Set.Ici 1,
                q ^ (-((i₂ : ℤ) * (m : ℕ)) - (((m : ℕ) : ℤ) * ((m : ℕ) - 1)) / 2) *
                  (1 - q) ^ (-((m : ℕ) : ℤ)) *
                  q ^ ((((m : ℕ) : ℤ) * (1 + 2 * i₂ + (m : ℕ))) / 2))
    let DR : ℝ :=
      ∑' i : Set.Ici 1, ∑' s : Set.Ici (i : ℕ),
        (∏ r ∈ Finset.Icc 1 ((i : ℕ) - 1), (1 - q ^ ((s : ℕ) - r))) *
          (q ^ (s : ℕ) / (1 - q) ^ ((i : ℕ) - 1)) *
          ((((s : ℕ) - (i : ℕ) + 1).choose 2 : ℝ) *
              ∑ m ∈ Finset.range (s : ℕ),
                q ^ m / (1 - q) ^ m *
                  ∏ r ∈ Finset.Icc 1 m, (1 - q ^ (((s : ℕ) : ℤ) + 1 - (i : ℕ) - r)) +
            1 / (1 - q) ^ 2 *
              ∑ m ∈ Finset.Icc 1 ((s : ℕ) - 1), ∑ j ∈ Finset.Icc 1 m,
                q ^ m / (1 - q) ^ (m - 1) *
                  (∏ r ∈ (Finset.Icc 1 m).erase j,
                    (1 - q ^ (((s : ℕ) : ℤ) + 1 - (i : ℕ) - r))) *
                  (-1 - q ^ (1 - ((i : ℕ) : ℤ) - j + (s : ℕ)) *
                      (-2 + (i : ℕ) + j - (s : ℕ) : ℝ) +
                    q ^ (2 - ((i : ℕ) : ℤ) - j + (s : ℕ)) * (-1 + (i : ℕ) + j - (s : ℕ) : ℝ)))
    ∑' n : ℕ, (totalCompositionShade n : ℝ) * q ^ n = DL + DR :=
  Shade.generating hq0 hq

end

end MetaMathlibExt
