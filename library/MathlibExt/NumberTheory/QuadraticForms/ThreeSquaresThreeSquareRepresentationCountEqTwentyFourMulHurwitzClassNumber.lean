/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ThreeSquares
public import Mathlib.Data.Rat.Defs
import MathlibExt.NumberTheory.ArithmeticFunction.FourTriangularNumbers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauss's three-square formula for the residue class 3 modulo 8

`Nat.threeSquareRepresentationCount_eq_twenty_four_mul_hurwitzClassNumber` proves
$r_3(n) = 24 H(n)$ for positive $n$ congruent to $3$ modulo $8$.

Every coordinate is odd, so taking absolute values gives a factor of eight. We show that
$x^2 + y^2 + z^2$ and $xy + yz + zx$ represent $n$ equally often on positive odd triples.
After adding a fourth odd square, both counts at $8j + 4$ equal the divisor sum of $2j + 1$.
For squares this follows from Legendre's four-triangular-number theorem. For products
we pair off two families of quadruples. Induction then removes the fourth square.

Cyclic orbits of the product triples correspond to Gauss-reduced forms of discriminant
$-n$. Each orbit has size three times the Hurwitz weight, including the singleton orbits
where all three coordinates agree.
-/

namespace Nat

open Finset

private abbrev Triple := ℤ × ℤ × ℤ
private abbrev Quad := ℤ × Triple

-- Compare the families with square terms (y - r)² and (y + r)².
-- Subtracting 2y from a changes the first equation into the second.
private def quads (m : ℕ) (s : ℤ) : Finset Quad :=
  let I := Icc (1 : ℤ) (4 * m)
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun ⟨y, r, a, b⟩ =>
    y % 2 = 1 ∧ r % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      (y - s * r) ^ 2 + 2 * (a * r + b * y) = 4 * m

private lemma mem_quads {m : ℕ} {s y r a b : ℤ} :
    (y, r, a, b) ∈ quads m s ↔
      0 < y ∧ 0 < r ∧ 0 < a ∧ 0 < b ∧
      y % 2 = 1 ∧ r % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      (y - s * r) ^ 2 + 2 * (a * r + b * y) = 4 * m := by
  simp only [quads, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨hy, hr, ha, hb, h⟩
    refine ⟨?_, h⟩
    have he := h.2.2.2.2
    have := sq_nonneg (y - s * r)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ r by omega) ha.le
    have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hr.le
    have := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hb.le
    have := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) hy.le
    simp only [one_mul, mul_one] at *
    omega

-- Transfer the quotient from one odd coordinate to another.
private lemma transfer {u v d h : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hd : 0 < d) (hh : v < h) (uo : u % 2 = 1) (vo : v % 2 = 1)
    (de : d % 2 = 0) (he : h % 2 = 0) :
    let w := v + h * (u / d)
    0 < u % d ∧ u % d < d ∧ 0 < w ∧ u % d % 2 = 1 ∧ w % 2 = 1 ∧
      w % h = v ∧ u % d + d * (w / h) = u ∧
      u % d * h + w * d = u * h + v * d := by
  have e := Int.emod_add_mul_ediv u d
  have ed : d * (u / d) % 2 = 0 := by rw [Int.mul_emod, de]; simp
  have eh : h * (u / d) % 2 = 0 := by rw [Int.mul_emod, he]; simp
  have := Int.emod_nonneg u hd.ne'
  have := Int.emod_lt_of_pos u hd
  have := mul_nonneg (show 0 ≤ h by omega) (Int.ediv_nonneg hu.le hd.le)
  dsimp only
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hv.le hh,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hv.le hh, zero_add]
  refine ⟨by omega, by omega, by omega, by omega, by omega, rfl, e, ?_⟩
  linear_combination h * e

-- In the region y < r, set d = r - y and h = a + b. The equation becomes
-- d² + 2(ad + yh) = 4m. Transferring the quotient of y by d exchanges the
-- constraints 0 < a < h and 0 < y < d while preserving ad + yh.
private lemma cancelHalf (m : ℕ) :
    #{q ∈ quads m 1 | q.1 < q.2.1} =
      #{q ∈ quads m (-1) | q.2.2.1 < q.2.2.2} := by
  refine card_bij'
    (fun ⟨y, r, a, b⟩ _ =>
      let u := y % (r - y)
      let v := a + (a + b) * (y / (r - y))
      (u, r - y - u, v, v + (a + b)))
    (fun ⟨y, r, a, b⟩ _ =>
      let u := a % (b - a)
      let v := y + (y + r) * (a / (b - a))
      (v, v + (y + r), u, b - a - u)) ?_ ?_ ?_ ?_
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, one_mul, neg_one_mul] at h ⊢
    obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, lt⟩ := h
    obtain ⟨p, q, t, i, j, _, _, f⟩ := transfer (d := r - y) (h := a + b) hy ha
      (by omega) (by omega) yo ao (by omega) (by omega)
    refine ⟨⟨p, by omega, t, by omega, i, by omega, j, by omega, ?_⟩, by omega⟩
    linear_combination e + 2 * f
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, one_mul, neg_one_mul] at h ⊢
    obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, lt⟩ := h
    obtain ⟨p, q, t, i, j, _, _, f⟩ := transfer (d := b - a) (h := y + r) ha hy
      (by omega) (by omega) ao yo (by omega) (by omega)
    refine ⟨⟨t, by omega, p, by omega, j, by omega, i, by omega, ?_⟩, by omega⟩
    linear_combination e + 2 * f
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, lt⟩ := h
    obtain ⟨_, _, _, _, _, i, j, _⟩ := transfer (d := r - y) (h := a + b) hy ha
      (by omega) (by omega) yo ao (by omega) (by omega)
    rw [add_sub_cancel_left, add_sub_cancel, i, j]
    omega
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, lt⟩ := h
    obtain ⟨_, _, _, _, _, i, j, _⟩ := transfer (d := b - a) (h := y + r) ha hy
      (by omega) (by omega) ao yo (by omega) (by omega)
    rw [add_sub_cancel_left, add_sub_cancel, i, j]
    omega

private lemma countFibers {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (g : α → β) (hg : ∀ x ∈ S, g x ∈ T) (f : β → ℕ)
    (hf : ∀ y ∈ T, #{x ∈ S | g x = y} = f y) :
    #S = ∑ y ∈ T, f y :=
  (card_eq_sum_card_fiberwise hg).trans (sum_congr rfl hf)

-- When y = r, the equation is m = yd with d = (a + b)/2. There are d ways
-- to write 2d as an ordered sum of two positive odd numbers.
private lemma diagonal (m : ℕ) (hm : m % 2 = 1) :
    #{q ∈ quads m 1 | q.1 = q.2.1} = ∑ d ∈ m.divisors, d := by
  refine countFibers (fun q => ((q.2.2.1 + q.2.2.2) / 2).toNat) ?_ _ ?_
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, one_mul] at h
    obtain ⟨⟨hy, _, ha, hb, _, _, ao, bo, e⟩, rfl⟩ := h
    refine mem_divisors.mpr ⟨⟨y.toNat, ?_⟩, by omega⟩
    have eq : 2 * (↑((a + b) / 2).toNat : ℤ) = a + b := by omega
    have hh : (m : ℤ) = ↑((a + b) / 2).toNat * (y.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hy.le]
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination -e - 2 * y * eq
    exact_mod_cast hh
  intro d hd
  obtain ⟨⟨k, hk⟩, hn⟩ := mem_divisors.mp hd
  have ko : k % 2 = 1 := by
    rw [hk, Nat.mul_mod] at hm
    by_contra! h
    rw [show k % 2 = 0 by omega] at hm
    simp at hm
  have eq : (m : ℤ) = d * (k : ℤ) := by exact_mod_cast hk
  conv_rhs => rw [← card_range d]
  symm
  refine card_bij' (fun i _ => ((k : ℤ), k, 2 * i + 1, 2 * (d : ℤ) - 2 * i - 1))
    (fun q _ => (q.2.2.1 / 2).toNat) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_quads, mem_range] at hi ⊢
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩, trivial⟩, by omega⟩
    rw [eq]
    ring
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, mem_range] at h ⊢
    omega
  · intro i _
    dsimp
    omega
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨⟨hy, _, ha, hb, _, _, ao, bo, e⟩, rfl⟩, hd⟩ := h
    have he : a + b = 2 * (d : ℤ) := by omega
    have dd : d ≠ 0 := by rintro rfl; simp_all
    have : (k : ℤ) = y := by
      apply mul_left_cancel₀ (show (4 : ℤ) * d ≠ 0 by positivity)
      linear_combination -e + 2 * y * he - 4 * eq
    omega

private lemma splitCount (S : Finset Quad) (f g : Quad → ℤ)
    (hs : ∀ y r a b, (y, r, a, b) ∈ S → (r, y, b, a) ∈ S)
    (hf : ∀ y r a b, f (y, r, a, b) = g (r, y, b, a)) :
    #S = 2 * #{q ∈ S | f q < g q} + #{q ∈ S | f q = g q} := by
  have h : #{q ∈ S | f q < g q} = #{q ∈ S | g q < f q} := by
    refine card_bij' (fun ⟨y, r, a, b⟩ _ => (r, y, b, a)) (fun ⟨y, r, a, b⟩ _ => (r, y, b, a))
      ?_ ?_ (by rintro ⟨_, _, _, _⟩ _; rfl) (by rintro ⟨_, _, _, _⟩ _; rfl)
    all_goals
      rintro ⟨y, r, a, b⟩ h
      obtain ⟨hm, hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hs _ _ _ _ hm, by rw [hf r y b a, ← hf y r a b]; exact hl⟩
  have k : #S = #{q ∈ S | f q < g q} + #{q ∈ S | g q < f q} +
      #{q ∈ S | f q = g q} := by
    have cc (s : Finset Quad) : #s = ∑ _ ∈ s, (1 : ℕ) := by simp
    simp only [cc, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by split_ifs <;> omega
  omega

private lemma swapQuads {m : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (y r a b : ℤ)
    (h : (y, r, a, b) ∈ quads m s) : (r, y, b, a) ∈ quads m s := by
  rw [mem_quads] at h ⊢
  obtain ⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩ := h
  refine ⟨hr, hy, hb, ha, ro, yo, bo, ao, ?_⟩
  rcases hs with rfl | rfl <;> linear_combination e

-- Symmetry and the preceding bijection cancel all off-diagonal terms.
-- The second diagonal a = b would force m = t(t + a) to be even.
private lemma countQuads (m : ℕ) (hm : m % 2 = 1) :
    #{q ∈ quads m 1 | q.2.2.1 < 2 * q.1} = ∑ d ∈ m.divisors, d := by
  have h₁ := splitCount (quads m 1) (·.1) (·.2.1) (swapQuads (.inl rfl)) (by intros; rfl)
  have h₂ := splitCount (quads m (-1)) (·.2.2.1) (·.2.2.2) (swapQuads (.inr rfl))
    (by intros; rfl)
  have h₃ : #{q ∈ quads m (-1) | q.2.2.1 = q.2.2.2} = 0 := by
    rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads] at h
    obtain ⟨⟨_, _, _, _, yo, ro, ao, _, e⟩, rfl⟩ := h
    let t := (y + r) / 2
    have ht : y + r = 2 * t := by dsimp [t]; omega
    have he : (m : ℤ) = t * (t + a) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination -e + (y + r + 2 * t + 2 * a) * ht
    have hh := congrArg (· % 2) he
    rw [Int.mul_emod t] at hh
    rcases show t % 2 = 0 ∨ (t + a) % 2 = 0 by omega with h | h <;>
      rw [h] at hh <;> simp at hh <;> omega
  have h₄ : #{q ∈ quads m 1 | ¬ q.2.2.1 < 2 * q.1} = #(quads m (-1)) := by
    refine card_bij' (fun ⟨y, r, a, b⟩ _ => (y, r, a - 2 * y, b))
      (fun ⟨y, r, a, b⟩ _ => (y, r, a + 2 * y, b)) ?_ ?_ ?_ ?_
    · rintro ⟨y, r, a, b⟩ h
      simp only [mem_filter, mem_quads] at h ⊢
      obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, l⟩ := h
      refine ⟨hy, hr, by omega, hb, yo, ro, by omega, bo, ?_⟩
      linear_combination e
    · rintro ⟨y, r, a, b⟩ h
      simp only [mem_filter, mem_quads] at h ⊢
      obtain ⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩ := h
      refine ⟨⟨hy, hr, by omega, hb, yo, ro, by omega, bo, ?_⟩, by omega⟩
      linear_combination e
    · rintro ⟨y, r, a, b⟩ _
      simp
    · rintro ⟨y, r, a, b⟩ _
      simp
  rw [h₃] at h₂
  rw [cancelHalf, diagonal m hm] at h₁
  have := card_filter_add_card_filter_not (s := quads m 1) (fun q => q.2.2.1 < 2 * q.1)
  omega

-- The same convolution argument will apply to both ternary forms.
-- The flag is true for squares and false for pairwise products.
private def form (k : Bool) (a b c : ℤ) :=
  if k then a ^ 2 + b ^ 2 + c ^ 2 else a * b + b * c + c * a

private lemma lower (k : Bool) {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + b + c ≤ form k a b c := by
  have ha' : 1 ≤ a := ha
  have hb' : 1 ≤ b := hb
  have hc' : 1 ≤ c := hc
  cases k <;> simp only [form, Bool.false_eq_true, ↓reduceIte] <;> nlinarith

private def triples (k : Bool) (n : ℤ) : Finset Triple :=
  let I := Icc (1 : ℤ) n
  (I ×ˢ I ×ˢ I).filter fun ⟨a, b, c⟩ =>
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ form k a b c = n

private lemma mem_triples {k : Bool} {n a b c : ℤ} :
    (a, b, c) ∈ triples k n ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ form k a b c = n := by
  simp only [triples, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨ha, hb, hc, h⟩
    have := lower k ha hb hc
    omega

private def four (k : Bool) (n : ℤ) : Finset Quad :=
  let I := Icc (1 : ℤ) n
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun ⟨d, a, b, c⟩ =>
    d % 2 = 1 ∧ (a, b, c) ∈ triples k (n - d ^ 2)

private lemma mem_four {k : Bool} {n d a b c : ℤ} :
    (d, a, b, c) ∈ four k n ↔
      0 < d ∧ d % 2 = 1 ∧ (a, b, c) ∈ triples k (n - d ^ 2) := by
  simp only [four, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => ⟨by omega, h.2⟩
  · rintro ⟨hd, ho, h⟩
    refine ⟨?_, ho, h⟩
    obtain ⟨ha, hb, hc, _, _, _, e⟩ := mem_triples.mp h
    have := lower k ha hb hc
    have : d ≤ d ^ 2 := by nlinarith [show 1 ≤ d from hd]
    omega

private lemma oddSq {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, h | h⟩ : ∃ k, a = 4 * k + 1 ∨ a = 4 * k - 1 := ⟨(a + 1) / 4, by omega⟩
  all_goals rw [h]; ring_nf; omega

private lemma sameMod {a b c : ℤ} (ao : a % 2 = 1) (bo : b % 2 = 1)
    (co : c % 2 = 1) (hn : (a * b + b * c + c * a) % 8 = 3) : (a + c) % 4 = 2 := by
  have e : (a + b) * (a + c) = a ^ 2 + (a * b + b * c + c * a) := by ring
  have := oddSq ao
  by_contra hh
  obtain ⟨s, hs⟩ : ∃ s, a + b = 2 * s := ⟨(a + b) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, a + c = 4 * t := ⟨(a + c) / 4, by omega⟩
  rw [hs, ht, show 2 * s * (4 * t) = 8 * (s * t) by ring] at e
  omega

-- Complete the square with c = 2y - a. The remaining square is (y - r - a)².
-- The sign of y - r - a tells us whether to exchange a and c.
private lemma productsFour (m : ℕ) (hm : m % 2 = 1) :
    #(four false (4 * m)) = ∑ d ∈ m.divisors, d := by
  rw [← countQuads m hm]
  symm
  refine card_bij'
    (fun ⟨y, r, a, b⟩ _ =>
      if 0 < y - r - a then (y - r - a, a, b, 2 * y - a) else (a + r - y, 2 * y - a, b, a))
    (fun ⟨d, a, b, c⟩ _ =>
      let y := (a + c) / 2
      if a + d < y then (y, y - a - d, a, b) else (y, a + d - y, c, b)) ?_ ?_ ?_ ?_
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads] at h
    obtain ⟨⟨hy, hr, ha, hb, yo, ro, ao, bo, e⟩, l⟩ := h
    dsimp only
    split <;> rw [mem_four, mem_triples] <;>
      refine ⟨by omega, by omega, by omega, hb, by omega, by omega, bo, by omega, ?_⟩ <;>
      simp only [form, Bool.false_eq_true, ↓reduceIte] <;> linear_combination e
  · rintro ⟨d, a, b, c⟩ h
    rw [mem_four, mem_triples] at h
    obtain ⟨hd, do', ha, hb, hc, ao, bo, co, e⟩ := h
    change a * b + b * c + c * a = _ at e
    have := oddSq do'
    have := sameMod ao bo co (by omega)
    dsimp only
    generalize hy : (a + c) / 2 = y
    have eq : c = 2 * y - a := by omega
    subst c
    split <;> rw [mem_filter, mem_quads] <;>
      refine ⟨⟨by omega, by omega, by omega, hb, by omega, by omega, by omega,
        bo, ?_⟩, by dsimp; omega⟩ <;> linear_combination e
  · rintro ⟨y, r, a, b⟩ h
    simp only [mem_filter, mem_quads] at h
    dsimp only
    split <;> dsimp only <;> split <;>
      simp only [Prod.mk.injEq, and_true] <;> omega
  · rintro ⟨d, a, b, c⟩ h
    rw [mem_four, mem_triples] at h
    obtain ⟨hd, do', ha, hb, hc, ao, bo, co, e⟩ := h
    change a * b + b * c + c * a = _ at e
    have := oddSq do'
    have := sameMod ao bo co (by omega)
    dsimp only
    split <;> dsimp only <;> split <;>
      simp only [Prod.mk.injEq, and_true, true_and] <;> omega

-- The substitution u ↦ 2u + 1 turns the triangular sum into a sum of odd squares.
private lemma triSq (i : ℕ) :
    (2 * (i : ℤ) + 1) ^ 2 = 8 * (↑(i * (i + 1) / 2) : ℤ) + 1 ∧
      i ≤ i * (i + 1) / 2 := by
  have he : i * (i + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases show i % 2 = 0 ∨ (i + 1) % 2 = 0 by omega with h | h <;> rw [h] <;> simp
  have eq : (i : ℤ) * (i + 1) = 2 * ↑(i * (i + 1) / 2) := by
    exact_mod_cast (show i * (i + 1) = 2 * (i * (i + 1) / 2) by omega)
  refine ⟨by linear_combination 4 * eq, ?_⟩
  have : 2 * i ≤ i * (i + 1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) i]
  omega

private lemma squareSum (j i k l m : ℕ) :
    (2 * (i : ℤ) + 1) ^ 2 + ((2 * (k : ℤ) + 1) ^ 2 + (2 * (l : ℤ) + 1) ^ 2 +
      (2 * (m : ℤ) + 1) ^ 2) = 4 * ↑(2 * j + 1 : ℕ) ↔
    i * (i + 1) / 2 + k * (k + 1) / 2 + l * (l + 1) / 2 + m * (m + 1) / 2 = j := by
  rw [(triSq i).1, (triSq k).1, (triSq l).1, (triSq m).1]
  omega

private lemma oddIndex (z : ℤ) (hz : 0 < z) (ho : z % 2 = 1) :
    ∃ i : ℕ, z = 2 * (i : ℤ) + 1 :=
  ⟨(z / 2).toNat, by omega⟩

private lemma squaresFour (j : ℕ) :
    #(four true (4 * ↑(2 * j + 1 : ℕ))) = ∑ d ∈ (2 * j + 1).divisors, d := by
  rw [← MetaMathlibExt.four_triangular_numbers_eq_divisor_sum, Fintype.card_subtype]
  symm
  refine card_bij (fun t _ => (2 * ((t 0).val : ℤ) + 1, 2 * ((t 1).val : ℤ) + 1,
    2 * ((t 2).val : ℤ) + 1, 2 * ((t 3).val : ℤ) + 1)) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_four] at ht
    rw [mem_four, mem_triples]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩
    have he := (squareSum j _ _ _ _).mpr ht
    simp only [form, ↓reduceIte]
    omega
  · intro s _ t _ h
    simp only [Prod.mk.injEq] at h
    funext i
    apply Fin.ext
    fin_cases i <;> simp <;> omega
  · rintro ⟨d, a, b, c⟩ h
    rw [mem_four, mem_triples] at h
    obtain ⟨hd, od, ha, hb, hc, oa, ob, oc, e⟩ := h
    obtain ⟨i, rfl⟩ := oddIndex _ hd od
    obtain ⟨k, rfl⟩ := oddIndex _ ha oa
    obtain ⟨l, rfl⟩ := oddIndex _ hb ob
    obtain ⟨m, rfl⟩ := oddIndex _ hc oc
    simp only [form, ↓reduceIte] at e
    have he := (squareSum j i k l m).mp (by omega)
    have := (triSq i).2
    have := (triSq k).2
    have := (triSq l).2
    have := (triSq m).2
    refine ⟨![⟨i, by omega⟩, ⟨k, by omega⟩, ⟨l, by omega⟩, ⟨m, by omega⟩], ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_four]
    exact he

private def oddRange (n : ℤ) : Finset ℤ :=
  {d ∈ Icc 1 n | d % 2 = 1}

private lemma fourSum (k : Bool) (n : ℤ) :
    #(four k n) = ∑ d ∈ oddRange n, #(triples k (n - d ^ 2)) := by
  refine countFibers Prod.fst ?_ _ ?_
  · rintro ⟨d, a, b, c⟩ h
    simp only [four, oddRange, mem_filter, mem_product] at h ⊢
    exact ⟨h.1.1, h.2.1⟩
  intro d hd
  simp only [oddRange, mem_filter, mem_Icc] at hd
  obtain ⟨⟨hle, _⟩, ho⟩ := hd
  symm
  refine card_bij (fun t _ => (d, t)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    exact mem_filter.mpr ⟨mem_four.mpr ⟨by omega, ho, h⟩, rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨e, a, b, c⟩ h
    simp only [mem_filter, mem_four] at h
    obtain ⟨⟨_, _, ht⟩, rfl⟩ := h
    exact ⟨_, ht, rfl⟩

-- Cancel the common convolution with odd squares, starting with the term d = 1.
private lemma triplesEq (n : ℤ) (hn : n % 8 = 3) :
    #(triples true n) = #(triples false n) := by
  induction r : n.toNat using Nat.strong_induction_on generalizing n with
  | ind u ih =>
    by_cases hp : 0 < n
    · let j := (n / 8).toNat
      have he : 4 * (↑(2 * j + 1 : ℕ) : ℤ) = n + 1 := by dsimp [j]; omega
      have hs := (squaresFour j).trans (productsFour (2 * j + 1) (by omega)).symm
      rw [he, fourSum, fourSum] at hs
      have h1 : (1 : ℤ) ∈ oddRange (n + 1) := by
        simp only [oddRange, mem_filter, mem_Icc]
        omega
      rw [← sum_erase_add _ _ h1, ← sum_erase_add _ (fun d => #(triples false (n + 1 - d ^ 2))) h1]
        at hs
      have ht : ∑ d ∈ (oddRange (n + 1)).erase 1, #(triples true (n + 1 - d ^ 2)) =
          ∑ d ∈ (oddRange (n + 1)).erase 1, #(triples false (n + 1 - d ^ 2)) := by
        refine sum_congr rfl ?_
        intro d hd
        simp only [mem_erase, oddRange, mem_filter, mem_Icc] at hd
        have := oddSq hd.2.2
        have : 1 < d ^ 2 := by nlinarith [show 2 ≤ d by omega]
        exact ih _ (by omega) _ (by omega) rfl
      rw [ht, one_pow, add_sub_cancel_right] at hs
      exact Nat.add_left_cancel hs
    · simp [triples, Icc_eq_empty_of_lt (show n < 1 by omega)]

private lemma sqResidue (z : ℤ) :
    (z % 2 = 1 ∧ z ^ 2 % 8 = 1) ∨ z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 4 := by
  by_cases ho : z % 2 = 1
  · exact Or.inl ⟨ho, oddSq ho⟩
  obtain ⟨k, h | h⟩ : ∃ k, z = 4 * k ∨ z = 4 * k + 2 := ⟨z / 4, by omega⟩
  all_goals right; rw [h]; ring_nf; omega

private def signed (s : Bool) (x : ℤ) : ℤ := if s then x else -x

private lemma signedSq (s : Bool) (x : ℤ) : (signed s x) ^ 2 = x ^ 2 := by
  cases s <;> simp [signed]

private lemma recoverSign (s : Bool) {x : ℤ} (hx : 0 < x) :
    decide (0 < signed s x) = s ∧ |signed s x| = x := by
  cases s <;> simp [signed, hx, hx.le, abs_of_pos hx]

private lemma recoverInt (x : ℤ) : signed (decide (0 < x)) |x| = x := by
  by_cases hx : 0 < x
  · simp [signed, hx, abs_of_pos hx]
  · simp [signed, hx, abs_of_nonpos (le_of_not_gt hx)]

private lemma signedCount (n : ℕ) (hn : n % 8 = 3) :
    threeSquareRepresentationCount n = 8 * #(triples true n) := by
  have h8 : #(univ : Finset (Bool × Bool × Bool)) = 8 := by simp
  unfold threeSquareRepresentationCount
  rw [← h8, ← card_product]
  symm
  refine card_bij'
    (fun ⟨⟨s, t, u⟩, x, y, z⟩ _ => ((signed s x, signed t y), signed u z))
    (fun ⟨⟨x, y⟩, z⟩ _ =>
      ((decide (0 < x), decide (0 < y), decide (0 < z)), |x|, |y|, |z|)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨s, t, u⟩, x, y, z⟩ h
    obtain ⟨hx, hy, hz, _, _, _, he⟩ := mem_triples.mp (mem_product.mp h).2
    have := lower true hx hy hz
    simp only [mem_filter, mem_product, mem_Icc, ← abs_le, (recoverSign s hx).2,
      (recoverSign t hy).2, (recoverSign u hz).2, signedSq]
    exact ⟨by omega, he⟩
  · rintro ⟨⟨x, y⟩, z⟩ h
    have he : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := (mem_filter.mp h).2
    have ha (v : ℤ) : |v| ^ 2 = v ^ 2 := by
      rw [← signedSq (decide (0 < v)), recoverInt]
    rw [← ha x, ← ha y, ← ha z] at he
    have ho : |x| % 2 = 1 ∧ |y| % 2 = 1 ∧ |z| % 2 = 1 := by
      have := sqResidue |x|
      have := sqResidue |y|
      have := sqResidue |z|
      omega
    have := abs_nonneg x
    have := abs_nonneg y
    have := abs_nonneg z
    exact mem_product.mpr ⟨mem_univ _, mem_triples.mpr ⟨by omega, by omega, by omega,
      ho.1, ho.2.1, ho.2.2, he⟩⟩
  · rintro ⟨⟨s, t, u⟩, x, y, z⟩ h
    obtain ⟨hx, hy, hz, _⟩ := mem_triples.mp (mem_product.mp h).2
    simp only [(recoverSign s hx).1, (recoverSign s hx).2, (recoverSign t hy).1,
      (recoverSign t hy).2, (recoverSign u hz).1, (recoverSign u hz).2]
  · rintro ⟨⟨x, y⟩, z⟩ _
    simp only [recoverInt]

-- For a repeated minimum, put both copies first. Otherwise put the minimum first.
private abbrev firstInOrbit (t : Triple) : Prop :=
  t.1 ≤ t.2.1 ∧ (t.1 < t.2.2 ∨ t.1 = t.2.1 ∧ t.2.1 = t.2.2)

private def orbitSize (t : Triple) : ℕ :=
  if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then 1 else 3

private def rotate (t : Triple) : Triple := (t.2.1, t.2.2, t.1)

private lemma rotateMem {n : ℤ} (t : Triple) (h : t ∈ triples false n) :
    rotate t ∈ triples false n := by
  rcases t with ⟨x, y, z⟩
  obtain ⟨hx, hy, hz, ox, oy, oz, e⟩ := mem_triples.mp h
  refine mem_triples.mpr ⟨hy, hz, hx, oy, oz, ox, ?_⟩
  change x * y + y * z + z * x = n at e
  change y * z + z * x + x * y = n
  linear_combination e

private lemma rotateSum (n : ℤ) (f : Triple → ℕ) :
    ∑ t ∈ triples false n, f t = ∑ t ∈ triples false n, f (rotate t) := by
  symm
  refine sum_bij' (fun t _ => rotate t) (fun t _ => rotate (rotate t))
    rotateMem (fun t h => rotateMem _ (rotateMem t h)) ?_ ?_ ?_
  all_goals intros; rfl

private def representatives (n : ℤ) : Finset Triple :=
  (triples false n).filter firstInOrbit

private lemma countOrbits (n : ℤ) :
    #(triples false n) = ∑ t ∈ representatives n, orbitSize t := by
  let f : Triple → ℕ := fun t => if firstInOrbit t then orbitSize t else 0
  have hc (t : Triple) : f t + f (rotate t) + f (rotate (rotate t)) = 3 := by
    rcases t with ⟨x, y, z⟩
    simp only [f, firstInOrbit, orbitSize, rotate]
    split_ifs <;> first | rfl | omega
  have he : ∑ t ∈ triples false n, (f t + f (rotate t) + f (rotate (rotate t))) =
      ∑ _ ∈ triples false n, 3 := sum_congr rfl fun t _ => hc t
  rw [sum_add_distrib, sum_add_distrib, ← rotateSum n (fun t => f (rotate t)),
    ← rotateSum n f, sum_const, smul_eq_mul] at he
  rw [representatives, sum_filter]
  change _ = ∑ t ∈ triples false n, f t
  omega

-- The pair (a, b) determines c when the discriminant is fixed.
private def third (n : ℕ) (a b : ℤ) : ℤ := (n + b ^ 2) / (4 * a)

private instance instDecidableReduced (a b c : ℤ) :
    Decidable (BinaryQuadraticForm.IsGaussReduced a b c) := by
  unfold BinaryQuadraticForm.IsGaussReduced
  infer_instance

private def reducedPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc 1 (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ)).filter fun p =>
    discrim p.1 p.2 (third n p.1 p.2) = -(n : ℤ) ∧
      BinaryQuadraticForm.IsGaussReduced p.1 p.2 (third n p.1 p.2)

private def weight (n : ℕ) (p : ℤ × ℤ) : ℚ :=
  if p.2 = 0 ∧ p.1 = third n p.1 p.2 then 1 / 2
  else if p.2 = p.1 ∧ p.1 = third n p.1 p.2 then 1 / 3
  else 1

private lemma classSum (n : ℕ) (hn : 0 < n) (h : n % 8 = 3) :
    hurwitzClassNumber n = ∑ p ∈ reducedPairs n, weight n p := by
  unfold hurwitzClassNumber
  rw [ite_eq_right hn.ne', ite_eq_right (show ¬ (n % 4 = 1 ∨ n % 4 = 2) by omega)]
  rfl

private lemma sortedForm {n : ℕ} {x y z b : ℤ} (ht : (x, y, z) ∈ triples false n)
    (hxy : x ≤ y) (hyz : y ≤ z) (hb : b = x ∨ b = -x ∧ x < y ∧ y < z) :
    ((x + y) / 2, b) ∈ reducedPairs n ∧ third n ((x + y) / 2) b = (x + z) / 2 := by
  obtain ⟨hx, hy, hz, ox, oy, oz, e⟩ := mem_triples.mp ht
  have hl := lower false hx hy hz
  rw [e] at hl
  change x * y + y * z + z * x = (n : ℤ) at e
  let a := (x + y) / 2
  let c := (x + z) / 2
  have ha : 2 * a = x + y := by dsimp [a]; omega
  have hc : 2 * c = x + z := by dsimp [c]; omega
  have hs : b ^ 2 = x ^ 2 := by
    rcases hb with rfl | ⟨rfl, _⟩ <;> simp
  have he : (n : ℤ) + b ^ 2 = 4 * a * c := by
    rw [hs, ← e, show 4 * a * c = 2 * a * (2 * c) by ring, ha, hc]
    ring
  have hd : discrim a b c = -(n : ℤ) := by unfold discrim; omega
  have hq : third n a b = c := by
    rw [third, he, Int.mul_ediv_cancel_left _ (by omega)]
  change (a, b) ∈ reducedPairs n ∧ third n a b = c
  simp only [reducedPairs, mem_filter, mem_product, mem_Icc, hq]
  refine ⟨⟨by omega, hd, BinaryQuadraticForm.IsGaussReduced.mk (by omega)
    (by omega) (abs_le.mpr (by omega)) (by omega) ?_⟩, trivial⟩
  intro h
  rcases hb with rfl | ⟨rfl, _, _⟩
  · exact hx.le
  · rw [abs_neg, abs_of_pos hx] at h
    omega

-- After choosing the least entry x, sort the other entries and record their
-- original order by the sign of b. A tie forces b positive, as reduction requires.
private def toPair (t : Triple) : ℤ × ℤ :=
  if t.2.1 ≤ t.2.2 then ((t.1 + t.2.1) / 2, t.1) else ((t.1 + t.2.2) / 2, -t.1)

private def toTriple (n : ℕ) (p : ℤ × ℤ) : Triple :=
  let a := p.1
  let b := p.2
  let c := third n a b
  if 0 ≤ b then (b, 2 * a - b, 2 * c - b) else (-b, 2 * c + b, 2 * a + b)

private lemma pairOfRep {n : ℕ} (t : Triple) (ht : t ∈ representatives n) :
    toPair t ∈ reducedPairs n ∧ toTriple n (toPair t) = t ∧
      (orbitSize t : ℚ) = 3 * weight n (toPair t) := by
  rcases t with ⟨x, y, z⟩
  obtain ⟨hm, ho⟩ := mem_filter.mp ht
  obtain ⟨hx, hy, hz, ox, oy, oz, e⟩ := mem_triples.mp hm
  simp only [firstInOrbit] at ho
  simp only [toPair]
  split
  · rename_i hl
    obtain ⟨hp, hq⟩ := sortedForm (b := x) hm ho.1 hl (.inl rfl)
    refine ⟨hp, ?_, ?_⟩
    · simp only [toTriple, hq, ite_eq_left hx.le, Prod.mk.injEq]
      exact ⟨trivial, by omega⟩
    · simp only [orbitSize, weight, hq]
      split_ifs <;> first | omega | norm_num
  · have hm' : (x, z, y) ∈ triples false n := by
      refine mem_triples.mpr ⟨hx, hz, hy, ox, oz, oy, ?_⟩
      simp only [form, Bool.false_eq_true, ↓reduceIte] at e ⊢
      linear_combination e
    obtain ⟨hp, hq⟩ := sortedForm (b := -x) hm' (by omega) (by omega) (.inr (by omega))
    refine ⟨hp, ?_, ?_⟩
    · simp only [toTriple, hq, ite_eq_right (show ¬ 0 ≤ -x by omega), Prod.mk.injEq]
      omega
    · simp only [orbitSize, weight, hq]
      split_ifs <;> first | omega | norm_num

private lemma repOfPair {n : ℕ} (hn : n % 8 = 3) (p : ℤ × ℤ) (hp : p ∈ reducedPairs n) :
    toTriple n p ∈ representatives n ∧ toPair (toTriple n p) = p := by
  rcases p with ⟨a, b⟩
  dsimp only [toTriple]
  set c := third n a b
  obtain ⟨_, hd, hr⟩ := mem_filter.mp hp
  change discrim a b c = -(n : ℤ) at hd
  change BinaryQuadraticForm.IsGaussReduced a b c at hr
  have hl := hr.loose_bounds
  have hac := hr.le
  rw [discrim, mul_assoc] at hd
  have ob : b % 2 = 1 := by
    have := sqResidue b
    omega
  split
  · refine ⟨mem_filter.mpr ⟨mem_triples.mpr ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩, ?_⟩, ?_⟩
    · simp only [form, Bool.false_eq_true, ↓reduceIte]
      linear_combination -hd
    · simp only [firstInOrbit]
      omega
    · simp only [toPair, ite_eq_left (show 2 * a - b ≤ 2 * c - b by omega), Prod.mk.injEq]
      exact ⟨by omega, trivial⟩
  · have hb : |b| ≠ a ∧ a ≠ c := by
      constructor
      · intro he
        have := hr.boundary (.inl he)
        omega
      · intro he
        have := hr.boundary (.inr he)
        omega
    rw [abs_of_neg (show b < 0 by omega)] at hb
    refine ⟨mem_filter.mpr ⟨mem_triples.mpr ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩, ?_⟩, ?_⟩
    · simp only [form, Bool.false_eq_true, ↓reduceIte]
      linear_combination -hd
    · simp only [firstInOrbit]
      omega
    · simp only [toPair, ite_eq_right (show ¬ 2 * c + b ≤ 2 * a + b by omega), Prod.mk.injEq]
      omega

private lemma productsCount (n : ℕ) (hn : 0 < n) (h : n % 8 = 3) :
    (#(triples false n) : ℚ) = 3 * hurwitzClassNumber n := by
  rw [countOrbits, Nat.cast_sum, classSum n hn h, Finset.mul_sum]
  exact sum_bij' (fun t _ => toPair t) (fun p _ => toTriple n p)
    (fun t ht => (pairOfRep t ht).1) (fun p hp => (repOfPair h p hp).1)
    (fun t ht => (pairOfRep t ht).2.1) (fun p hp => (repOfPair h p hp).2)
    (fun t ht => (pairOfRep t ht).2.2)

/-- **Gauss's three-square formula, residue 3 modulo 8.** For every positive natural number $n$
with $n \equiv 3 \pmod 8$, the number $r_3(n)$ of ordered triples $(x, y, z)$ of integers with
$x^2 + y^2 + z^2 = n$ equals $24 H(n)$, where $H$ is the Hurwitz class number.

Source:
    arXiv:2307.05244 `main.tex` lines 191-199 (span SHA-256
    `39c31ed010dd887f8865ff9c7c36f814bf598c58f691b2954a6d0f62ad1fc1e2`). -/
public theorem threeSquareRepresentationCount_eq_twenty_four_mul_hurwitzClassNumber
    (n : ℕ) (hn : 0 < n) (h : n % 8 = 3) :
    (threeSquareRepresentationCount n : ℚ) = 24 * hurwitzClassNumber n
    := by
  rw [signedCount n h, triplesEq n (by omega), Nat.cast_mul, productsCount n hn h]
  push_cast
  ring

end Nat
