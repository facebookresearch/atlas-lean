/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsComputations
import MathlibExt.Combinatorics.Additive.YangChen
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums

/-!
# Sharp lower bound for bounded subset sums of mixed-sign integers

For a finite set of nonzero integers with `n` negative and `p` positive elements, assume
`1 ≤ n ≤ p`, `1 ≤ α` and `α + β + 1 ≤ n + p` for natural numbers `α` and `β`.
Padding the sums of subsets of sizes `α` through `n + p - β` with zeros gives a fixed-length
sumset. The Yang–Chen bound evaluates to Mistri's six-case formula, with equality for the
consecutive integers from `-n` through `p` with zero removed. When both `α` and `β` are
at most `n + p - 2`, `boundedSubsetSums_inverse_mixedSign` characterizes all equality cases
by comparing gaps in the padded tuple.

For a finite set containing $0$, with `n` negative and `p` positive elements, assume
`1 ≤ n ≤ p`, `1 ≤ α` and `α + β ≤ n + p`. The zero coordinate now absorbs padding for
subsets of at least `α - 1` nonzero elements. The sharp bound is attained at the full interval
from `-n` through `p`.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, pp. 1–35, Lemmas 1–3 and Theorems 2, 7 and 8
  (Theorem 8, pp. 11–15).
* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Section 2 (sharp lower bound).
* Himanshu Kumar Dwivedi and Raj Kumar Mistri, *Direct and inverse problems for subset sums with
  certain restrictions*, INTEGERS 22 (2022), Article A112, Lemma 3 (p. 7): permuting the set and
  the multiplicities together does not change the generalized h-fold sumset. The proof applies it
  through `generalizedHFoldSumset_comp_perm` when reordering the padded set.
-/

namespace MetaMathlibExt

open Finset

/-- The capacity of coordinate `i`: one, plus `extra` more when `i` is the distinguished
coordinate `z`. -/
@[expose] public def paddedCapacity {k : ℕ} (z : Fin k) (extra : ℕ) (i : Fin k) : ℕ :=
  1 + if i = z then extra else 0

/-- The triangular number $x(x+1)/2$ of an integer `x`, with integer division. -/
@[expose] public def intTriangularNumber (x : ℤ) : ℤ := x * (x + 1) / 2

private lemma triangle_reflect (x : ℤ) : intTriangularNumber (-x - 1) = intTriangularNumber x := by
  unfold intTriangularNumber
  congr 1
  ring

private lemma triangle_succ (x : ℤ) :
    intTriangularNumber (x + 1) = intTriangularNumber x + (x + 1) := by
  unfold intTriangularNumber
  rw [show (x + 1) * (x + 1 + 1) = x * (x + 1) + (x + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]

private lemma sum_range_centered (m : ℕ) (z : ℤ) :
    (∑ i ∈ range m, ((i : ℤ) - z)) = intTriangularNumber (m - 1 - z) - intTriangularNumber z := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_sub]
    rw [show (-1 : ℤ) - z = -z - 1 by ring, triangle_reflect, sub_self]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ,
      show (m : ℤ) + 1 - 1 - z = ((m : ℤ) - 1 - z) + 1 by ring, triangle_succ]
    ring

private lemma sum_fin_prefix {k m : ℕ} {M : Type*} [AddCommMonoid M] (hm : m ≤ k) (f : ℕ → M) :
    (∑ i : Fin k with i.val < m, f i.val) = ∑ j ∈ range m, f j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < m then f j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

private lemma sum_paddedCapacity_prefix {k : ℕ} (z : Fin k) (extra m : ℕ) (hm : m ≤ k) :
    (∑ i : Fin k with i.val < m, paddedCapacity z extra i) =
      m + if z.val < m then extra else 0 := by
  simp only [paddedCapacity, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [sum_fin_prefix hm (fun _ => (1 : ℕ))]
  simp

-- This is the low endpoint term of Yang–Chen, translated so index z has weight zero.
private def leftEnd {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (z : Fin k) : ℤ :=
  let pre (m : ℕ) := ∑ i : Fin k with i.val < m, r i
  let m := Nat.findGreatest (fun m => pre m ≤ h) k
  (∑ i : Fin k with i.val < m, ((i.val : ℤ) - z.val) * r i) +
    ((h : ℤ) - pre m) * ((m : ℤ) - z.val)

private lemma leftEnd_paddedCapacity {k α h : ℕ} (z : Fin k) (hα : α < h) (hk : h ≤ k) :
    leftEnd (paddedCapacity z (h - α - 1)) h z =
      intTriangularNumber (z.val - h : ℕ) - intTriangularNumber z.val +
        intTriangularNumber (α - z.val : ℕ) := by
  -- The cutoff falls before, at, or after the padding coordinate.
  let m := if h < z.val then h else if α < z.val then z.val else α + 1
  have hm : m ≤ k := by
    dsimp only [m]
    split_ifs <;> omega
  have hcut : Nat.findGreatest
      (fun j => (∑ i : Fin k with i.val < j, paddedCapacity z (h - α - 1) i) ≤ h) k = m := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hm, fun _ => ?_, fun j hj hjk => ?_⟩
    · rw [sum_paddedCapacity_prefix _ _ _ hm]
      dsimp only [m]
      split_ifs <;> omega
    · rw [sum_paddedCapacity_prefix _ _ _ hjk]
      dsimp only [m] at hj
      split_ifs at hj ⊢ <;> omega
  have hweight (i : Fin k) : ((i.val : ℤ) - z.val) * paddedCapacity z (h - α - 1) i =
      (i.val : ℤ) - z.val := by
    by_cases hi : i = z
    · simp [hi]
    · simp [paddedCapacity, hi]
  dsimp only [leftEnd]
  rw [hcut, sum_paddedCapacity_prefix _ _ _ hm]
  simp only [hweight]
  rw [sum_fin_prefix hm fun j => (j : ℤ) - z.val, sum_range_centered]
  have hT0 : intTriangularNumber 0 = 0 := by decide
  by_cases hh : h < z.val
  · have he : (h : ℤ) - 1 - z.val = -(↑(z.val - h : ℕ) : ℤ) - 1 := by omega
    simp [m, hh, hh.asymm, he, triangle_reflect, show α - z.val = 0 by omega, hT0]
  · by_cases hz : α < z.val
    · have he : (z.val : ℤ) - 1 - z.val = -1 := by omega
      simp [m, hh, hz, he, show intTriangularNumber (-1) = 0 by decide, hT0,
        show z.val - h = 0 by omega, show α - z.val = 0 by omega]
    · have he : (α : ℤ) - z.val = ↑(α - z.val : ℕ) := by omega
      have hs : α + 1 + (h - α - 1) = h := by omega
      simp [m, hh, hz, Nat.lt_succ_of_le (by omega : z.val ≤ α), hs, he,
        show z.val - h = 0 by omega, hT0]
      ring

-- Reversing the tuple and negating the centered weights converts the high endpoint to a low one.
private lemma yangChenBound_eq_leftEnds {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (z : Fin k) :
    yangChenBound r h = -leftEnd (r ∘ Fin.rev) h z.rev - leftEnd r h z + 1 := by
  have hsuf (m : ℕ) : (∑ i : Fin k with k - m ≤ i.val, r i) =
      ∑ i : Fin k with i.val < m, (r ∘ Fin.rev) i := by
    simp only [sum_filter]
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k => if k - m ≤ i.val then r i else 0)]
    apply sum_congr rfl
    intro i _
    have hi : k - m ≤ i.rev.val ↔ i.val < m := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply, hi, Function.comp_apply]
  have hweighted (m : ℕ) : (∑ i : Fin k with k - m ≤ i.val, ((i.val : ℤ) - z.val) * r i) =
      -(∑ i : Fin k with i.val < m, ((i.val : ℤ) - z.rev.val) * (r ∘ Fin.rev) i) := by
    rw [← sum_neg_distrib]
    simp only [sum_filter]
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k =>
      if k - m ≤ i.val then ((i.val : ℤ) - z.val) * r i else 0)]
    apply sum_congr rfl
    intro i _
    have hi : k - m ≤ i.rev.val ↔ i.val < m := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    have hz : (i.rev.val : ℤ) - z.val = -((i.val : ℤ) - z.rev.val) := by
      have := i.isLt
      have := z.isLt
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply, hi, hz, neg_mul, Function.comp_apply]
  let l := Nat.findGreatest (fun m => (∑ i : Fin k with i.val < m, r i) ≤ h) k
  let u := Nat.findGreatest (fun m => (∑ i : Fin k with i.val < m, (r ∘ Fin.rev) i) ≤ h) k
  have hu : u ≤ k := Nat.findGreatest_le _
  have hindex : ((k - u : ℕ) : ℤ) - 1 = z.val - ((u : ℤ) - z.rev.val) := by
    have := z.isLt
    simp only [Fin.val_rev]
    omega
  dsimp only [yangChenBound, leftEnd]
  simp only [hsuf]
  change _ = -((∑ i : Fin k with i.val < u, _) + _) - ((∑ i : Fin k with i.val < l, _) + _) + 1
  rw [neg_add, ← hweighted u, ← hsuf u, hindex]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  ring

public lemma yangChenBound_paddedCapacity (n p α h : ℕ) (hα : α < h) (hh : h ≤ n + p + 1) :
    let z : Fin (n + p + 1) := ⟨n, by omega⟩
    yangChenBound (paddedCapacity z (h - α - 1)) h =
      intTriangularNumber p + intTriangularNumber n + 1 - intTriangularNumber (n - h : ℕ) -
        intTriangularNumber (p - h : ℕ) - intTriangularNumber (α - n : ℕ) -
        intTriangularNumber (α - p : ℕ) := by
  dsimp only
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  have hz : z.rev.val = p := by simp [z, Fin.val_rev]
  have hrev : paddedCapacity z (h - α - 1) ∘ Fin.rev = paddedCapacity z.rev (h - α - 1) := by
    funext i
    have hi : i.rev = z ↔ i = z.rev := by rw [← Fin.rev_inj, Fin.rev_rev]
    simp only [Function.comp_apply, paddedCapacity, hi]
  rw [yangChenBound_eq_leftEnds _ _ z, hrev,
    leftEnd_paddedCapacity _ hα hh, leftEnd_paddedCapacity _ hα hh, hz]
  change _ = intTriangularNumber p + intTriangularNumber n + 1 - intTriangularNumber (n - h : ℕ) -
    intTriangularNumber (p - h : ℕ) - intTriangularNumber (α - n : ℕ) -
    intTriangularNumber (α - p : ℕ)
  change -(intTriangularNumber (p - h : ℕ) - intTriangularNumber p +
      intTriangularNumber (α - p : ℕ)) -
    (intTriangularNumber (n - h : ℕ) - intTriangularNumber n +
      intTriangularNumber (α - n : ℕ)) + 1 = _
  ring

private lemma mixedSignSubsetSumBound_eq_paddedCapacity (n p α β : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p) :
    let h := n + p - β
    let z : Fin (n + p + 1) := ⟨n, by omega⟩
    mixedSignSubsetSumBound n p α β = yangChenBound (paddedCapacity z (h - α - 1)) h := by
  dsimp only
  rw [yangChenBound_paddedCapacity n p α (n + p - β) (by omega) (by omega)]
  let h := n + p - β
  have hh : (h : ℤ) = (n : ℤ) + p - β := by omega
  change _ = intTriangularNumber p + intTriangularNumber n + 1 - intTriangularNumber (n - h : ℕ) -
    intTriangularNumber (p - h : ℕ) - intTriangularNumber (α - n : ℕ) -
    intTriangularNumber (α - p : ℕ)
  have htriangle (x : ℤ) : x * (x + 1) / 2 = intTriangularNumber x := rfl
  simp only [mixedSignSubsetSumBound, ← hh, htriangle]
  have hn₀ : h ≤ n → (↑(n - h : ℕ) : ℤ) = (β : ℤ) - p := by omega
  have hp₀ : h ≤ p → (↑(p - h : ℕ) : ℤ) = (β : ℤ) - n := by omega
  have hn₁ : n ≤ α → (↑(α - n : ℕ) : ℤ) = (α : ℤ) - n := by omega
  have hp₁ : p ≤ α → (↑(α - p : ℕ) : ℤ) = (α : ℤ) - p := by omega
  split_ifs
  all_goals
    first
    | omega
    | (first | rw [hn₀ (by omega)] | rw [show n - h = 0 by omega])
      (first | rw [hp₀ (by omega)] | rw [show p - h = 0 by omega])
      (first | rw [hn₁ (by omega)] | rw [show α - n = 0 by omega])
      (first | rw [hp₁ (by omega)] | rw [show α - p = 0 by omega])
      simp only [Nat.cast_zero, show intTriangularNumber 0 = 0 by decide, sub_zero, sub_right_comm]

-- Move the distinguished zero to the first coordinate, as in the padding identities.
private def zeroFirst {k : ℕ} (z : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv k).trans (finSuccEquiv' z).symm

private lemma cons_zero_eq_comp_zeroFirst {k : ℕ} (a : Fin (k + 1) → ℤ)
    (z : Fin (k + 1)) (hz : a z = 0) :
    Fin.cons 0 (a ∘ z.succAbove) = a ∘ zeroFirst z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zeroFirst, hz]
  · simp [zeroFirst]

private lemma cons_capacity_eq_comp_zeroFirst {k : ℕ} (z : Fin (k + 1)) (extra : ℕ) :
    Fin.cons (1 + extra) (fun _ : Fin k => 1) = paddedCapacity z extra ∘ zeroFirst z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [zeroFirst, paddedCapacity, Fin.succAbove_ne]

-- Erase the distinguished zero to use Mistri's padding identity, then put its slots back at z.
private lemma boundedSubsetSums_eq_padded {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : StrictMono a)
    (z : Fin (k + 1)) (hz : a z = 0) (α β : ℕ) (hαβ : α + β + 1 ≤ k) :
    boundedSubsetSums α β ((univ.image a).erase 0) =
      generalizedHFoldSumset a (paddedCapacity z (k - β - α - 1)) (k - β) := by
  let b := a ∘ z.succAbove
  have hb0 (i : Fin k) : b i ≠ 0 := by
    simpa only [b, Function.comp_apply, hz] using ha.injective.ne (Fin.succAbove_ne z i)
  have hA : (univ.image a).erase 0 = univ.image b := by
    ext x
    simp only [mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, i, rfl⟩
      have hi : i ≠ z := fun he => hx (he ▸ hz)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hb0 i, z.succAbove i, rfl⟩
  rw [hA, boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_not_mem b
    (ha.injective.comp (Fin.strictMono_succAbove _).injective) hb0 α β hαβ,
    show k - α - β = 1 + (k - β - α - 1) by omega,
    cons_zero_eq_comp_zeroFirst a z hz, cons_capacity_eq_comp_zeroFirst,
    generalizedHFoldSumset_comp_perm]

private lemma sign_cards_of_erased_image {k : ℕ} (a : Fin k → ℤ) (ha : StrictMono a)
    (z : Fin k) (hz : a z = 0) :
    (((univ.image a).erase 0).filter (· < 0)).card = z.val ∧
      (((univ.image a).erase 0).filter (0 < ·)).card = k - 1 - z.val := by
  constructor <;> rw [filter_erase, erase_eq_of_notMem (by simp), filter_image,
    card_image_of_injective _ ha.injective]
  · rw [show univ.filter (fun i => a i < 0) = Iio z by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio, ← hz, ha.lt_iff_lt], Fin.card_Iio]
  · rw [show univ.filter (fun i => 0 < a i) = Ioi z by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ioi, ← hz, ha.lt_iff_lt], Fin.card_Ioi]

-- A finite set `A₀` of `k` integers containing `0`, with exactly `z.val` negative elements, is
-- the image of a strictly increasing `a : Fin k → ℤ` with `a z = 0`.
public lemma exists_strictMono_image_eq_of_zero_mem {k : ℕ} (A₀ : Finset ℤ) (z : Fin k)
    (hcard : A₀.card = k) (h0 : 0 ∈ A₀) (hneg : ((A₀.erase 0).filter (· < 0)).card = z.val) :
    ∃ a : Fin k → ℤ, StrictMono a ∧ univ.image a = A₀ ∧ a z = 0 := by
  let a := A₀.orderEmbOfFin hcard
  have himage : univ.image a = A₀ := image_orderEmbOfFin_univ ..
  obtain ⟨j, _, hj⟩ := mem_image.mp (himage ▸ h0 : 0 ∈ univ.image a)
  have hjz : j = z := by
    apply Fin.ext
    simpa only [himage, hneg] using (sign_cards_of_erased_image a a.strictMono j hj).1.symm
  exact ⟨a, a.strictMono, himage, hjz ▸ hj⟩

public lemma card_eq_add_of_sign_cards (A : Finset ℤ) (hA0 : 0 ∉ A) {n p : ℕ}
    (hnA : (A.filter (· < 0)).card = n) (hpA : (A.filter (0 < ·)).card = p) :
    A.card = n + p := by
  have hfilter : A.filter (fun x => ¬ x < 0) = A.filter (0 < ·) := by
    apply filter_congr
    intro x hx
    have hx0 : x ≠ 0 := fun he => hA0 (he ▸ hx)
    omega
  rw [← card_filter_add_card_filter_not (s := A) (p := fun x => x < 0), hfilter, hnA, hpA]

/-- Yang–Chen for `r := paddedCapacity z extra` on `Fin k` with `0 < h ≤ k + extra`: every strictly
increasing `a` has `yangChenBound r h ≤ |generalizedHFoldSumset a r h|`, and some strictly
increasing `a` with `a z = 0` attains equality. -/
private lemma yangChen_paddedCapacity {k : ℕ} (z : Fin k) (extra h : ℕ) (hh0 : 0 < h)
    (hh : h ≤ k + extra) :
    let r := paddedCapacity z extra
    (∀ a : Fin k → ℤ, StrictMono a → yangChenBound r h ≤ (generalizedHFoldSumset a r h).card) ∧
    ∃ a : Fin k → ℤ, StrictMono a ∧ a z = 0 ∧
      ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  intro r
  have hr (i : Fin k) : 0 < r i := by simp [r, paddedCapacity]
  have hsum : h ≤ ∑ i, r i := by
    simpa [r, paddedCapacity, sum_add_distrib, sum_const, sum_ite_eq'] using hh
  obtain ⟨hlower, heq⟩ := yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h hh0 hsum
  refine ⟨hlower, fun i => (i.val : ℤ) - z.val,
    fun _ _ hij => sub_lt_sub_right (by exact_mod_cast hij) _, sub_self _, ?_⟩
  rw [card_generalizedHFoldSumset_sub_const]
  exact heq

/-- **Lower bound for bounded subset sums of a mixed-sign set.** Let $n$, $p$, $\alpha$, $\beta$ be
natural numbers with $1 \le n \le p$, $1 \le \alpha$ and $\alpha + \beta + 1 \le n + p$, and let
$L_{n,p}(\alpha, \beta)$ be the mixed-sign subset-sum bound. For a finite set $A$ of integers write
$\Sigma_\alpha^\beta(A)$ for the set of sums of subsets $B \subseteq A$ with
$\alpha \le |B| \le |A| - \beta$. Every finite set $A$ of nonzero integers with exactly $n$
negative and exactly $p$ positive elements satisfies
$|\Sigma_\alpha^\beta(A)| \ge L_{n,p}(\alpha, \beta)$, and some such set $A$ attains equality.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 7 (`integers-2024-A116-thm-7`). -/
public theorem card_boundedSubsetSums_ge_mixedSign (n p α β : ℕ) (hn : 1 ≤ n)
    (hnp : n ≤ p) (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p) :
    (∀ A : Finset ℤ, 0 ∉ A → (A.filter (· < 0)).card = n → (A.filter (0 < ·)).card = p →
      mixedSignSubsetSumBound n p α β ≤ (boundedSubsetSums α β A).card) ∧
    ∃ A : Finset ℤ, 0 ∉ A ∧ (A.filter (· < 0)).card = n ∧ (A.filter (0 < ·)).card = p ∧
      ((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β := by
  let h := n + p - β
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  obtain ⟨hlower, a₀, ha₀, hz₀, heq⟩ :=
    yangChen_paddedCapacity z (h - α - 1) h (by omega) (by omega)
  rw [mixedSignSubsetSumBound_eq_paddedCapacity n p α β hn hnp hα hαβ]
  constructor
  · intro A hA0 hnA hpA
    have hcard := card_eq_add_of_sign_cards A hA0 hnA hpA
    obtain ⟨a, ha, himage, hz⟩ := exists_strictMono_image_eq_of_zero_mem (insert 0 A) z
      (by rw [card_insert_of_notMem hA0, hcard]) (mem_insert_self _ _)
      (by rw [erase_insert hA0, hnA])
    rw [← erase_insert hA0, ← himage, boundedSubsetSums_eq_padded a ha z hz α β hαβ]
    exact hlower a ha
  · obtain ⟨hneg, hpos⟩ := sign_cards_of_erased_image a₀ ha₀ z hz₀
    have hpos' : n + p + 1 - 1 - z.val = p := by simp [z]
    refine ⟨(univ.image a₀).erase 0, notMem_erase _ _, hneg, hpos.trans hpos', ?_⟩
    rw [boundedSubsetSums_eq_padded a₀ ha₀ z hz₀ α β hαβ]
    exact heq

-- Apply the padding identity to the same set, with its zero at the first coordinate.
public lemma boundedSubsetSums_eq_padded_of_zero_mem {k : ℕ} (a : Fin (k + 1) → ℤ)
    (ha : StrictMono a) (z : Fin (k + 1)) (hz : a z = 0) (α β : ℕ)
    (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ k + 1) :
    boundedSubsetSums α β (univ.image a) =
      generalizedHFoldSumset a (paddedCapacity z (k + 1 - β - α)) (k + 1 - β) := by
  let b := a ∘ z.succAbove
  have hb0 (i : Fin k) : b i ≠ 0 := by
    simpa only [b, Function.comp_apply, hz] using ha.injective.ne (Fin.succAbove_ne z i)
  have hperm := cons_zero_eq_comp_zeroFirst a z hz
  have hA : univ.image (Fin.cons 0 b) = univ.image a := by
    rw [hperm, ← image_image, image_univ_of_surjective (zeroFirst z).surjective]
  rw [← hA, boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_mem b
    (ha.injective.comp (Fin.strictMono_succAbove _).injective) hb0 α β hα (by omega) (by omega),
    show k + 1 - α - β + 1 = 1 + (k + 1 - β - α) by omega,
    hperm, cons_capacity_eq_comp_zeroFirst, generalizedHFoldSumset_comp_perm]

/-- **Lower bound for subset sums of a mixed-sign set containing zero.** Let $n, p, \alpha, \beta$
be natural numbers with $1 \le n \le p$, $1 \le \alpha$ and $\alpha + \beta \le n + p$. Every
finite set $A$ of integers that contains $0$, exactly $n$ negative integers and exactly $p$
positive integers satisfies $|\Sigma^{\beta}_{\alpha}(A)| \ge L_0(\alpha, \beta, A)$, and some
such set $A$ attains equality. Here $\Sigma^{\beta}_{\alpha}(A)$ is the set of sums of subsets
$B \subseteq A$ with $\alpha \le |B| \le |A| - \beta$, and $L_0(\alpha, \beta, A)$ is the
mixed-sign bound with zero, which depends only on $n$, $p$, $\alpha$ and $\beta$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 8 (`integers-2024-A116-thm-8`). -/
public theorem card_boundedSubsetSums_ge_mixedSign_zero (n p α β : ℕ) (hn : 1 ≤ n)
    (hnp : n ≤ p) (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p + 1) :
    (∀ A : Finset ℤ, 0 ∈ A → (A.filter (· < 0)).card = n → (A.filter (0 < ·)).card = p →
      mixedSignZeroSubsetSumBound n p α β ≤ (boundedSubsetSums α β A).card) ∧
    ∃ A : Finset ℤ, 0 ∈ A ∧ (A.filter (· < 0)).card = n ∧ (A.filter (0 < ·)).card = p ∧
      ((boundedSubsetSums α β A).card : ℤ) = mixedSignZeroSubsetSumBound n p α β := by
  let h := n + p + 1 - β
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  have hbound :
      mixedSignZeroSubsetSumBound n p α β = yangChenBound (paddedCapacity z (h - α)) h := by
    have hshift : h - α = h - (α - 1) - 1 := by omega
    rw [mixedSignZeroSubsetSumBound_eq_triangular n p α β hn hnp hα hαβ, hshift,
      yangChenBound_paddedCapacity n p (α - 1) h (by omega) (by omega)]
    rfl
  obtain ⟨hlower, a₀, ha₀, hz₀, heq⟩ :=
    yangChen_paddedCapacity z (h - α) h (by omega) (by omega)
  have hfilter (A : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] (hP : ¬P 0) :
      (A.erase 0).filter P = A.filter P := by
    rw [filter_erase, erase_eq_of_notMem (by simp [hP])]
  rw [hbound]
  constructor
  · intro A hA0 hnA hpA
    have hcard : A.card = n + p + 1 := by
      have hc := card_eq_add_of_sign_cards (A.erase 0) (notMem_erase _ _)
        (by rw [hfilter A _ (by decide), hnA]) (by rw [hfilter A _ (by decide), hpA])
      rw [card_erase_of_mem hA0] at hc
      have := card_pos.mpr ⟨0, hA0⟩
      omega
    obtain ⟨a, ha, himage, hz⟩ := exists_strictMono_image_eq_of_zero_mem A z hcard hA0
      (by rw [hfilter A (· < 0) (by decide), hnA])
    rw [← himage, boundedSubsetSums_eq_padded_of_zero_mem a ha z hz α β hα hαβ]
    exact hlower a ha
  · obtain ⟨hneg, hpos⟩ := sign_cards_of_erased_image a₀ ha₀ z hz₀
    rw [hfilter _ _ (by decide)] at hneg hpos
    have hp' : n + p + 1 - 1 - z.val = p := by simp [z]
    refine ⟨univ.image a₀, mem_image.mpr ⟨z, mem_univ _, hz₀⟩, hneg, hpos.trans hp', ?_⟩
    rw [boundedSubsetSums_eq_padded_of_zero_mem a₀ ha₀ z hz₀ α β hα hαβ]
    exact heq

open scoped Pointwise

-- With five coordinates, the fourth gap links the first two. With only four coordinates,
-- two copies of the second coordinate allow the first two gaps to be compared directly.
private lemma centered_of_card_eq {k h : ℕ} {a : Fin k → ℤ} {r : Fin k → ℕ}
    (hk : 4 ≤ k) (hreg : 5 ≤ k ∨ 2 ≤ r ⟨1, by omega⟩) (ha : StrictMono a)
    (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i)
    (hc : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h)
    (z : Fin k) (hz : a z = 0) :
    ∃ d : ℤ, 0 < d ∧ ∀ i, a i = d * ((i.val : ℤ) - z.val) := by
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let d := a v - a u
  have separate (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 < k) :
      a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩ = a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩ := by
    exact YangChen.sub_eq_sub_of_card_eq ha hr hh hhr hc (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_le_mk.mpr hij.le) (Fin.mk_lt_mk.mpr (by omega))
      (fun he => (hij.ne (congrArg Fin.val he)).elim) (by simp only; omega)
  have gap (i : ℕ) (hi : i + 1 < k) :
      a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩ = d := by
    rcases i with _ | i
    · rfl
    rcases i with _ | i
    · rcases hreg with hk5 | hv
      · exact (separate 1 3 (by decide) (by omega)).trans (separate 0 3 (by decide) (by omega)).symm
      · exact (YangChen.sub_eq_sub_of_card_eq ha hr hh hhr hc (i := u) (j := v)
          (l := v) (m := ⟨2, hi⟩) (Fin.mk_lt_mk.mpr (by decide)) le_rfl
          (Fin.mk_lt_mk.mpr (by decide)) (fun _ => hv) rfl).symm
    · exact (separate 0 (i + 2) (by omega) hi).symm
  have term (i : ℕ) (hi : i < k) : a ⟨i, hi⟩ = a u + d * i := by
    induction i with
    | zero => simp [u]
    | succ i ih =>
      have := ih (by omega)
      have := gap i hi
      rw [Nat.cast_succ, mul_add, mul_one]
      omega
  refine ⟨d, sub_pos.mpr (ha (show u < v from Fin.mk_lt_mk.mpr (by decide))), fun i => ?_⟩
  have hi : a i = a u + d * i.val := term i.val i.isLt
  have hz' : a z = a u + d * z.val := term z.val z.isLt
  rw [mul_sub]
  omega

private lemma image_centered_erase (n p : ℕ) {d : ℤ} (hd : 0 < d) :
    (univ.image (fun i : Fin (n + p + 1) => d * ((i.val : ℤ) - n))).erase 0 =
      d • (Icc (-(n : ℤ)) p).erase 0 := by
  ext x
  simp only [mem_erase, mem_image, mem_univ, true_and, mem_smul_finset, mem_Icc, smul_eq_mul]
  constructor
  · rintro ⟨hne, i, rfl⟩
    exact ⟨(i.val : ℤ) - n, ⟨right_ne_zero_of_mul hne, by omega⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyl, hyu⟩, rfl⟩
    refine ⟨mul_ne_zero hd.ne' hy, ⟨(y + n).toNat, by omega⟩, ?_⟩
    congr 1
    simp only
    omega

private lemma mixedSign_regular {A : Finset ℤ} {n p α β : ℕ}
    (hA0 : 0 ∉ A) (hneg : (A.filter (· < 0)).card = n) (hpos : (A.filter (0 < ·)).card = p)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hα : 1 ≤ α) (hα2 : α + 2 ≤ n + p) (hβ : β + 2 ≤ n + p)
    (hαβ : α + β + 1 ≤ n + p) (hreg : 4 ≤ n + p ∨ n = 1 ∧ α + β + 2 ≤ n + p) :
    ((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β ↔
      ∃ d : ℤ, 0 < d ∧ A = d • (Icc (-(n : ℤ)) p).erase 0 := by
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  let h := n + p - β
  let r := paddedCapacity z (h - α - 1)
  have hr (i) : 0 < r i := by simp [r, paddedCapacity]
  have hhr : h + 2 ≤ ∑ i, r i := by
    simp [r, paddedCapacity, sum_add_distrib]
    omega
  rw [mixedSignSubsetSumBound_eq_paddedCapacity n p α β hn hnp hα hαβ]
  constructor
  · intro hc
    have hsize := card_eq_add_of_sign_cards A hA0 hneg hpos
    obtain ⟨a, ha, himage, hz⟩ := exists_strictMono_image_eq_of_zero_mem (insert 0 A) z
      (by rw [card_insert_of_notMem hA0, hsize]) (mem_insert_self _ _)
      (by rw [erase_insert hA0, hneg])
    have he : (univ.image a).erase 0 = A := by rw [himage, erase_insert hA0]
    rw [← he, boundedSubsetSums_eq_padded a ha z hz α β hαβ] at hc
    have hcase : 5 ≤ n + p + 1 ∨ 2 ≤ r ⟨1, by omega⟩ := by
      rcases hreg with hk | ⟨hn1, hslots⟩
      · exact Or.inl (by omega)
      · right
        rw [show (⟨1, by omega⟩ : Fin (n + p + 1)) = z by ext; exact hn1.symm]
        simp [r, paddedCapacity]
        omega
    obtain ⟨d, hd, ha'⟩ := centered_of_card_eq (by omega) hcase ha hr (by omega) hhr hc z hz
    exact ⟨d, hd, he.symm.trans (by rw [funext ha']; exact image_centered_erase n p hd)⟩
  · rintro ⟨d, hd, rfl⟩
    let b (i : Fin (n + p + 1)) := (i.val : ℤ) - n
    have hb : StrictMono (fun i => d * b i) := fun i j hij =>
      mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast hij) _) hd
    rw [← image_centered_erase n p hd, boundedSubsetSums_eq_padded _ hb z (by simp [b, z]) α β hαβ]
    have hscale : generalizedHFoldSumset (fun i => d * b i) r h =
        (generalizedHFoldSumset b r h).image (d * ·) := by
      simp only [generalizedHFoldSumset, image_image]
      apply image_congr
      intro s _
      simp only [Function.comp_apply, nsmul_eq_mul, mul_sum, mul_left_comm d]
    change ((generalizedHFoldSumset (fun i => d * b i) r h).card : ℤ) = yangChenBound r h
    rw [hscale, card_image_of_injective _ (mul_right_injective₀ hd.ne'),
      card_generalizedHFoldSumset_sub_const (fun i => (i.val : ℤ)) r h n]
    exact (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega) (by omega)).2

-- With one padding slot only the outer gaps of the four-term tuple have to agree.
private lemma mixedSign_exceptional {A : Finset ℤ} (hA0 : 0 ∉ A)
    (hneg : (A.filter (· < 0)).card = 1) (hpos : (A.filter (0 < ·)).card = 2) :
    ((boundedSubsetSums 1 1 A).card : ℤ) = mixedSignSubsetSumBound 1 2 1 1 ↔
      ∃ x y : ℤ, x < 0 ∧ 0 < x + y ∧ x + y < y ∧ A = {x, x + y, y} := by
  have hsize : A.card = 3 := card_eq_add_of_sign_cards A hA0 hneg hpos
  constructor
  · intro hc
    obtain ⟨a, ha, himage, hz⟩ := exists_strictMono_image_eq_of_zero_mem (insert 0 A) (1 : Fin 4)
      (by rw [card_insert_of_notMem hA0, hsize]) (mem_insert_self _ _)
      (by rw [erase_insert hA0, hneg]; rfl)
    have he : (univ.image a).erase 0 = A := by rw [himage, erase_insert hA0]
    rw [← he, boundedSubsetSums_eq_padded a ha 1 hz 1 1 (by decide),
      mixedSignSubsetSumBound_eq_paddedCapacity 1 2 1 1 (by decide) (by decide)
        (by decide) (by decide)] at hc
    have hg := YangChen.sub_eq_sub_of_card_eq ha (r := paddedCapacity 1 0) (h := 2)
      (by decide) (by decide) (by decide) hc (i := 0) (j := 1) (l := 2) (m := 3)
      (by decide) (by decide) (by decide) (by decide) rfl
    have hx : a 0 < 0 := (ha (show (0 : Fin 4) < 1 by decide)).trans_eq hz
    have hy : 0 < a 2 := hz ▸ ha (show (1 : Fin 4) < 2 by decide)
    have hxy : a 2 = a 0 + a 3 := by omega
    refine ⟨a 0, a 3, hx, by omega, by omega, ?_⟩
    rw [← he, ← hxy]
    have hy' : a 2 < a 3 := ha (by decide)
    ext t
    simp only [mem_erase, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert,
      mem_singleton]
    simp
    omega
  · rintro ⟨x, y, hx, hxy, hy, hA⟩
    refine le_antisymm ?_ ((card_boundedSubsetSums_ge_mixedSign 1 2 1 1 (by decide)
      (by decide) (by decide) (by decide)).1 A hA0 hneg hpos)
    rw [mixedSignSubsetSumBound_one_two_one_one,
      boundedSubsetSums_one_eq_union_offDiag _ _ (by omega), hA]
    have hsub : ({x, x + y, y} : Finset ℤ) ∪
        ({x, x + y, y} : Finset ℤ).offDiag.image (fun ab => ab.1 + ab.2) ⊆
        {x, x + y, y, x + (x + y), x + y + y} := by
      intro t ht
      simp only [mem_union, mem_image, mem_offDiag, Prod.exists, mem_insert, mem_singleton] at ht ⊢
      rcases ht with ht | ⟨u, v, ⟨hu, hv, huv⟩, ht⟩ <;> omega
    exact_mod_cast (card_le_card hsub).trans card_le_five

/-- **Inverse theorem for subset sums of a mixed-sign set.** Let $n, p, \alpha, \beta$ be natural
numbers with $1 \le n \le p$, put $k = n + p$, and assume $1 \le \alpha \le k - 2$,
$\beta \le k - 2$ and $\alpha + \beta \le k - 1$. Let $A$ be a finite set of integers that does
not contain $0$ and has exactly $n$ negative and exactly $p$ positive elements, and write $E$ for
the equation $|\Sigma^{\beta}_{\alpha}(A)| = L(\alpha, \beta, A)$. If $k = 3$, $\alpha = 1$ and
$\beta = 0$, then $E$ holds if and only if $A = d \cdot \{-1, 1, 2\}$ for some integer $d > 0$.
If $k = 3$ and $\alpha = \beta = 1$, then $E$ holds if and only if $A = \{x, x + y, y\}$ for some
integers $x, y$ with $x < 0 < x + y < y$. If $k \ge 4$, then $E$ holds if and only if
$A = d \cdot \{-n, \dots, -1, 1, \dots, p\}$ for some integer $d > 0$. Here
$\Sigma^{\beta}_{\alpha}(A)$ is the set of sums of subsets $B \subseteq A$ with
$\alpha \le |B| \le |A| - \beta$, and $L(\alpha, \beta, A)$ is the mixed-sign bound, which
depends only on $n$, $p$, $\alpha$ and $\beta$.

The factor $d$ is then the least positive element of $A$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 10 (`integers-2024-A116-thm-10`). -/
public theorem boundedSubsetSums_inverse_mixedSign (A : Finset ℤ) (n p α β : ℕ)
    (hA0 : 0 ∉ A) (hneg : (A.filter (· < 0)).card = n) (hpos : (A.filter (0 < ·)).card = p)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hα : 1 ≤ α) (hα2 : α + 2 ≤ n + p) (hβ : β + 2 ≤ n + p)
    (hαβ : α + β + 1 ≤ n + p) :
    (n + p = 3 → α = 1 → β = 0 →
      (((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β ↔
        ∃ d : ℤ, 0 < d ∧ A = d • ({-1, 1, 2} : Finset ℤ))) ∧
    (n + p = 3 → α = 1 → β = 1 →
      (((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β ↔
        ∃ x y : ℤ, x < 0 ∧ 0 < x + y ∧ x + y < y ∧ A = {x, x + y, y})) ∧
    (4 ≤ n + p →
      (((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β ↔
        ∃ d : ℤ, 0 < d ∧ A = d • (Finset.Icc (-(n : ℤ)) p).erase 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk hα1 hβ0
    have hn1 : n = 1 := by omega
    have hp2 : p = 2 := by omega
    subst hn1 hp2 α β
    rw [mixedSign_regular hA0 hneg hpos hn hnp hα hα2 hβ hαβ (by decide)]
    have hset : (Icc (-(1 : ℤ)) 2).erase 0 = {-1, 1, 2} := by decide
    simp only [Nat.cast_one, Nat.cast_ofNat, hset]
  · intro hk hα1 hβ1
    have hn1 : n = 1 := by omega
    have hp2 : p = 2 := by omega
    subst hn1 hp2 α β
    exact mixedSign_exceptional hA0 hneg hpos
  · intro hk
    exact mixedSign_regular hA0 hneg hpos hn hnp hα hα2 hβ hαβ (Or.inl hk)

end MetaMathlibExt
