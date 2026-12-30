/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.NumberTheory.JacobiTwoSquareCount
import MathlibExt.NumberTheory.DistinctEisensteinPrimes
import MathlibExt.NumberTheory.EisensteinNormRepresentations
import MathlibExt.NumberTheory.ModularForms.FormalHeckeReduction
import MathlibExt.NumberTheory.PowerResidues.CubicFibers
import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination

/-!
# Shifted floor residues and lattice point formulas

Threshold differences count floor quotients in a fixed residue class. Summing the divisor
formulas for the square and hexagonal lattices over their shells gives their disc counts.
For the Eisenstein form, a prime represented by `u` gives two sublattices by multiplication
by `u` and its conjugate. Their images modulo the prime are distinct lines in the split case
and coincide in the ramified case. In the inert case both coordinates must vanish modulo the
prime. Inclusion-exclusion gives the same prime-power recurrence as the divisor sum.

Finally the integral main term for the hexagonal lattice reduces to an arctangent.
The difference of successive threshold counts is the exact-level count, as in
`MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticSeries`.
The shell summation and shifted-quotient reindexing follow the corresponding arguments of
`MathlibExt.NumberTheory.DicksonTwoSquareDivisors` for the form `x ^ 2 + 2 * y ^ 2`.
-/

namespace MetaMathlibExt

open Finset

private lemma level_size (s : Finset ℕ) (q : ℕ → ℤ) (k : ℤ) :
    ((s.filter (fun d => q d = k)).card : ℤ) =
      (s.filter (fun d => k ≤ q d)).card - (s.filter (fun d => k + 1 ≤ q d)).card := by
  classical
  have hh := card_filter_add_card_filter_not (s := s.filter (fun d => k ≤ q d))
    (fun d => k + 1 ≤ q d)
  rw [filter_filter, filter_filter] at hh
  have ha (d : ℕ) : (k ≤ q d ∧ k + 1 ≤ q d) ↔ k + 1 ≤ q d := by omega
  have hb (d : ℕ) : (k ≤ q d ∧ ¬ k + 1 ≤ q d) ↔ q d = k := by omega
  simp only [ha, hb] at hh
  omega

/-- **Floor-sum formulas for the shifted floor residue counts.** Let $n$ and $m$ be natural
numbers with $m \ge 2$, and let $\alpha$ and $\nu$ be real numbers with $\alpha < 1$,
$0 \le \nu$ and $\nu \le n\alpha$. For an integer $r$ let $\mathcal N_{n,\alpha,\nu,r,m}$ be
the number of integers $k$ with $1 \le k \le n$ such that
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$. Then

$$\mathcal N_{n,\alpha,\nu,1,m} = n - \Bigl\lfloor \frac{n - \nu}{1 - \alpha} \Bigr\rfloor +
\sum_{i=0}^{n} \Bigl( \Bigl\lfloor \frac{n - \nu}{1 + im - \alpha} \Bigr\rfloor -
\Bigl\lfloor \frac{n - \nu}{2 + im - \alpha} \Bigr\rfloor \Bigr),$$

and for every natural number $r$ with $2 \le r \le m$,

$$\mathcal N_{n,\alpha,\nu,r,m} = \sum_{i=0}^{n} \Bigl( \Bigl\lfloor \frac{n - \nu}{r + im - \alpha}
\Bigr\rfloor - \Bigl\lfloor \frac{n - \nu}{r + 1 + im - \alpha} \Bigr\rfloor \Bigr).$$

The paper sums over all $i \ge 0$; the terms with $i > n$ vanish, because for them every
denominator exceeds $n - \nu \ge 0$.

Source: [N. Dent and C. M. Shor, *On Residues of Rounded Shifted Fractions with a Common
Numerator* (§4.1, Proposition 25, p. 17)][dentShor2024residues] gives the formulas for $n \ge 1$.
The case $n = 0$ is derived here: $0 \le \nu \le n\alpha$ forces $\nu = 0$, so the count and
both right-hand sides vanish. -/
public theorem shiftedFloorResidueCount_eq_sum_floor_sub (n m : ℕ)
    (hm : 2 ≤ m) (α ν : ℝ) (hα₁ : α < 1) (hν₀ : 0 ≤ ν)
    (hnαν : ν ≤ n * α) :
    ((shiftedFloorResidueCount n α ν 1 m : ℤ) =
      n - ⌊((n : ℝ) - ν) / (1 - α)⌋ +
        ∑ i ∈ Finset.range (n + 1),
          (⌊((n : ℝ) - ν) / (1 + i * m - α)⌋ -
            ⌊((n : ℝ) - ν) / (2 + i * m - α)⌋)) ∧
    ∀ r : ℕ, 2 ≤ r → r ≤ m →
      (shiftedFloorResidueCount n α ν r m : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          (⌊((n : ℝ) - ν) / (r + i * m - α)⌋ -
            ⌊((n : ℝ) - ν) / (r + 1 + i * m - α)⌋) := by
  classical
  let s := Icc 1 n
  let q (d : ℕ) := ⌊((n : ℝ) - ν) / d + α⌋
  let f (k : ℕ) := ⌊((n : ℝ) - ν) / (k - α)⌋
  let tail (k : ℕ) : ℤ := (s.filter (fun d => (k : ℤ) ≤ q d)).card
  have h := shifted_floor_sequence_card_ge n α ν hα₁ hν₀ hnαν
  have hq : ∀ d ∈ s, 1 ≤ q d := (card_filter_eq_iff (p := fun d => 1 ≤ q d)).mp
    (by simpa [s, q] using h.1)
  have htail (k : ℕ) (hk : 2 ≤ k) : tail k = f k := h.2 k hk
  have hone : tail 1 = n := by simpa [tail, q, s] using congrArg (fun k : ℕ => (k : ℤ)) h.1
  have hsum (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : (shiftedFloorResidueCount n α ν r m : ℤ) =
      ∑ i ∈ range (n + 1), (tail (r + i * m) - tail (r + i * m + 1)) := by
    let g (i : ℕ) : ℤ := r + (i : ℤ) * m
    let t := (range (n + 1)).image g
    have him (d : ℕ) (hd : d ∈ s) : q d ≡ r [ZMOD m] ↔ q d ∈ t := by
      simp only [t, mem_image, mem_range, g]
      have hz := hq d hd
      have hdn := mem_Icc.mp hd
      have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hr.trans hrm
      have hr' : (r : ℤ) ≤ m := by exact_mod_cast hrm
      constructor
      · intro hc
        obtain ⟨z, he⟩ := Int.modEq_iff_add_fac.mp hc.symm
        have hz0 : 0 ≤ z := by
          by_contra! hh
          have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (by omega : (0 : ℤ) ≤ m)
          nlinarith
        have hdn' : (1 : ℝ) ≤ d := by exact_mod_cast hdn.1
        have hx : ((n : ℝ) - ν) / d ≤ n := (div_le_iff₀ (by linarith)).mpr (by
          nlinarith [mul_le_mul_of_nonneg_left hdn' (Nat.cast_nonneg (α := ℝ) n)])
        have hbound : q d < (n : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
        refine ⟨z.toNat, ?_, ?_⟩
        · have := mul_le_mul_of_nonneg_right hm' hz0
          omega
        · rw [Int.toNat_of_nonneg hz0]; linarith
      · rintro ⟨i, _, hi⟩
        exact (Int.modEq_iff_add_fac.mpr ⟨i, by linarith⟩).symm
    have he : s.filter (fun d => q d ≡ r [ZMOD m]) = s.filter (fun d => q d ∈ t) :=
      filter_congr him
    change ((s.filter (fun d => q d ≡ r [ZMOD m])).card : ℤ) = _
    rw [he, ← sum_card_fiberwise_eq_card_filter s t q, show t = (range (n + 1)).image g from rfl,
      sum_image, Nat.cast_sum]
    · refine sum_congr rfl fun i _ => ?_
      simpa only [g, tail, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        level_size s q (g i)
    · intro i _ j _ heq
      have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      exact_mod_cast mul_right_cancel₀ hm' (add_left_cancel heq : (i : ℤ) * m = j * m)
  constructor
  · have hs := hsum 1 le_rfl (by omega)
    have fixup (i : ℕ) : tail (1 + i * m) - tail (1 + i * m + 1) =
        (if i = 0 then (n : ℤ) - f 1 else 0) + (f (1 + i * m) - f (2 + i * m)) := by
      rw [show 1 + i * m + 1 = 2 + i * m by omega, htail (2 + i * m) (by omega)]
      by_cases hi : i = 0
      · subst i; simp [hone]
      · have := Nat.mul_pos (by omega : 0 < i) (by omega : 0 < m)
        simp [hi, htail _ (by omega : 2 ≤ 1 + i * m)]
    simp_rw [fixup] at hs
    rw [sum_add_distrib] at hs
    simpa [f, Nat.cast_add, Nat.cast_mul] using hs
  · intro r hr hrm
    have hs := hsum r (by omega) hrm
    have hh (i : ℕ) : tail (r + i * m) - tail (r + i * m + 1) =
        f (r + i * m) - f (r + 1 + i * m) := by
      rw [htail _ (by omega), htail _ (by omega), Nat.add_right_comm r]
    simp_rw [hh] at hs
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hs

-- Sum the shell formula, then count divisor pairs in the opposite order.
private lemma shells_sum {A : Type*} (Q : A → ℤ) (hpos : ∀ x, 0 ≤ Q x)
    [∀ j : ℕ, Finite {x // Q x = j}] (hzero : Nat.card {x // Q x = 0} = 1)
    (c : ℤ) (g : ArithmeticFunction ℤ)
    (hh : ∀ j : ℕ, 0 < j → (Nat.card {x // Q x = j} : ℤ) = c * ∑ d ∈ j.divisors, g d)
    (n : ℕ) : (Nat.card {x // Q x ≤ n} : ℤ) =
      1 + c * ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), g d := by
  let e : {x // Q x ≤ n} ≃ (j : Fin (n + 1)) × {x // Q x = (j.val : ℤ)} := {
    toFun x := ⟨⟨(Q x.val).toNat, by have := x.property; omega⟩,
      ⟨x.val, (Int.toNat_of_nonneg (hpos x.val)).symm⟩⟩
    invFun t := ⟨t.2.1, by rw [t.2.2]; have := t.1.isLt; omega⟩
    left_inv _ := Subtype.ext rfl
    right_inv := by
      rintro ⟨j, x, hx⟩
      have hj : (Q x).toNat = j.val := by simp [hx]
      exact Sigma.subtype_ext (Fin.ext hj) rfl }
  have hconv := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) g n
  simp only [ArithmeticFunction.coe_zeta_mul_apply] at hconv
  have hc : (∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors, g d) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), g d := by
    simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at hconv
    refine hconv.trans (sum_congr rfl fun k hk => ?_)
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hk0, Nat.cast_one,
      one_mul]
  have hr : range (n + 1) = insert 0 (Icc 1 n) := by ext j; simp; omega
  rw [Nat.card_congr e, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun j => Nat.card {x // Q x = (j : ℤ)}), hr,
    sum_insert (by simp : 0 ∉ Icc 1 n), ← hc, Nat.cast_add, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_zero, hzero, Nat.cast_one]
  exact congrArg (1 + ·) (sum_congr rfl fun j hj => hh j (mem_Icc.mp hj).1)

/-- For every natural number `q`, the sum of the character `ZMod.χ₄` from one through `q`
is one if the number `(q + 1) / 2` of odd terms is odd, and zero otherwise. -/
public lemma chiFour_sum (q : ℕ) : ∑ d ∈ Icc 1 q, ZMod.χ₄ (d : ZMod 4) =
    if (q + 1) / 2 % 2 = 1 then 1 else 0 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _), ih, ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega

private lemma ceil_half (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 ∧
    ((⌈(n : ℝ) / 2⌉₊ : ℕ) : ℝ) - Int.fract ((n : ℝ) / 2) = n / 2 := by
  have hc : ⌈(n : ℝ) / 2⌉ = (↑((n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    constructor
    · have h : 2 * (↑((n + 1) / 2 : ℕ) : ℤ) - 2 < n := by omega
      linarith only [show 2 * (↑((n + 1) / 2 : ℕ) : ℝ) - 2 < n by exact_mod_cast h]
    · have h : (n : ℤ) ≤ 2 * ↑((n + 1) / 2 : ℕ) := by omega
      linarith only [show (n : ℝ) ≤ 2 * ↑((n + 1) / 2 : ℕ) by exact_mod_cast h]
  have hcn := congrArg Int.toNat hc
  simp only [Int.ceil_toNat, Int.toNat_natCast] at hcn
  refine ⟨hcn, ?_⟩
  rw [hcn, Int.fract, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast,
    Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]
  have h : (n + 1) / 2 + n / 2 = n := by omega
  linarith only [show (↑((n + 1) / 2 : ℕ) : ℝ) + ↑(n / 2 : ℕ) = n by exact_mod_cast h]

/-- **Lattice points in the disc of radius $\sqrt{n}$ via shifted floor sequences.** For every
natural number $n$, the number of pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + y^2 \le n$ equals
$4\,\mathcal{N}_{\lceil n/2 \rceil, 1/2, \{n/2\}, 1, 2} + 4\lfloor n/2 \rfloor + 1$, where
$\{n/2\}$ is the fractional part of $n/2$ and $\mathcal{N}_{N,\alpha,\nu,r,m}$ is the number of
$k \in \{1, \dots, N\}$ with $\lfloor (N - \nu)/k + \alpha \rfloor \equiv r \pmod m$. At $n = 0$
both sides are $1$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 39 (`jis-2024-24.2.5-prop-39`). -/
public theorem card_lattice_disc_eq_shiftedFloorResidueCount (n : ℕ) :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ n} =
      4 * shiftedFloorResidueCount ⌈(n : ℝ) / 2⌉₊ (1 / 2)
          (Int.fract ((n : ℝ) / 2)) 1 2 + 4 * (n / 2) + 1 := by
  let K := ⌈(n : ℝ) / 2⌉₊
  let P (k : ℕ) := (n / k + 1) / 2 % 2 = 1
  have hK : K = (n + 1) / 2 := (ceil_half n).1
  have hshift := shiftedFloorResidueCount_eq_card_filter_nat_div K n 1 2 (by decide)
    _ (ceil_half n).2 1 2
  have he : shiftedFloorResidueCount K (1 / 2) (Int.fract ((n : ℝ) / 2)) 1 2 =
      ((Icc 1 K).filter P).card := by
    rw [show (1 / 2 : ℝ) = (↑(1 : ℕ) / (↑(2 : ℕ) : ℝ)) by norm_num, hshift]
    congr 1
    apply filter_congr
    intro k hk
    have hd : (n + 1 * k) / (2 * k) = (n / k + 1) / 2 := by
      rw [Nat.mul_comm 2 k, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (mem_Icc.mp hk).1]
    rw [hd, Int.ModEq]
    change _ % (2 : ℤ) = 1 % 2 ↔ (n / k + 1) / 2 % 2 = 1
    omega
  have hs : (Icc 1 n).filter P = ((Icc 1 K).filter P) ∪ Ioc K n := by
    ext k
    simp only [mem_filter, mem_Icc, mem_union, mem_Ioc]
    by_cases hk : K < k ∧ k ≤ n
    · have hdiv : n / k = 1 := by
        have hk0 : 0 < k := by omega
        have := (Nat.div_lt_iff_lt_mul hk0).mpr (by omega : n < 2 * k)
        have := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hk.2 : 1 * k ≤ n)
        omega
      simp [P, hdiv]; omega
    · omega
  have hdis : Disjoint ((Icc 1 K).filter P) (Ioc K n) := disjoint_left.mpr fun _ hi hj =>
    (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp (mem_filter.mp hi).1).2
  let Q (p : ℤ × ℤ) := p.1 ^ 2 + p.2 ^ 2
  let g : ArithmeticFunction ℤ := ⟨fun d => ZMod.χ₄ (d : ZMod 4), by decide⟩
  have hz : Nat.card {p // Q p = 0} = 1 := by
    let : Unique {p // Q p = 0} := {
      default := ⟨(0,0), by simp [Q]⟩
      uniq p := by
        have h := p.2
        dsimp [Q] at h
        apply Subtype.ext
        exact Prod.ext (by nlinarith [sq_nonneg p.val.2, sq_nonneg p.val.1])
          (by nlinarith [sq_nonneg p.val.1, sq_nonneg p.val.2]) }
    exact Nat.card_unique
  have hf (j : ℕ) : Finite {p // Q p = j} := by dsimp [Q]; infer_instance
  have ht := shells_sum Q (fun p => by dsimp [Q]; positivity) hz 4 g (fun j hj => by
    have h := SumSquares.representationNumber_two_jacobi_count j hj
    rw [SumSquares.representationNumber_two_eq] at h
    simpa [Q, Nat.card_eq_fintype_card, g] using h) n
  change (Nat.card {p // Q p ≤ n} : ℤ) = 1 + 4 * ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), ZMod.χ₄ d at ht
  simp_rw [chiFour_sum] at ht
  have hcard : (∑ k ∈ Icc 1 n, if P k then (1 : ℤ) else 0) = ((Icc 1 n).filter P).card := by
    simp [sum_boole]
  rw [hcard, hs, card_union_of_disjoint hdis, Nat.card_Ioc, ← he] at ht
  change Nat.card {p // Q p ≤ n} = 4 * shiftedFloorResidueCount K _ _ 1 2 + 4 * (n / 2) + 1
  omega

private abbrev Pair := ℤ × ℤ
private abbrev form (z : Pair) : ℤ := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2
private def shell (n : ℕ) : Finset Pair :=
  let box := Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  (box ×ˢ box).filter (fun z => form z = n)

private theorem shell_mem (z : Pair) (n : ℕ) : z ∈ shell n ↔ form z = n := by
  simp only [shell, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro h
  dsimp [form] at h
  constructor <;> constructor <;>
    nlinarith only [h, sq_nonneg (z.1 + z.2), sq_nonneg z.1, sq_nonneg z.2,
      sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1), sq_nonneg (z.2 - 1), sq_nonneg (z.2 + 1)]

private def shellEquiv (n : ℕ) : {z : Pair // form z = n} ≃ ↥(shell n) :=
  Equiv.subtypeEquivRight fun z => (shell_mem z n).symm

private abbrev reps (n : ℕ) : ℤ := (shell n).card

private theorem reps_one : reps 1 = 6 := by decide +kernel

private def times (u z : Pair) : Pair :=
  (u.1 * z.1 - u.2 * z.2, u.2 * z.1 + (u.1 + u.2) * z.2)
private def conjE (u : Pair) : Pair := (u.1 + u.2, -u.2)
private def scaleE (k : ℤ) (z : Pair) : Pair := (k * z.1, k * z.2)

private lemma norm_times (u z : Pair) : form (times u z) = form u * form z := by
  dsimp [times, form]; ring
private lemma norm_conj (u : Pair) : form (conjE u) = form u := by dsimp [form, conjE]; ring
private lemma double_conj (u : Pair) : conjE (conjE u) = u := by ext <;> simp [conjE]
private lemma norm_scale (k : ℤ) (z : Pair) : form (scaleE k z) = k ^ 2 * form z := by
  dsimp [scaleE, form]; ring
private lemma adjugate (u z : Pair) : times (conjE u) (times u z) = scaleE (form u) z := by
  apply Prod.ext <;> dsimp [times, conjE, scaleE, form] <;> ring
private lemma times_scale (u : Pair) (k : ℤ) (z : Pair) :
    times u (scaleE k z) = scaleE k (times u z) := by
  apply Prod.ext <;> dsimp [times, scaleE] <;> ring
private lemma scale_inj {k : ℤ} (hk : k ≠ 0) : Function.Injective (scaleE k) :=
  fun _ _ e => Prod.ext (mul_left_cancel₀ hk (congrArg Prod.fst e))
    (mul_left_cancel₀ hk (congrArg Prod.snd e))
private lemma times_inj {u : Pair} (hu : form u ≠ 0) : Function.Injective (times u) := by
  intro a b h
  apply scale_inj hu
  simpa only [adjugate] using congrArg (times (conjE u)) h

private abbrev line (p : ℕ) (u z : Pair) : ZMod p := (u.1 : ZMod p) * z.2 - u.2 * z.1
private abbrev zeroMod (p : ℕ) (z : Pair) : Prop := (z.1 : ZMod p) = 0 ∧ (z.2 : ZMod p) = 0
private lemma zeroMod_iff (p : ℕ) (z : Pair) : zeroMod p z ↔ ∃ w, z = scaleE p w := by
  rw [zeroMod, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨(a,b), Prod.ext ha hb⟩
  · rintro ⟨w, rfl⟩; exact ⟨⟨w.1, rfl⟩, ⟨w.2, rfl⟩⟩

private lemma norm_mod {p : ℕ} {u : Pair} (h : (p : ℤ) ∣ form u) :
    (u.1 : ZMod p) ^ 2 + u.1 * u.2 + u.2 ^ 2 = (0 : ZMod p) := by
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  simpa only [form, Int.cast_add, Int.cast_pow, Int.cast_mul] using h'

private lemma snd_ne {p : ℕ} (hp : p.Prime) {u : Pair} (hu : form u = p) :
    (u.2 : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hb
  have hz := norm_mod (p := p) (u := u) (hu ▸ dvd_rfl)
  have ha : (u.1 : ZMod p) = 0 := by simpa [hb] using hz
  obtain ⟨w, rfl⟩ := (zeroMod_iff p u).mp ⟨ha, hb⟩
  rw [norm_scale] at hu
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p : ℤ) * ((p : ℤ) * form w) = p * 1 := by linear_combination hu
  have hh := mul_left_cancel₀ hp' he
  have hdiv : (p : ℤ) ∣ 1 := ⟨_, hh.symm⟩
  have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hdiv
  have := hp.two_le
  omega

-- The image of multiplication by an element of prime norm is one line modulo the prime.
private lemma mem_times_image {p : ℕ} (hp : p.Prime) {u : Pair} (hu : form u = p)
    (n : ℕ) (z : Pair) : z ∈ (shell n).image (times u) ↔ z ∈ shell (p * n) ∧ line p u z = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmod := norm_mod (p := p) (u := u) (hu ▸ dvd_rfl)
  constructor
  · rintro hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    refine ⟨(shell_mem ..).mpr (by rw [norm_times, hu, (shell_mem ..).mp hw, Nat.cast_mul]), ?_⟩
    dsimp [line, times]; push_cast; linear_combination (w.2 : ZMod p) * hmod
  · rintro ⟨hz, hL⟩
    have hadj : zeroMod p (times (conjE u) z) := by
      dsimp [zeroMod, times, conjE]; push_cast
      constructor
      · apply mul_left_cancel₀ (snd_ne hp hu)
        rw [mul_zero]
        dsimp [line] at hL
        linear_combination (z.2 : ZMod p) * hmod - ((u.1 : ZMod p) + u.2) * hL
      · dsimp [line] at hL; linear_combination hL
    obtain ⟨w, hw⟩ := (zeroMod_iff ..).mp hadj
    have hinv := congrArg (times u) hw
    have ht : times u (times (conjE u) z) = scaleE p z := by
      simpa only [double_conj, norm_conj, hu] using adjugate (conjE u) z
    rw [ht, times_scale] at hinv
    have he := scale_inj hp' hinv
    refine mem_image.mpr ⟨w, (shell_mem ..).mpr ?_, he.symm⟩
    have h := (shell_mem ..).mp hz
    rw [he, norm_times, hu, Nat.cast_mul] at h
    exact mul_left_cancel₀ hp' h

private lemma ramified_trace :
    ∀ x y : ZMod 3, x ^ 2 + x * y + y ^ 2 = 0 → 2 * x + y = 0 := by decide

private abbrev scaledPart (p n : ℕ) : Finset Pair :=
  (shell (p * n)).filter (zeroMod p)

private lemma card_scaledPart {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((scaledPart p n).card : ℤ) = if p ∣ n then reps (n / p) else 0 := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmem (w : Pair) : scaleE p w ∈ shell (p * n) ↔ (p : ℤ) * form w = n := by
    rw [shell_mem, norm_scale, Nat.cast_mul, sq, mul_assoc, mul_right_inj' hp']
  by_cases hd : p ∣ n
  · obtain ⟨t, rfl⟩ := hd
    have he : scaledPart p (p * t) = (shell t).image (scaleE p) := by
      ext z
      simp only [scaledPart, mem_filter, zeroMod_iff, mem_image]
      constructor
      · rintro ⟨hz, w, rfl⟩
        have h := (hmem w).mp hz
        rw [Nat.cast_mul] at h
        exact ⟨w, (shell_mem ..).mpr (mul_left_cancel₀ hp' h), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hmem w).mpr (by rw [(shell_mem ..).mp hw, Nat.cast_mul]), w, rfl⟩
    simp [he, card_image_of_injective _ (scale_inj hp'), hp.pos]
  · have hempty : scaledPart p n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz, hv⟩ := mem_filter.mp hz
      obtain ⟨w, rfl⟩ := (zeroMod_iff ..).mp hv
      apply hd
      exact Int.natCast_dvd_natCast.mp ⟨form w, ((hmem w).mp hz).symm⟩
    simp [hempty, hd]

open EisensteinWeightOne (chiNegThree sigmaChi)

private lemma inert_vanish {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) {z : Pair}
    (hz : (p : ℤ) ∣ form z) : zeroMod p z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := norm_mod hz
  let x : ZMod p := z.1
  let y : ZMod p := z.2
  change x ^ 2 + x * y + y ^ 2 = 0 at h
  have h3 : x ^ 3 = y ^ 3 := by linear_combination (x - y) * h
  have he : x = y := ((ZMod.cube_eq_iff_eq_inverse_power hp2 (y ^ 3) x).mp h3).trans
    ((ZMod.cube_eq_iff_eq_inverse_power hp2 (y ^ 3) y).mp rfl).symm
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hn := (ZMod.natCast_eq_zero_iff _ _).mp (show ((3 : ℕ) : ZMod p) = 0 by exact_mod_cast h0)
    rcases (Nat.dvd_prime Nat.prime_three).mp hn with h1 | h1 <;> omega
  rw [he] at h
  have hzero : (3 : ZMod p) * y ^ 2 = 0 := by linear_combination h
  have hy := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hthree)
  exact ⟨he.trans hy, hy⟩

-- The two conjugate prime factors give two images. Their intersection is exactly the pairs
-- divisible by the rational prime; for the ramified prime the two lines coincide.
private lemma prime_recurrence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    reps (p * n) = reps n + chiNegThree p * (reps n - (if p ∣ n then reps (n / p) else 0)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← card_scaledPart hp n]
  have hd {z : Pair} (hz : z ∈ shell (p * n)) : (p : ℤ) ∣ form z := by
    rw [(shell_mem ..).mp hz, Nat.cast_mul]; exact dvd_mul_right ..
  by_cases hi : p % 3 = 2
  · have he : scaledPart p n = shell (p * n) :=
      filter_true_of_mem fun _ hz => inert_vanish hp hi (hd hz)
    simp [he, chiNegThree, hi, reps]
  have hcase : p = 3 ∨ p % 3 = 1 := by
    by_cases hd3 : 3 ∣ p
    · exact Or.inl (((Nat.dvd_prime hp).mp hd3).resolve_left (by decide)).symm
    · right; omega
  obtain ⟨a, b, hu⟩ := (prime_eisenstein_norm_rep_iff p hp).mpr hcase
  let u : Pair := (a, b)
  change form u = p at hu
  have huc := (norm_conj u).trans hu
  let A := (shell n).image (times u)
  let B := (shell n).image (times (conjE u))
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hA : A.card = (shell n).card := card_image_of_injective _ (times_inj (hu ▸ hp0))
  have hB : B.card = (shell n).card := card_image_of_injective _ (times_inj (huc ▸ hp0))
  have hU : A ∪ B = shell (p * n) := by
    ext z
    rw [mem_union, mem_times_image hp hu, mem_times_image hp huc]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hm := norm_mod (hd hz)
      have hv := norm_mod (p := p) (u := u) (hu ▸ dvd_rfl)
      have hprod : line p u z * line p (conjE u) z = 0 := by
        dsimp [line, conjE]; push_cast
        linear_combination (z.2 : ZMod p) ^ 2 * hv - (u.2 : ZMod p) ^ 2 * hm
      exact (mul_eq_zero.mp hprod).imp (And.intro hz) (And.intro hz)
  rcases hcase with h3 | hs
  · subst p
    have htr : (2 * (u.1 : ZMod 3) + u.2) = 0 := by
      have hv := norm_mod (p := 3) (u := u) (hu ▸ dvd_rfl)
      exact ramified_trace _ _ hv
    have he : B ⊆ A := by
      intro z hz
      obtain ⟨hz, hz'⟩ := (mem_times_image hp huc ..).mp hz
      apply (mem_times_image hp hu ..).mpr ⟨hz, ?_⟩
      dsimp [line, conjE] at hz' ⊢; push_cast at hz'
      linear_combination (z.2 : ZMod 3) * htr - hz'
    rw [union_eq_left.mpr he] at hU
    change ((shell _).card : ℤ) = _
    rw [← hU, hA]; simp [chiNegThree, reps]
  · have hb := snd_ne hp hu
    have ht : 2 * (u.1 : ZMod p) + u.2 ≠ 0 := by
      intro h
      have hv := norm_mod (p := p) (u := u) (hu ▸ dvd_rfl)
      have h0 : (3 : ZMod p) * (u.2 : ZMod p) ^ 2 = 0 := by
        linear_combination 4 * hv - (2 * (u.1 : ZMod p) + u.2) * h
      have h3 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hb)
      have hpd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have := hp.ne_one
      rcases (Nat.dvd_prime Nat.prime_three).mp hpd with h1 | h1 <;> omega
    have hI : A ∩ B = scaledPart p n := by
      ext z
      rw [mem_inter, mem_times_image hp hu, mem_times_image hp huc, scaledPart, mem_filter]
      dsimp [zeroMod, line, conjE]; push_cast
      constructor
      · rintro ⟨⟨hz, h1⟩, _, h2⟩
        have H : (2 * (u.1 : ZMod p) + u.2) * z.2 = 0 := by linear_combination h1 + h2
        have hy := (mul_eq_zero.mp H).resolve_left ht
        refine ⟨hz, ?_, hy⟩
        rw [hy, mul_zero, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hb
      · rintro ⟨hz, hx, hy⟩; simp [hx, hy, hz]
    have hc := card_union_add_card_inter A B
    rw [hU, hI, hA, hB] at hc
    simp only [chiNegThree, hs, ↓reduceIte, one_mul, reps]
    omega

private lemma chiNegThree_cast (n : ℕ) :
    (chiNegThree n : ℝ) = MathlibExt.NumberTheory.CharModThree.chi n := by
  simp [chiNegThree, MathlibExt.NumberTheory.CharModThree.chi]

private lemma chi_mul (a b : ℕ) : chiNegThree (a * b) = chiNegThree a * chiNegThree b := by
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_mul, chiNegThree_cast] using MathlibExt.NumberTheory.CharModThree.chi_mul a b

private lemma sigmaChi_mul {a b : ℕ} (h : a.Coprime b) :
    sigmaChi (a * b) = sigmaChi a * sigmaChi b := by
  simp only [sigmaChi, Nat.divisors_mul, Finset.mul_def, sum_image h.mul_injOn_divisors,
    sum_product, chi_mul, sum_mul_sum]

private lemma sigmaChi_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigmaChi (p ^ k) = ∑ i ∈ range (k + 1), chiNegThree p ^ i := by
  have h (i : ℕ) : chiNegThree (p ^ i) = chiNegThree p ^ i := by
    induction i with
    | zero => simp [chiNegThree]
    | succ i ih => rw [pow_succ, chi_mul, ih, pow_succ]
  simp [sigmaChi, Nat.divisors_prime_pow hp, h]

private lemma reps_prime_block {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (k : ℕ) :
    reps (p ^ k * m) = sigmaChi (p ^ k) * reps m := by
  have he (i : ℕ) : p * (p ^ i * m) = p ^ (i + 1) * m := by ring
  have hd (i : ℕ) : reps (p ^ (i + 1) * m) - reps (p ^ i * m) =
      chiNegThree p ^ (i + 1) * reps m := by
    induction i with
    | zero => simpa [hm, sub_eq_iff_eq_add, add_comm] using prime_recurrence hp m
    | succ i ih =>
      have hh := prime_recurrence hp (p ^ (i + 1) * m)
      rw [he] at hh
      have hx : p ∣ p ^ (i + 1) * m := ⟨_, (he i).symm⟩
      have hq : p ^ (i + 1) * m / p = p ^ i * m := by rw [← he]; simp [hp.pos]
      rw [ite_eq_left hx, hq, ih] at hh
      rw [hh, pow_succ (chiNegThree p) (i + 1)]; ring
  rw [sigmaChi_pow hp]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_mul, ← ih]; linarith [hd k]

private lemma reps_eq_sigmaChi (n : ℕ) (hn : 0 < n) : reps n = 6 * sigmaChi n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n; simpa [sigmaChi, chiNegThree] using reps_one
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have he0 : e ≠ 0 := by rintro rfl; simp_all
    have hm0 : 0 < m := by by_contra! h; simp [show m = 0 by omega] at he; omega
    have hlt : m < n := by
      have hg : 1 < p ^ e := one_lt_pow₀ hp.one_lt he0
      rw [he]; simpa using Nat.mul_lt_mul_of_pos_right hg hm0
    have h := ih m hlt hm0
    rw [he, reps_prime_block hp hm, sigmaChi_mul ((hp.coprime_iff_not_dvd.mpr hm).pow_left e), h]
    ring

private lemma sigmaChi_card (n : ℕ) : sigmaChi n =
    ((n.divisors.filter (fun d => d % 3 = 1)).card : ℤ) -
      (n.divisors.filter (fun d => d % 3 = 2)).card := by
  simp only [sigmaChi, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold chiNegThree; split_ifs <;> omega

/-- **Number of representations by $x^2 + xy + y^2$.** For every integer $n \ge 1$, the number
of pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + xy + y^2 = n$ equals
$6\,(d_{1,3}(n) - d_{2,3}(n))$, where $d_{r,3}(n)$ is the number of positive divisors of $n$
congruent to $r$ modulo $3$.

The paper cites this as Dickson, Exercise XXII.2.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 42 (`jis-2024-24.2.5-prop-42`). -/
public theorem card_eisenstein_form_eq (n : ℕ) (hn : 0 < n) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n} : ℤ) =
      6 * (((n.divisors.filter (fun d : ℕ => d % 3 = 1)).card : ℤ) -
        (n.divisors.filter (fun d : ℕ => d % 3 = 2)).card) := by
  rw [Nat.card_congr (shellEquiv n), Nat.card_eq_fintype_card, Fintype.card_coe,
    ← sigmaChi_card]
  exact reps_eq_sigmaChi n hn

private theorem zeroShift (n : ℕ) : shiftedFloorResidueCount n 0 0 1 3 =
    ((Icc 1 n).filter fun d => n / d % 3 = 1).card := by
  have h : shiftedFloorResidueCount n 0 0 1 3 =
      ((Icc 1 n).filter (fun k => (↑(n / k) : ℤ) ≡ 1 [ZMOD 3])).card := by
    simpa using shiftedFloorResidueCount_eq_card_filter_nat_div n n 0 1 (by decide) 0 (by simp) 1 3
  rw [h]
  congr 1
  apply filter_congr
  intro k _
  change (↑(n / k) : ℤ) % 3 = 1 % 3 ↔ _
  omega

private theorem chi_sum (q : ℕ) :
    ∑ d ∈ Icc 1 q, chiNegThree d = if q % 3 = 1 then 1 else 0 := by
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_sum, chiNegThree_cast, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ← Icc_add_one_left_eq_Ioc, Nat.zero_add] using MathlibExt.NumberTheory.CharModThree.sum_chi q

/-- **Lattice points in the ellipse $x^2 + xy + y^2 \le n$.** For every natural number $n$, the
number of pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + xy + y^2 \le n$ equals
$6\,\mathcal{N}_{n,0,0,1,3} + 1$, where $\mathcal{N}_{n,0,0,1,3}$ is the number of
$k \in \{1, \dots, n\}$ with $\lfloor n/k \rfloor \equiv 1 \pmod 3$. At $n = 0$ both sides
are $1$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 43 (`jis-2024-24.2.5-cor-43`). -/
public theorem card_eisenstein_ellipse_eq (n : ℕ) :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ n} =
      6 * shiftedFloorResidueCount n 0 0 1 3 + 1 := by
  let g : ArithmeticFunction ℤ := ⟨chiNegThree, by decide⟩
  have hfinite (j : ℕ) : Finite {x : Pair // form x = j} := Finite.of_equiv _ (shellEquiv j).symm
  have hz : Nat.card {p : Pair // form p = 0} = 1 := by
    rw [show (0 : ℤ) = ↑(0 : ℕ) from rfl, Nat.card_congr (shellEquiv 0),
      Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel
  have h := shells_sum form (fun z => by
    dsimp [form]; nlinarith [sq_nonneg (z.1 + z.2), sq_nonneg z.1, sq_nonneg z.2]) hz 6 g
    (fun j hj => (card_eisenstein_form_eq j hj).trans (congrArg (6 * ·) (sigmaChi_card j).symm)) n
  change (Nat.card _ : ℤ) = 1 + 6 * ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), chiNegThree d at h
  simp_rw [chi_sum] at h
  rw [sum_boole, ← zeroShift] at h
  have hh : (Nat.card {p : Pair // form p ≤ n} : ℤ) =
      1 + 6 * (shiftedFloorResidueCount n 0 0 1 3 : ℤ) := by simpa using h
  exact_mod_cast hh.trans (add_comm _ _)

-- The value at the removable singularity x = 1 does not affect the integral.
private theorem integral_chi_three : (∫ x in (0 : ℝ)..1, (1 - x) / (1 - x ^ 3)) =
    Real.sqrt 3 * Real.pi / 9 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hspos : 0 < Real.sqrt 3 := by positivity
  have hh : (∫ x in (0 : ℝ)..1, (1 - x) / (1 - x ^ 3)) =
      ∫ x in (0 : ℝ)..1, 4 * (Real.sqrt 3 ^ 2 + (2 * x - (-1)) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hp : 0 < 1 - x ^ 3 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    rw [hs]
    field_simp
    ring
  rw [hh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun x => (Real.sqrt 3 ^ 2 + x ^ 2)⁻¹) two_ne_zero (-1),
    integral_inv_sq_add_sq hspos.ne']
  have hq : 3 / Real.sqrt 3 = Real.sqrt 3 := (div_eq_iff hspos.ne').mpr (by nlinarith)
  have harc : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
    linarith [Real.arctan_inv_of_pos hspos, Real.arctan_inv_sqrt_three]
  norm_num [hq, harc, one_div, Real.arctan_inv_sqrt_three]
  field_simp; nlinarith [congrArg (· * Real.pi) hs]

/-- **Lattice points in the ellipse $x^2 + xy + y^2 \le n$, asymptotically.** There is a real
constant $C$ such that for every integer $n \ge 1$, the number $E(n)$ of pairs
$(x, y) \in \mathbb{Z}^2$ with $x^2 + xy + y^2 \le n$ satisfies
$\bigl| E(n) - \tfrac{2}{3}\sqrt{3}\,\pi n \bigr| \le C\sqrt{n}$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 45 (`jis-2024-24.2.5-cor-45`). -/
public theorem card_eisenstein_ellipse_asymptotic :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ n} : ℝ) -
          2 / 3 * Real.sqrt 3 * Real.pi * n| ≤ C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := (shiftedFloorResidueCount_asymptotic_integral 3 (by decide) 0 0
    le_rfl zero_lt_one le_rfl zero_lt_one).1
  refine ⟨6 * C + 1, fun n hn => ?_⟩
  have h := hC n hn (by simp)
  simp only [neg_zero, zero_mul, sub_zero, zero_div, Real.rpow_zero, mul_one, zero_add,
    integral_chi_three] at h
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [card_eisenstein_ellipse_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, abs_le]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

/-- **Lattice points in a disc of the hexagonal lattice.** Let $\omega = e^{2\pi i/3}$, so that
$\mathbb{Z} + \mathbb{Z}\omega$ is the hexagonal (triangular) lattice whose neighboring points are
one unit apart. For every natural number $n$, the number of pairs $(x, y) \in \mathbb{Z}^2$ with
$|x + y\omega| \le \sqrt{n}$ equals $1 + 6\,\mathcal{N}_{n,0,0,1,3}$, where
$\mathcal{N}_{n,\alpha,\nu,r,m}$ is the number of $k \in \{1, \dots, n\}$ with
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$. Moreover, $\mathcal{N}_{n,0,0,1,3}$ is
the number of terms of $\lfloor n/1 \rfloor, \dots, \lfloor n/n \rfloor$ that are congruent to
$1$ modulo $3$.

Every hexagonal lattice with unit spacing is congruent to this one, so this counts the lattice
points in any closed disc of radius $\sqrt{n}$ centered at a lattice point.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 47 (`jis-2024-24.2.5-cor-47`). -/
public theorem card_hexagonal_lattice_disc_eq (n : ℕ) :
    Nat.card {p : ℤ × ℤ //
        ‖(p.1 : ℂ) + p.2 * Complex.exp (2 * Real.pi / 3 * Complex.I)‖ ≤
          Real.sqrt n} =
      1 + 6 * shiftedFloorResidueCount n 0 0 1 3 ∧
    shiftedFloorResidueCount n 0 0 1 3 =
      ((Finset.Icc 1 n).filter (fun k => n / k % 3 = 1)).card := by
  refine ⟨?_, zeroShift n⟩
  rw [add_comm, ← card_eisenstein_ellipse_eq]
  apply Nat.card_congr
  apply ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)).subtypeEquiv
  rintro ⟨x,y⟩
  let t : ℝ := 2 * Real.pi / 3
  have ht : t = Real.pi - Real.pi / 3 := by dsimp [t]; ring
  have hcos : Real.cos t = -(1/2 : ℝ) := by rw [ht, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin t = Real.sqrt 3 / 2 := by rw [ht, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hex : 2 * (Real.pi : ℂ) / 3 = (t : ℂ) := by simp [t]
  change ‖(x : ℂ) + (y : ℂ) * Complex.exp (_ * Complex.I)‖ ≤ Real.sqrt n ↔
    x ^ 2 + x * (-y) + (-y)^2 ≤ (n : ℤ)
  rw [hex, Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin,
    zero_mul, zero_add, sub_zero, add_zero]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have he : ((x : ℝ) + y * -(1/2 : ℝ)) ^ 2 + ((y : ℝ) * (Real.sqrt 3/2)) ^ 2 =
      (x : ℝ)^2 + x * (-(y : ℝ)) + (-(y : ℝ))^2 := by linear_combination (y : ℝ)^2 / 4 * hs
  rw [← sq, ← sq, he]
  exact_mod_cast Iff.rfl

end MetaMathlibExt
