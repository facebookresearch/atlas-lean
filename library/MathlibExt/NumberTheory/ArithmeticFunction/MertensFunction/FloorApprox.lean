/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Tools
import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.SmallRange
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A floor-function approximation bound for the Mertens function

Let `p` and `q` be two lists of positive integers, each with at most `1103` entries, whose
reciprocal sums differ by at most `10⁻⁵`, and let
`r(n) = 1 + ∑_{a ∈ p} ⌊n / a⌋ - ∑_{b ∈ q} ⌊n / b⌋`.
`MetaMathlibExt.FloorApprox.bound` states that, for every real `x ≥ 0` and every natural number
`Y`, the Mertens function `M(x) = ∑_{1 ≤ k ≤ x} μ(k)` satisfies
`|M(x)| ≤ 1103 + (10⁻⁵ + 1104 / (Y + 1)) x + (1 + |r(Y)|) / 2 +
  ∑_{n = 1}^{Y} (x |r(n)| / n² + |r(n) - r(n - 1)| / 2)`.
-/

namespace MetaMathlibExt.FloorApprox

open Finset BalazardBordelles
open scoped ArithmeticFunction.Moebius

/-- `quot p n = ∑_{a ∈ p} ⌊n / a⌋`, with natural-number division. -/
@[expose] public def quot (p : List ℕ) (n : ℕ) := (p.map (fun d => n / d)).sum
/-- The floor-function combination `r(n) = 1 + ∑_{a ∈ p} ⌊n / a⌋ - ∑_{b ∈ q} ⌊n / b⌋`. -/
@[expose] public def res (p q : List ℕ) (n : ℕ) : ℤ := 1 + (quot p n : ℤ) - quot q n
/-- `slope p = ∑_{a ∈ p} 1 / a`, a real number. -/
@[expose] public noncomputable def slope (p : List ℕ) := (p.map (fun d => (1 : ℝ) / d)).sum

private lemma floor_conv {N : ℕ} {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ Icc 1 N, (μ j : ℝ) * (((N / j) / d : ℕ) : ℝ) = if d ≤ N then 1 else 0 := by
  have he (j : ℕ) : N / j / d = N / d / j := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp_rw [he]
  rw [← sum_subset (Icc_subset_Icc_right (Nat.div_le_self N d)) (by
    intro j hj hn
    have h₁ := (mem_Icc.mp hj).1
    have h₂ : N / d < j := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨h₁,h⟩)
    simp [Nat.div_eq_of_lt h₂])]
  split
  · rename_i h
    exact sum_moebius_div_floor_eq_one (Nat.div_pos h hd)
  · rename_i h
    simp [Nat.div_eq_of_lt (lt_of_not_ge h)]

private lemma list_conv {N : ℕ} (p : List ℕ) (hp : ∀ d ∈ p, 1 ≤ d) :
    (∑ j ∈ Icc 1 N, (μ j : ℝ) * quot p (N / j)) =
      ((p.map fun d => if d ≤ N then 1 else 0).sum : ℝ) := by
  induction p with
  | nil => simp [quot]
  | cons a p ih =>
    simp only [List.forall_mem_cons] at hp
    have he (j : ℕ) : quot (a :: p) j = j / a + quot p j := by simp [quot]
    simp only [he, Nat.cast_add, mul_add, sum_add_distrib, floor_conv hp.1, ih hp.2,
      List.map_cons, List.sum_cons]

private lemma list_le (p : List ℕ) (N : ℕ) :
    0 ≤ ((p.map fun d => if d ≤ N then 1 else 0).sum : ℝ) ∧
    ((p.map fun d => if d ≤ N then 1 else 0).sum : ℝ) ≤ p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    split <;> constructor <;> linarith

private lemma list_error (p : List ℕ) (hp : ∀ d ∈ p, 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * slope p - quot p ⌊t⌋₊ ∧ t * slope p - quot p ⌊t⌋₊ ≤ p.length := by
  induction p with
  | nil => simp [quot, slope]
  | cons a p ih =>
    simp only [List.forall_mem_cons] at hp
    have hh := ih hp.2
    have he (j : ℕ) : quot (a :: p) j = j / a + quot p j := by simp [quot]
    have hs : slope (a :: p) = 1 / (a : ℝ) + slope p := by simp [slope]
    rw [hs, mul_add, mul_one_div, he, Nat.cast_add, ← Nat.floor_div_natCast,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    have hl := Nat.floor_le (show 0 ≤ t / (a : ℝ) by positivity)
    have hu := Nat.lt_floor_add_one (t / (a : ℝ))
    constructor <;> linarith

/-- The cost of the step from `n` to `n + 1` in `bound`:
`x |r(n + 1)| / (n + 1)² + |r(n + 1) - r(n)| / 2`, where `r = res p q`. -/
@[expose] public noncomputable def cost (p q : List ℕ) (x : ℝ) (n : ℕ) :=
  x * |(res p q (n + 1) : ℝ)| / ((n : ℝ) + 1) ^ 2 +
    |(res p q (n + 1) : ℝ) - res p q n| / 2

private noncomputable def tail (p q : List ℕ) (x : ℝ) (n : ℕ) :=
  ∑ j ∈ Icc 1 ⌊x / ((n : ℝ) + 1)⌋₊, (μ j : ℝ) * res p q ⌊x / j⌋₊

private noncomputable def corrected (p q : List ℕ) (x : ℝ) (n : ℕ) :=
  |tail p q x n| + (x / ((n : ℝ) + 1) - ⌊x / ((n : ℝ) + 1)⌋₊ - 1 / 2) * |(res p q n : ℝ)|

private lemma tail_le (p q : List ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |tail p q x n| ≤ |tail p q x (n + 1)| +
      ((⌊x / ((n : ℝ) + 1)⌋₊ : ℝ) - ⌊x / ((n : ℝ) + 1 + 1)⌋₊) * |(res p q (n + 1) : ℝ)| := by
  set a := ⌊x / ((n : ℝ) + 1 + 1)⌋₊
  set b := ⌊x / ((n : ℝ) + 1)⌋₊
  have hle : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_left hx (by positivity) (by linarith))
  have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]; omega
  have hf : ∀ j ∈ Ioc a b, ⌊x / (j : ℝ)⌋₊ = n + 1 := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h₃ := (Nat.floor_lt (by positivity : 0 ≤ x / ((n : ℝ) + 1 + 1))).mp h₁
    have h₄ := (Nat.le_floor_iff (by positivity : 0 ≤ x / ((n : ℝ) + 1))).mp h₂
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hj0, div_lt_iff₀ hj0]
    push_cast
    rw [div_lt_iff₀ (by positivity)] at h₃
    rw [le_div_iff₀ (by positivity)] at h₄
    constructor <;> linarith only [h₃,h₄]
  unfold tail
  rw [Nat.cast_add, Nat.cast_one, he, sum_union hd]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ioc a b, |(res p q (n + 1) : ℝ)| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, hf j hj]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j))
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hle]

private lemma corrected_le (p q : List ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    corrected p q x n ≤ corrected p q x (n + 1) + cost p q x n := by
  let y := x / ((n : ℝ) + 1)
  let a := (res p q n : ℝ)
  let b := (res p q (n + 1) : ℝ)
  have h₁ : |y - ⌊y⌋₊ - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    have hy0 := Nat.floor_le (by unfold y; positivity : 0 ≤ y)
    constructor <;> linarith [Nat.lt_floor_add_one y]
  have h₂ : (y - ⌊y⌋₊ - 1 / 2) * (|a| - |b|) ≤ 1 / 2 * |b - a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm b a]
    exact mul_le_mul h₁ (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _) (by norm_num)
  have h₃ : y - x / ((n : ℝ) + 1 + 1) ≤ x / ((n : ℝ) + 1) ^ 2 := by
    unfold y
    rw [show x / ((n : ℝ) + 1) - x / ((n : ℝ) + 1 + 1) =
      x / (((n : ℝ) + 1) * (n + 1 + 1)) by field_simp; ring, sq]
    gcongr; linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg b)
  unfold a b y at *
  rw [div_mul_eq_mul_div] at h₄
  unfold corrected cost
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [h₂, h₄, tail_le p q hx n]

private lemma last {p q : List ℕ} (hp : ∀ d ∈ p, 1 ≤ d) (hq : ∀ d ∈ q, 1 ≤ d)
    (h₁ : p.length ≤ 1103) (h₂ : q.length ≤ 1103) (hs : |slope p - slope q| ≤ 0.00001)
    {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    |tail p q x N| ≤ 0.00001 * x + 1104 * (x / ((N : ℝ) + 1)) := by
  let b := ⌊x / ((N : ℝ) + 1)⌋₊
  let c := slope p - slope q
  have hm := abs_sum_moebius_div_le_one b
  have h₃ : |c * x * ∑ j ∈ Icc 1 b, (μ j : ℝ) / j| ≤ 0.00001 * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx]
    exact (mul_le_of_le_one_right (by positivity) hm).trans (mul_le_mul_of_nonneg_right hs hx)
  have h₄ : |tail p q x N - c * x * ∑ j ∈ Icc 1 b, (μ j : ℝ) / j| ≤
      1104 * (x / ((N : ℝ) + 1)) := by
    unfold tail
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 b, (1104 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [show (μ j : ℝ) * res p q ⌊x / j⌋₊ - c * x * ((μ j : ℝ) / j) =
          (μ j : ℝ) * ((res p q ⌊x / j⌋₊ : ℝ) - x / j * c) by ring, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j))).trans ?_
        have hp' := list_error p hp (by positivity : 0 ≤ x / (j : ℝ))
        have hq' := list_error q hq (by positivity : 0 ≤ x / (j : ℝ))
        unfold res c
        push_cast
        rw [abs_le]
        constructor <;> linarith [show (p.length : ℝ) ≤ 1103 by exact_mod_cast h₁,
          show (q.length : ℝ) ≤ 1103 by exact_mod_cast h₂]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  linarith only [h₃,h₄, abs_sub_abs_le_abs_sub (tail p q x N)
    (c * x * ∑ j ∈ Icc 1 b, (μ j : ℝ) / j)]

/-- **A floor-function approximation bound for the Mertens function.** Let `p` and `q` be lists
of positive integers with at most `1103` entries each and `|slope p - slope q| ≤ 10⁻⁵`, and let
`r(n) = 1 + ∑_{a ∈ p} ⌊n / a⌋ - ∑_{b ∈ q} ⌊n / b⌋` (`res p q`). For every real `x ≥ 0` and every
natural number `N`, the Mertens function `M(x) = ∑_{1 ≤ k ≤ x} μ(k)` (`mertensSum`) satisfies
`|M(x)| ≤ 1103 + (10⁻⁵ + 1104 / (N + 1)) x + (1 + |r(N)|) / 2 + ∑_{i < N} cost p q x i`, where
`cost p q x i = x |r(i + 1)| / (i + 1)² + |r(i + 1) - r(i)| / 2`. -/
public lemma bound {p q : List ℕ} (hp : ∀ d ∈ p, 1 ≤ d) (hq : ∀ d ∈ q, 1 ≤ d)
    (h₁ : p.length ≤ 1103) (h₂ : q.length ≤ 1103) (hs : |slope p - slope q| ≤ 0.00001)
    {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    |mertensSum x| ≤ 1103 + (0.00001 + 1104 / ((N : ℝ) + 1)) * x +
      (1 + |(res p q N : ℝ)|) / 2 + ∑ i ∈ range N, cost p q x i := by
  have h₀ : |mertensSum x| ≤ 1103 + |tail p q x 0| := by
    unfold mertensSum tail
    simp only [Nat.cast_zero, zero_add, div_one, Nat.floor_div_natCast, res, Int.cast_sub,
      Int.cast_add, Int.cast_one, Int.cast_natCast, mul_sub, mul_add, mul_one,
      sum_sub_distrib, sum_add_distrib]
    rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
    · simp [h]
    rw [list_conv _ hp, list_conv _ hq]
    have hP := list_le p ⌊x⌋₊
    have hQ := list_le q ⌊x⌋₊
    rw [abs_le]
    constructor <;> linarith [show (p.length : ℝ) ≤ 1103 by exact_mod_cast h₁,
      show (q.length : ℝ) ≤ 1103 by exact_mod_cast h₂, le_abs_self
        ((∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ)) + ((p.map fun d => if d ≤ ⌊x⌋₊ then 1 else 0).sum : ℝ) -
          ((q.map fun d => if d ≤ ⌊x⌋₊ then 1 else 0).sum : ℝ)), neg_le_abs
        ((∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ)) + ((p.map fun d => if d ≤ ⌊x⌋₊ then 1 else 0).sum : ℝ) -
          ((q.map fun d => if d ≤ ⌊x⌋₊ then 1 else 0).sum : ℝ))]
  have hg : corrected p q x 0 ≤ corrected p q x N + ∑ i ∈ range N, cost p q x i := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ]; linarith [corrected_le p q hx N]
  have hz : (res p q 0 : ℝ) = 1 := by simp [res, quot]
  have hL := last hp hq h₁ h₂ hs hx N
  have hU := Nat.lt_floor_add_one (x / ((N : ℝ) + 1))
  unfold corrected at hg
  rw [hz, abs_one, Nat.cast_zero, zero_add, div_one] at hg
  rw [add_mul, div_mul_eq_mul_div (1104 : ℝ)]
  rw [← mul_div_assoc] at hL
  linarith only [hg, h₀, hL, Nat.floor_le hx, mul_le_mul_of_nonneg_right hU.le
    (abs_nonneg (res p q N : ℝ))]

end MetaMathlibExt.FloorApprox
