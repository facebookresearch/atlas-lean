/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Cascade
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Piece

import MathlibExt.GraphTheory.HamiltonCyclePacking.Assembly
import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.GapDense
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseCore
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The packing theorem between two powers of the logarithm
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/- The certain random set is the whole set. -/
private theorem ex_one_weight {α : Type*} (E : Finset α) (f : Finset α → ℝ) :
    ex E 1 f = f E := by
  classical
  induction E using Finset.induction_on generalizing f with
  | empty => simp [ex]
  | insert e E he ih => rw [ex_insert he, ih]; ring

/-- Taking complements in `E` changes the product rate from `q` to `1 - q`. -/
theorem pr_compl {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ) (A : Finset α → Prop) :
    pr E (1 - q) A = pr E q fun S => A (E \ S) := by
  classical
  have h := ex_thin_sdiff 1 q E fun S => if A S then 1 else 0
  rw [ex_one_weight, one_mul] at h
  rw [pr_eq_ex, pr_eq_ex, h]

/-- For `n ≥ 100`, `0 ≤ q ≤ 1`, `qn ≥ 16 log n` and `p` equal to `q` or `1 - q`, some degree
differs from `pn` by at least `8 √(qn log n) + 2` with probability at most `1 / n³`. -/
theorem pr_degree_general {n : ℕ} (hn : 100 ≤ n) {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p = q ∨ p = 1 - q) (hqn : 16 * Real.log n ≤ q * n) :
    pr (completeBoard n) p (fun S => ∃ v, 8 * √(q * n * Real.log n) + 2 ≤
      |(#{y | s(v, y) ∈ S} : ℝ) - p * n|) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hM : 0 < q * n := by linarith
  have hs0 : 0 < 8 * √(q * n * Real.log n) := by positivity
  have hs : 8 * √(q * n * Real.log n) ≤ 2 * (q * n) := by
    have : √(q * n * Real.log n) ≤ q * n / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc q * n * Real.log n ≤ q * n * (q * n / 16) := by gcongr; linarith
        _ = _ := by ring
    linarith
  have h1 := (pr_degree_deviation (H := completeBoard n) (h := 1)
     (fun v => card_not_mem_completeBoard v)
    hq0 hq1 hs0 hs).trans (sqrt_deviation hn1 hM)
  rcases hpq with rfl | rfl
  · refine le_trans (pr_mono hq0 hq1 fun S _ h => ?_) h1
    obtain ⟨v, hv⟩ := h
    exact ⟨v, le_trans (by push_cast; linarith) hv⟩
  · rw [pr_compl]
    refine le_trans (pr_mono hq0 hq1 fun S hS h => ?_) h1
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    have h2 := card_star_sdiff hS v
    have h3 : #{u | s(v, u) ∈ completeBoard n} + 1 = n := by
      have h4 : ({u | s(v, u) ∈ completeBoard n} : Finset (Fin n)) = univ.erase v := by
        ext u; simp [mem_completeBoard, eq_comm]
      have := v.isLt
      rw [h4, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
    have h5 : (#{u | s(v, u) ∈ completeBoard n \ S} : ℝ) + #{u | s(v, u) ∈ S} + 1 = n := by
      exact_mod_cast (by omega : #{u | s(v, u) ∈ completeBoard n \ S} + #{u | s(v, u) ∈ S} + 1 = n)
    have h6 : (#{y | s(v, y) ∈ completeBoard n \ S} : ℝ) - (1 - q) * n =
        -((#{y | s(v, y) ∈ S} : ℝ) - q * n) - 1 := by linarith
    rw [h6] at hv
    have h7 := abs_sub (-((#{y | s(v, y) ∈ S} : ℝ) - q * n)) 1
    rw [abs_neg, abs_one] at h7
    push_cast
    linarith

/-- Cut, degree and splitting conditions on a set of pairs for correcting degrees. -/
private def Corrects (n : ℕ) (D : Finset (Sym2 (Fin n))) (p l : ℝ) (κ : ℕ) : Prop :=
  UpperPairs (fun x y => s(x, y) ∈ D) (2 * p) (48 * l) ∧
    ∃ S₁ ⊆ D, Even₂ n (p / 4) κ S₁ ∧ Even₂ n (p / 4) κ (D \ S₁)

private theorem pr_not_corrects_le {n κ : ℕ} {p : ℝ} (hn : 10 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hκ : 4 ≤ κ) (h1 : 400 * (n : ℝ) ≤ p / 4 * (κ : ℝ) ^ 2) (h2 : 400 * Real.log n ≤ p / 4 * n) :
    pr (completeBoard n) (p / 2) (fun D => ¬ Corrects n D p (Real.log n) κ) ≤
      20 / (n : ℝ) ^ 3 := by
  classical
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have E1 := pr_not_upper_le (n := n) hn (q := p / 2) (by linarith) (by linarith)
  have E2 := pr_no_split_le (ρ := p / 2) (q := 1 / 2) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (completeBoard n) (fun S => ¬ Even₂ n (p / 4) κ S)
    fun S => ¬ Even₂ n (p / 4) κ S
  have e1 : p / 2 * (1 / 2) = p / 4 := by ring
  have e2 : p / 2 * (1 - 1 / 2) = p / 4 := by ring
  rw [e1, e2] at E2
  have E3 := pr_not_even_le (n := n) hn (q := p / 4) (κ := κ) (by linarith) (by linarith) hκ0 h1 h2
  have E4 := (pr_or_le (E := completeBoard n) (ρ := p / 2) (by linarith) (by linarith)).trans
    (add_le_add E1 (E2.trans (add_le_add E3 E3)))
  refine le_trans (pr_mono (by linarith) (by linarith) fun D _ hno => ?_)
    (E4.trans (le_of_eq (by ring)))
  by_contra hall
  simp only [not_or, not_not] at hall
  have e3 : 4 * (p / 2) = 2 * p := by ring
  rw [e3] at hall
  exact hno hall

/-- If `g > 0` and `D ≥ 2g`, some positive `m` satisfies `g / 2 ≤ D / 2 ^ (m + 1) ≤ g` and
`2 ^ (m + 1) ≤ 2D / g`. -/
theorem exists_halving {D g : ℝ} (hg : 0 < g) (hgD : 2 * g ≤ D) :
    ∃ m : ℕ, 0 < m ∧ g / 2 ≤ D / 2 ^ (m + 1) ∧ D / 2 ^ (m + 1) ≤ g ∧
      (2 : ℝ) ^ (m + 1) ≤ 2 * D / g := by
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (x := D / (g / 2)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hk : 2 ≤ k := by
    by_contra hno
    have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hp : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  refine ⟨m, by omega, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; rw [pow_succ] at h2; linarith
  · rw [le_div_iff₀ hg]; linarith

/- The numerical estimates of the dense range. -/
private theorem dense_numerics {n : ℕ} {l p y : ℝ} (hl : 10 ^ 6 ≤ l) (hln : l = Real.log n)
    (hp1 : p ≤ 1)
    (hy : l ^ 35 ≤ y) (hyD : y ^ 2 ≤ p * n) : ∃ m κ : ℕ, 0 < m ∧ (m : ℝ) ≤ 2 * l ∧
      y / (8 * l ^ 2) ≤ p / 2 ^ (m + 1) * n ∧ p / 2 ^ (m + 1) * n ≤ y / (4 * l ^ 2) ∧ 4 ≤ κ ∧
      9 * y * l ≤ 3 / 16 * (p / 4) * κ ∧
      (72 * l ^ 3 + 1) * (2 * p * κ + 48 * l) + 9 * y * l + 48 * l ≤
        p / 4 * ((n : ℝ) - 1) / 4 ∧
      400 * (n : ℝ) ≤ p / 4 * (κ : ℝ) ^ 2 ∧ 400 * l ≤ p / 4 * n ∧
      10 ^ 6 * (y * l) ≤ p * n ∧ 0 < p := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hD0 : 0 < p * n := lt_of_lt_of_le (by positivity) hyD
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hD0; exact absurd hD0 (lt_irrefl _)
  have hp0 : 0 < p := pos_of_mul_pos_left hD0 hn0.le
  have hDn : p * n ≤ n := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(p * n) := ⟨_, rfl⟩
  have hr2 : r * r = p * n := by rw [hr]; exact Real.mul_self_sqrt hD0.le
  have hyr : y ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le hyD
  have hr0 : 0 < r := by linarith
  have mono : ∀ {i j : ℕ}, i ≤ j → l ^ i ≤ l ^ j := fun h => pow_le_pow_right₀ hl1 h
  have hr5 : 10 ^ 6 * l ^ 5 ≤ r := by
    calc 10 ^ 6 * l ^ 5 ≤ l * l ^ 5 := by gcongr
      _ = l ^ 6 := by ring
      _ ≤ l ^ 35 := mono (by norm_num)
      _ ≤ r := hy.trans hyr
  have hbig : 10 ^ 6 * (r * l ^ 5) ≤ p * n := by
    rw [← hr2]
    calc 10 ^ 6 * (r * l ^ 5) = r * (10 ^ 6 * l ^ 5) := by ring
      _ ≤ r * r := by gcongr
  have hl5 : l ≤ l ^ 5 := le_self_pow₀ hl1 (by norm_num)
  have hl45 : 10 ^ 6 * l ^ 4 ≤ l ^ 5 := by
    calc 10 ^ 6 * l ^ 4 ≤ l * l ^ 4 := by gcongr
      _ = _ := by ring
  have hrl : r * l ≤ r * l ^ 5 := by gcongr
  have hrl4 : 10 ^ 6 * (r * l ^ 4) ≤ r * l ^ 5 := by
    calc 10 ^ 6 * (r * l ^ 4) = r * (10 ^ 6 * l ^ 4) := by ring
      _ ≤ _ := by gcongr
  have hyl : y * l ≤ r * l := by gcongr
  have hr1 : 1 ≤ r := by
    have : 1 ≤ l ^ 5 := one_le_pow₀ hl1
    linarith
  have hlr : l ≤ r * l := by nlinarith
  -- the number of halvings
  obtain ⟨m, m0, m1, m2, m3⟩ := exists_halving (D := p * n)
    (g := y / (4 * l ^ 2)) (by positivity) (by
    have h1 : y / (4 * l ^ 2) ≤ y := div_le_self hy0.le (by nlinarith)
    have h2 : 1 * l ≤ r * l ^ 5 := by gcongr
    have h3 : y * 1 ≤ y * l := by gcongr
    linarith)
  have hm : (m : ℝ) ≤ 2 * l := by
    have h1 : (2 : ℝ) ^ (m + 1) ≤ 8 * n := by
      refine m3.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h2 : (1 : ℝ) ≤ y / (4 * l ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc 1 * (4 * l ^ 2) ≤ l * l ^ 2 := by rw [one_mul]; gcongr; linarith
          _ = l ^ 3 := by ring
          _ ≤ l ^ 35 := mono (by norm_num)
          _ ≤ y := hy
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne', ← hln] at h2
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h4 := Real.log_two_gt_d9
    have h5 := Real.log_two_lt_d9
    push_cast at h2
    rw [h3] at h2
    nlinarith
  -- the size of the exceptional sets
  obtain ⟨κ, k1, k2⟩ : ∃ κ : ℕ, (192 * (y * l) + 40 * r) / p ≤ κ ∧
      (κ : ℝ) ≤ (192 * (y * l) + 40 * r) / p + 1 :=
    ⟨⌈(192 * (y * l) + 40 * r) / p⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have k3 : 192 * (y * l) + 40 * r ≤ p * κ := by rw [div_le_iff₀ hp0] at k1; linarith
  have k4 : p * κ ≤ 192 * (y * l) + 40 * r + 1 := by
    calc p * κ ≤ p * ((192 * (y * l) + 40 * r) / p + 1) := by gcongr
      _ = 192 * (y * l) + 40 * r + p := by field_simp
      _ ≤ _ := by linarith
  have k5 : p * κ ≤ 233 * (r * l) := by
    have : r ≤ r * l := by nlinarith
    linarith
  have hyl0 : 0 < y * l := by positivity
  have hd1 : 9 * y * l = 9 * (y * l) := by ring
  refine ⟨m, κ, m0, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp0⟩
  · calc y / (8 * l ^ 2) = y / (4 * l ^ 2) / 2 := by field_simp; norm_num
      _ ≤ _ := m1.trans (le_of_eq (by ring))
  · exact le_trans (le_of_eq (by ring)) m2
  · have h1 : (4 : ℝ) ≤ κ := by
      have h2 : p * (κ : ℝ) ≤ κ := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
      linarith
    exact_mod_cast h1
  · rw [hd1]; linarith
  · have h1 : (72 * l ^ 3 + 1) * (2 * p * κ + 48 * l) ≤ 73 * l ^ 3 * (600 * (r * l)) := by
      have h3 : 1 ≤ l ^ 3 := one_le_pow₀ hl1
      gcongr <;> linarith
    have h2 : 73 * l ^ 3 * (600 * (r * l)) = 43800 * (r * l ^ 4) := by ring
    have h3 : p / 4 * ((n : ℝ) - 1) / 4 = p * n / 16 - p / 16 := by ring
    have h4 : 1 * 1 ≤ r * l ^ 5 := by gcongr; exact one_le_pow₀ hl1
    rw [h3, hd1]
    rw [h2] at h1
    linarith
  · have h1 : (40 * r) ^ 2 ≤ (p * κ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (40 * r) ^ 2 = 1600 * (p * n) := by rw [← hr2]; ring
    rw [h2] at h1
    refine le_of_mul_le_mul_left ?_ hp0
    linarith
  · linarith
  · have : 0 < r * l ^ 5 := by positivity
    linarith

/-- The first `m` terms of the geometric sum starting at `x / 4` with ratio `1 / 2` add up to
`x / 2 - x / 2 ^ (m + 1)`. -/
theorem sum_halves (x : ℝ) (m : ℕ) :
    ∑ i ∈ range m, x / 2 ^ (i + 2) = x / 2 - x / 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    field_simp
    ring

/-- For the stated stage sizes and nonnegative parameters, twice the total cycle count is bounded
above by `pn / 2` and below by this quantity less the truncation, slack and rounding errors. -/
theorem dense_sum_bounds {n m : ℕ} {p l : ℝ} {c : ℕ → ℕ} (hp0 : 0 < p) (hl0 : 0 < l)
    (hc : ∀ i, 2 * (c i : ℝ) ≤ p / 2 ^ (i + 2) * n ∧
      p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7 ≤ 2 * (c i : ℝ) + 2) :
    2 * ((∑ i ∈ range m, c i : ℕ) : ℝ) ≤ p * n / 2 ∧
      p * n / 2 - p / 2 ^ (m + 1) * n - p * n / l ^ 7 - 2 * m ≤
        2 * ((∑ i ∈ range m, c i : ℕ) : ℝ) := by
  push_cast
  rw [mul_sum]
  constructor
  · calc ∑ i ∈ range m, 2 * (c i : ℝ) ≤ ∑ i ∈ range m, p * n / 2 ^ (i + 2) :=
          sum_le_sum fun i _ => (hc i).1.trans (le_of_eq (by ring))
      _ = p * n / 2 - p * n / 2 ^ (m + 1) := sum_halves _ _
      _ ≤ _ := by
          have : 0 ≤ p * n / 2 ^ (m + 1) := by positivity
          linarith
  · have h1 : ∑ i ∈ range m, (p * n / 2 ^ (i + 2) * (1 - 1 / l ^ 7) - 2) ≤
        ∑ i ∈ range m, 2 * (c i : ℝ) :=
      sum_le_sum fun i _ => by
        have h2 := (hc i).2
        have h3 : p * n / 2 ^ (i + 2) * (1 - 1 / l ^ 7) =
            p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7 := by ring
        rw [h3]; linarith
    refine le_trans ?_ h1
    rw [sum_sub_distrib, ← sum_mul, sum_halves, sum_const, card_range, nsmul_eq_mul]
    have h5 : 0 ≤ p / 2 ^ (m + 1) * n / l ^ 7 := by positivity
    have h6 : 0 ≤ p * n / l ^ 7 := by positivity
    have h7 : (p * n / 2 - p * n / 2 ^ (m + 1)) * (1 - 1 / l ^ 7) =
        p * n / 2 - p / 2 ^ (m + 1) * n - p * n / l ^ 7 / 2 + p / 2 ^ (m + 1) * n / l ^ 7 := by
      ring
    rw [h7]
    linarith

/- The number of cycles for the first stage. -/
private theorem dense_count {D C : ℕ} {x e : ℝ} (h1 : 2 * (C : ℝ) ≤ x / 2)
    (h2 : x / 2 - x / 10 ^ 4 ≤ 2 * (C : ℝ)) (h3 : -(e - 1) ≤ D - x) (h4 : D - x ≤ e - 1)
    (h5 : 10 ^ 4 * e ≤ x) : C ≤ D / 2 ∧ ((D / 2 - C : ℕ) : ℝ) ≤ 101 / 100 * (x / 4) := by
  have h6 : C ≤ D / 2 := by
    have h7 : ((C * 2 : ℕ) : ℝ) ≤ D := by push_cast; linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by exact_mod_cast h7)
  refine ⟨h6, ?_⟩
  rw [Nat.cast_sub h6]
  have h7 := Nat.cast_div_le (α := ℝ) (m := D) (n := 2)
  push_cast at h7
  linarith

/- Estimates for the last member of the chain. -/
private theorem dense_facts {n : ℕ} {l y g ρ : ℝ} (hl : 10 ^ 6 ≤ l) (hy : l ^ 35 ≤ y)
    (hg : g = y / l ^ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (g1 : y / (8 * l ^ 2) ≤ ρ * n) (g2 : ρ * n ≤ y / (4 * l ^ 2)) :
    g / 8 ≤ ρ * n ∧ ρ * n ≤ g / 4 ∧ 0 < g ∧ g ≤ y ∧ l ^ 30 ≤ ρ * n ∧ y ≤ y * l ∧ 10 ^ 6 ≤ g ∧
      ρ * n / l ^ 8 ≤ ρ * n / 100 ∧ 1000 ≤ ρ * n / l ^ 8 ∧ ρ * n ≤ n ∧ 4 * l ^ 8 ≤ n ∧
      1 ≤ 9 * y * l := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have mono : ∀ {i j : ℕ}, i ≤ j → l ^ i ≤ l ^ j := fun h => pow_le_pow_right₀ hl1 h
  have g1' : g / 8 ≤ ρ * n := by rw [hg]; exact le_trans (le_of_eq (by ring)) g1
  have g2' : ρ * n ≤ g / 4 := by rw [hg]; exact g2.trans (le_of_eq (by ring))
  have hg33 : l ^ 33 ≤ g := by
    rw [hg, le_div_iff₀ (by positivity)]
    calc l ^ 33 * l ^ 2 = l ^ 35 := by ring
      _ ≤ y := hy
  have hg31 : 10 ^ 6 * l ^ 31 ≤ g := by
    calc 10 ^ 6 * l ^ 31 ≤ l * l ^ 31 := by gcongr
      _ = l ^ 32 := by ring
      _ ≤ l ^ 33 := mono (by norm_num)
      _ ≤ g := hg33
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg33
  have hgy : g ≤ y := by rw [hg]; exact div_le_self hy0.le (one_le_pow₀ hl1)
  have h30 : l ^ 30 ≤ ρ * n := by
    refine le_trans ?_ g1'
    have h1 : l ^ 30 * 8 ≤ l ^ 30 * l := by gcongr; linarith
    have h2 : l ^ 30 * l = l ^ 31 := by ring
    have h3 : 0 < l ^ 31 := by positivity
    linarith
  have hyy : y ≤ y * l := by nlinarith
  have hg1 : 10 ^ 6 ≤ g := by
    have : 1 ≤ l ^ 31 := one_le_pow₀ hl1
    linarith
  have hρn : ρ * n ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  refine ⟨g1', g2', hg0, hgy, h30, hyy, hg1, ?_, ?_, hρn, ?_, by linarith⟩
  · have : 0 ≤ ρ * n := by positivity
    gcongr
    calc (100 : ℝ) ≤ l := by linarith
      _ ≤ l ^ 8 := le_self_pow₀ hl1 (by norm_num)
  · rw [le_div_iff₀ (by positivity)]
    calc 1000 * l ^ 8 ≤ l * l ^ 8 := by gcongr; linarith
      _ = l ^ 9 := by ring
      _ ≤ l ^ 30 := mono (by norm_num)
      _ ≤ _ := h30
  · refine le_trans ?_ (h30.trans hρn)
    calc 4 * l ^ 8 ≤ l * l ^ 8 := by gcongr; linarith
      _ = l ^ 9 := by ring
      _ ≤ l ^ 30 := mono (by norm_num)

open Classical in
/- The deterministic part of the dense range. -/
private theorem hasCycles_of_dense : ∀ᶠ n : ℕ in Filter.atTop, ∀ (m κ κ' : ℕ) (p y l : ℝ)
    (c : ℕ → ℕ)
    (G : Finset (Sym2 (Fin n))) (U : ℕ → Finset (Sym2 (Fin n))) (x₀ : Fin n),
    10 ^ 6 ≤ l → l = Real.log n → 0 < p → p ≤ 1 → l ^ 35 ≤ y → 0 < m → (m : ℝ) ≤ 2 * l →
    y / (8 * l ^ 2) ≤ p / 2 ^ (m + 1) * n → p / 2 ^ (m + 1) * n ≤ y / (4 * l ^ 2) → 4 ≤ κ →
    9 * y * l ≤ 3 / 16 * (p / 4) * κ →
    (72 * l ^ 3 + 1) * (2 * p * κ + 48 * l) + 9 * y * l + 48 * l ≤ p / 4 * ((n : ℝ) - 1) / 4 →
    10 ^ 6 * (y * l) ≤ p * n →
    (∀ i, 2 * (c i : ℝ) ≤ p / 2 ^ (i + 2) * n ∧
      p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7 ≤ 2 * (c i : ℝ) + 2) →
    G ⊆ completeBoard n → U 0 = G → (∀ i < m + 1, U (i + 1) ⊆ U i) →
    Corrects n (U 0 \ U 1) p l κ →
    (∀ i < m, Piece n (U (i + 1) \ U (i + 1 + 1)) (p / 2 ^ (i + 2) * n) (c i)) →
    Splits n (U (m + 1)) (p / 2 ^ (m + 1)) l (p / 2 ^ (m + 1) * n / l ^ 8) κ' →
    (∀ v, |(#{u | s(v, u) ∈ G} : ℝ) - p * n| < 9 * y * l - 1) →
    (∀ v, v ≠ x₀ → (#{u | s(x₀, u) ∈ G} : ℝ) + y / l ^ 2 ≤ #{u | s(v, u) ∈ G}) →
    HasCycles G (#{u | s(x₀, u) ∈ G} / 2) := by
  filter_upwards [hasCycles_of_chain, Filter.eventually_ge_atTop 10] with n hchain hn m κ κ' p y l c
    G U x₀ hl hln hp0 hp1 hy hm hml g1 g2 hκ hE hflow hyD hc hG hU0 hU hcor hP hsp hdev hgap
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hDn : p * n ≤ n := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = p / 2 ^ (m + 1) := ⟨_, rfl⟩
  rw [← hρ] at g1 g2 hsp
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]; exact (div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans hp1
  -- the size of the gap
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = y / l ^ 2 := ⟨_, rfl⟩
  rw [← hg] at hgap
  obtain ⟨g1', g2', hg0, hgy, h30, hyy, hg1, hs8, h1000, hρn, hln8, hyl1⟩ :=
    dense_facts hl hy hg hρ0 hρ1 g1 g2
  -- the reserve in the last member
  obtain ⟨-, -, -, Dc, hDc, ⟨e3, e4⟩, e5⟩ := id hsp
  have hup := hsp.upper
  rw [← hln] at hup
  have hR := isReserve_of_star (x₀ := x₀) hn hl hln hρ0 hln8 h1000 hDc hup e3 e5
  have hRd : ∀ v, v ≠ x₀ → 9 / 10 * (ρ * n) - 1 ≤
      #{p | s(v, p) ∈ (U (m + 1) \ Dc) \ starOf (U (m + 1)) x₀} := fun v hv =>
    card_star_reserve hρ1 hs8 hsp.deg e4 hv (by linarith)
  -- the degrees
  let d : ℕ → ℝ := fun i => if i < m then p / 2 ^ (i + 2) * n else ρ * n
  have d1 : ∀ i < m, d i = p / 2 ^ (i + 2) * n := fun i hi => ite_eq_left hi
  have d2 : d m = ρ * n := ite_eq_right (lt_irrefl m)
  have d3 : ∀ i ≤ m, ρ * n ≤ d i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · rw [d1 i h, hρ]
      gcongr p / ?_ * n
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact d2.ge
  have d4 : ∀ i ≤ m, d i ≤ n := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · rw [d1 i h]
      refine le_trans ?_ hDn
      gcongr
      exact div_le_self hp0.le (one_le_pow₀ (by norm_num))
    · rw [d2]; exact hρn
  obtain ⟨hup0, S₁, hS₁, e1, e2⟩ := hcor
  have hx₀ := abs_lt.mp (hdev x₀)
  -- the sum of the numbers of cycles
  obtain ⟨hsum1, hsum2⟩ := dense_sum_bounds (m := m) hp0 hl0 hc
  rw [← hρ] at hsum2
  have hl7 : p * n / l ^ 7 ≤ p * n / 10 ^ 6 := by
    gcongr
    exact hl.trans (le_self_pow₀ hl1 (by norm_num))
  obtain ⟨hN1, hN2⟩ := dense_count (D := #{u | s(x₀, u) ∈ G}) (x := p * n) (e := 9 * y * l)
    hsum1 (hsum2.trans' (by
      have h3 : l ≤ y * l := by nlinarith
      linarith : p * n / 2 - p * n / 10 ^ 4 ≤ _)) hx₀.1.le hx₀.2.le (by linarith)
  refine hchain m G U d c x₀ S₁ ((U (m + 1) \ Dc) \ starOf (U (m + 1)) x₀)
    (Dc \ starOf (U (m + 1)) x₀) (p / 4) (9 * y * l) (g / 8) (2 * p) (48 * l) κ hm hG hU0 hU hS₁
    (by positivity) hκ e1 e2 hup0 (by positivity) (by positivity)
    (fun i hi => by rw [d1 i hi]; exact hP i hi) ?_ (by rw [d2]; exact hR) ?_
    (by rw [d2]; exact hRd) (fun i hi => ⟨by rw [← hln]; exact h30.trans (d3 i hi), d4 i hi⟩)
    (by positivity) ?_ ?_ hyl1 hE ?_ ?_ ?_ ?_ ?_
  · exact union_subset (sdiff_subset.trans sdiff_subset) (sdiff_subset.trans hDc)
  · intro e he hx
    have h1 : e ∈ U (m + 1) ∧ e ∉ starOf (U (m + 1)) x₀ := by
      rcases mem_union.mp he with h | h
      · exact ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
      · exact ⟨hDc (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    exact h1.2 (mem_filter.mpr ⟨h1.1, hx⟩)
  · intro v hv
    have h1 := hgap v hv
    have h2 := (abs_lt.mp (hsp.deg v)).2
    push_cast at h2
    linarith
  · intro v
    have h1 := (abs_lt.mp (hdev v)).2
    linarith
  · have h1 : 9 * y * l / (g / 8) = 72 * l ^ 3 := by rw [hg]; field_simp; norm_num
    rw [h1]; exact hflow
  · exact hN1
  · rw [d1 0 hm]
    refine hN2.trans (le_of_eq ?_)
    ring
  · intro i hi
    rw [d1 (i + 1) hi]
    have h1 := (hc i).1
    have h2 : p / 2 ^ (i + 2) * n = 2 * (p / 2 ^ (i + 1 + 2) * n) := by
      rw [show i + 1 + 2 = (i + 2) + 1 by ring, pow_succ (2 : ℝ) (i + 2)]; field_simp
    rw [h2] at h1
    have h3 : 0 ≤ p / 2 ^ (i + 1 + 2) * n := by positivity
    linarith
  · rw [d2]
    have h1 := (hc (m - 1)).1
    rw [show m - 1 + 2 = m + 1 by omega, ← hρ] at h1
    have h2 : 0 ≤ ρ * n := by positivity
    linarith

/- A good chain is likely. -/
private theorem pr_no_dense_chain_le {n m κ κ' : ℕ} {p l : ℝ} {c : ℕ → ℕ} (hn : 100 ≤ n)
    (hln : l = Real.log n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hκ : 4 ≤ κ)
    (h1 : 400 * (n : ℝ) ≤ p / 4 * (κ : ℝ) ^ 2) (h2 : 400 * l ≤ p / 4 * n)
    (hpiece : ∀ i < m, pr (completeBoard n) (p / 2 ^ (i + 2))
      (fun D => ¬ Piece n D (p / 2 ^ (i + 2) * n) (c i)) ≤ 50 / (n : ℝ) ^ 3)
    (hlast : pr (completeBoard n) (p / 2 ^ (m + 1)) (fun D => ¬ Splits n D (p / 2 ^ (m + 1)) l
      (p / 2 ^ (m + 1) * n / l ^ 8) κ') ≤ 50 / (n : ℝ) ^ 3) :
    pr (completeBoard n) p (fun G => ¬ ∃ U : ℕ → Finset (Sym2 (Fin n)), U 0 = G ∧
      (∀ i < m + 1, U (i + 1) ⊆ U i) ∧ Corrects n (U 0 \ U 1) p l κ ∧
      (∀ i < m, Piece n (U (i + 1) \ U (i + 1 + 1)) (p / 2 ^ (i + 2) * n) (c i)) ∧
      Splits n (U (m + 1)) (p / 2 ^ (m + 1)) l (p / 2 ^ (m + 1) * n / l ^ 8) κ') ≤
      (50 * m + 70) / (n : ℝ) ^ 3 := by
  classical
  let Bad : ℕ → Finset (Sym2 (Fin n)) → Prop := fun i D =>
    if i = 0 then ¬ Corrects n D p l κ else ¬ Piece n D (p / 2 ^ (i + 1) * n) (c (i - 1))
  have h3 := pr_no_chain_le (completeBoard n) (fun D => ¬ Splits n D (p / 2 ^ (m + 1)) l
    (p / 2 ^ (m + 1) * n / l ^ 8) κ') (m + 1) Bad p hp0.le hp1
  refine le_trans (pr_mono hp0.le hp1 fun G _ hno => ?_) (h3.trans ?_)
  · rintro ⟨U, u1, u2, u3⟩
    refine hno ⟨U, u1, fun i hi => (u2 i hi).1, ?_, fun i hi => ?_, not_not.mp u3⟩
    · have := (u2 0 (by omega)).2
      simp only [Bad, ite_true, not_not, zero_add] at this
      exact this
    · have := (u2 (i + 1) (by omega)).2
      simp only [Bad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, not_not,
        Nat.add_sub_cancel] at this
      exact this
  · rw [sum_range_succ']
    have e1 : pr (completeBoard n) (p / 2 ^ (0 + 1)) (Bad 0) ≤ 20 / (n : ℝ) ^ 3 := by
      have h4 := pr_not_corrects_le (n := n) (κ := κ) (by omega) hp0 hp1 hκ h1
        (by rw [← hln]; exact h2)
      rw [← hln] at h4
      simp only [Bad, ite_true, zero_add, pow_one]
      exact h4
    have e2 : ∑ i ∈ range m, pr (completeBoard n) (p / 2 ^ (i + 1 + 1)) (Bad (i + 1)) ≤
        ∑ _i ∈ range m, 50 / (n : ℝ) ^ 3 := by
      refine sum_le_sum fun i hi => ?_
      have h4 := hpiece i (mem_range.mp hi)
      simp only [Bad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact h4
    rw [sum_const, card_range, nsmul_eq_mul] at e2
    calc _ ≤ m * (50 / (n : ℝ) ^ 3) + 20 / (n : ℝ) ^ 3 + 50 / (n : ℝ) ^ 3 := by gcongr
      _ = _ := by ring

/-- There exists a minimum-degree vertex of the pair set `S`, and `S` contains a packing of size
half its degree rounded down. -/
def Optimal {n : ℕ} (S : Finset (Sym2 (Fin n))) : Prop :=
  ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S} ≤ #{u | s(v, u) ∈ S}) ∧
    HasCycles S (#{u | s(x₀, u) ∈ S} / 2)

open Filter Topology unitInterval in
/-- Given `ε > 0`, eventually the probability of failing optimal packing is at most `ε` uniformly
for `pn` and `(1 - p)n` both at least `(log n) ^ 70`. -/
theorem pr_no_dense_cycles (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ p : I,
    Real.log n ^ 70 ≤ p * n → Real.log n ^ 70 ≤ (1 - (p : ℝ)) * n →
    pr (completeBoard n) p (fun S => ¬ Optimal S) ≤ ε := by
  classical
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hasCycles_of_dense, pr_no_piece_le, pr_no_gap_dense (ε / 2) (by positivity),
    hlog.eventually_ge_atTop (10 ^ 6), tendsto_natCast_atTop_atTop.eventually_ge_atTop (1000 / ε),
    eventually_ge_atTop 100] with n hdet hpiece hgap hl hnε hn p hp hq
  obtain ⟨p, hp0', hp1⟩ := p
  simp only at hp hq
  have hgap' := hgap p hp0' hp1 (by
    refine le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hp) (by
    refine le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hq)
  obtain ⟨l, hlq⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hlq] at hl hp hq hgap'
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  obtain ⟨q, hq'⟩ : ∃ q, q = min p (1 - p) := ⟨_, rfl⟩
  rw [← hq'] at hgap'
  have hqe : p = q ∨ p = 1 - q := by
    rcases min_choice p (1 - p) with h | h
    · left; rw [hq', h]
    · right; rw [hq', h]; ring
  have hqn : l ^ 70 ≤ q * n := by
    rw [hq', min_mul_of_nonneg _ _ hn0.le]; exact le_min hp hq
  have hqp : q ≤ p := by rw [hq']; exact min_le_left _ _
  have hqn0 : 0 < q * n := lt_of_lt_of_le (by positivity) hqn
  have hq0 : 0 < q := pos_of_mul_pos_left hqn0 hn0.le
  obtain ⟨y, hy⟩ : ∃ y, y = √(n * q) := ⟨_, rfl⟩
  rw [← hy] at hgap'
  have hy2 : y ^ 2 = q * n := by rw [hy, Real.sq_sqrt (by positivity)]; ring
  have hy35 : l ^ 35 ≤ y := by
    rw [hy]
    refine Real.le_sqrt_of_sq_le ?_
    calc (l ^ 35) ^ 2 = l ^ 70 := by ring
      _ ≤ q * n := hqn
      _ = _ := by ring
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy35
  obtain ⟨m, κ, m0, hml, g1, g2, hκ, hE, hflow, k1, k2, hyD, hp0⟩ := dense_numerics hl hlq hp1 hy35
    (by rw [hy2]; gcongr)
  have hl2 : l ^ 30 ≤ p / 2 ^ (m + 1) * n := by
    refine le_trans ?_ g1
    rw [le_div_iff₀ (by positivity)]
    calc l ^ 30 * (8 * l ^ 2) = 8 * l ^ 32 := by ring
      _ ≤ l * l ^ 32 := by gcongr; linarith
      _ = l ^ 33 := by ring
      _ ≤ l ^ 35 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ y := hy35
  have hle : ∀ i : ℕ, p / 2 ^ i ≤ 1 := fun i =>
    (div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans hp1
  -- the numbers of cycles
  let c : ℕ → ℕ := fun i => ⌊(p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7) / 2⌋₊
  have hx : ∀ i, 0 ≤ p / 2 ^ (i + 2) * n / l ^ 7 ∧
      p / 2 ^ (i + 2) * n / l ^ 7 ≤ p / 2 ^ (i + 2) * n := fun i =>
    ⟨by positivity, div_le_self (by positivity) (one_le_pow₀ hl1)⟩
  have hc : ∀ i, 2 * (c i : ℝ) ≤ p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7 ∧
      p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7 ≤ 2 * (c i : ℝ) + 2 := fun i => by
    have h1 := hx i
    have h2 := Nat.floor_le (a := (p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7) / 2)
      (by linarith)
    have h3 := Nat.lt_floor_add_one ((p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7) / 2)
    constructor <;> simp only [c] <;> linarith
  -- the three events
  have hpieces : ∀ i < m, pr (completeBoard n) (p / 2 ^ (i + 2))
      (fun D => ¬ Piece n D (p / 2 ^ (i + 2) * n) (c i)) ≤ 50 / (n : ℝ) ^ 3 := by
    intro i hi
    refine hpiece (p / 2 ^ (i + 2)) (c i) (hle _) ?_ ?_
    · rw [← hlq]
      refine hl2.trans ?_
      gcongr p / ?_ * n
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [← hlq, abs_le]
      have h1 := hc i
      constructor <;> linarith
  have hdq : p / 2 ^ (m + 1) * n / n = p / 2 ^ (m + 1) := by field_simp
  obtain ⟨κ', j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12⟩ := piece_numerics
    (n := n) (d := p / 2 ^ (m + 1) * n) hl hl2 (by
      calc p / 2 ^ (m + 1) * n ≤ 1 * n := by gcongr; exact hle _
        _ = n := one_mul _)
  rw [hdq] at j9 j11
  have hlast := pr_not_splits_le (n := n) (κ := κ') (ρ := p / 2 ^ (m + 1)) hn hl hlq (hle _) hl2 j2
    j5 j6 j7 j8 j9 j10 j11
  have A1 := pr_no_dense_chain_le (c := c) hn hlq hp0 hp1 hκ k1 k2 hpieces hlast
  have A3 := pr_degree_general (n := n) (p := p) (q := q) hn hq0.le (hqp.trans hp1) hqe (by
    rw [← hlq]
    refine le_trans ?_ hqn
    calc 16 * l ≤ l * l := by gcongr; linarith
      _ = l ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hl1 (by norm_num))
  have A23 := (pr_or_le (E := completeBoard n) hp0.le hp1).trans (add_le_add hgap' A3)
  have A123 := (pr_or_le (E := completeBoard n) hp0.le hp1).trans (add_le_add A1 A23)
  refine le_trans (pr_mono hp0.le hp1 fun G hG hno => ?_) (A123.trans ?_)
  · by_contra hall
    simp only [not_or, not_not] at hall
    obtain ⟨⟨U, u1, u2, u3, u4, u5⟩, ⟨x₀, hx₀⟩, hdev⟩ := hall
    push Not at hdev
    have hdev' : ∀ v, |(#{u | s(v, u) ∈ G} : ℝ) - p * n| < 9 * y * l - 1 := fun v => by
      refine lt_of_lt_of_le (hdev v) ?_
      have h1 : √(q * n * Real.log n) ≤ y * l := by
        rw [← hlq, Real.sqrt_le_left (by positivity), mul_pow, hy2]
        calc q * n * l ≤ q * n * l ^ 2 := by
              gcongr; exact le_self_pow₀ hl1 (by norm_num)
          _ = _ := rfl
      have h2 : 1 ≤ y := (one_le_pow₀ hl1).trans hy35
      have h3 : 1 * l ≤ y * l := by gcongr
      linarith
    have key := hdet m κ κ' p y l c G U x₀ hl hlq hp0 hp1 hy35 m0 hml g1 g2 hκ hE hflow hyD
      (fun i => ⟨(hc i).1.trans (by linarith [hx i]), (hc i).2⟩) hG u1 u2 u3 u4 u5 hdev' hx₀
    refine hno ⟨x₀, fun v => ?_, key⟩
    by_cases hv : v = x₀
    · rw [hv]
    · have h1 := hx₀ v hv
      have h2 : 0 ≤ y / l ^ 2 := by positivity
      have h3 : (#{u | s(x₀, u) ∈ G} : ℝ) ≤ #{u | s(v, u) ∈ G} := by linarith
      exact_mod_cast h3
  · have hln : l ≤ n := by
      rw [hlq]
      exact (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    have h1 : (50 * (m : ℝ) + 70) / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 ≤ 200 / n := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hn0]
      have h2 : 50 * (m : ℝ) + 70 + 1 ≤ 200 * n := by linarith
      calc (50 * (m : ℝ) + 70 + 1) * n ≤ 200 * n * n := by gcongr
        _ = 200 * (n : ℝ) ^ 2 := by ring
        _ ≤ 200 * (n : ℝ) ^ 3 := by
            gcongr
            · linarith
            · norm_num
    have h2 : 200 / (n : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at hnε
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      linarith
    linarith

open Filter Topology unitInterval in
/-- For each `ε > 0` and all sufficiently large `n`, the packing probability is at least `1 - ε`
for every edge probability with both `n p` and `n (1 - p)` at least `(log n) ^ 70`. -/
theorem packProb_dense_polylog (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ p : I,
    Real.log n ^ 70 ≤ p * n → Real.log n ^ 70 ≤ (1 - (p : ℝ)) * n → 1 - ε ≤ packProb n p := by
  filter_upwards [pr_no_dense_cycles ε hε, Filter.eventually_ge_atTop 3] with n h hn p hp hq
  refine le_packProb_of_pr p (le_trans (pr_mono p.2.1 p.2.2 fun S _ hbad hgood => ?_) (h p hp hq))
  obtain ⟨x, hx, hc⟩ := hgood
  exact hbad ⟨x, hx, hc.hasHamPacking hn⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
