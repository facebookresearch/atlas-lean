/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.Combinatorics.Additive.GDifferenceBases
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Combinatorics.Additive.GDifferenceBasisScaling

/-!
# Convergence of the normalized difference basis numbers

For `g ≥ 1`, the ratio `η_g(n) / √n` converges to a positive limit, answering Kravitz's
question. The proof follows Schmutz and Tait: with `L = liminf η_g(n) / √n`, a fixed good
index `v` and a prime `q` in `[√(n/v), (1+c)√(n/v)]` give, by the Singer scaling bound,
`η_g(n) / √n ≤ (1+c) η_g(v) / √v + o(1)`, forcing the full limit to be `L`. The prime
intervals come from the prime number theorem: `π((1+c)x) - π(x) → ∞` since
`(1+c)x / log((1+c)x) - x / log x → ∞`.
-/

namespace MetaMathlibExt

open Filter
open scoped Topology

/-- The prime number theorem gives a prime in every `[x, (1+c)x]` for large `x`. -/
private theorem exists_prime_Icc_mul_self_of_large (c : ℝ) (hc : 0 < c) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ q : ℕ, q.Prime ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + c) * x := by
  apply Filter.eventually_atTop.mp
  filter_upwards [Nat.eventually_exists_prime_mem_Ioc hc] with x ⟨q, hq, hxq, hqx⟩
  exact ⟨q, hq, hxq.le, hqx⟩

@[expose] public section

/-- **Kravitz's question: the normalized difference basis numbers converge.** For a finite set
$A$ of integers and an integer $x$, write $r_{A-A}(x)$ for the number of ordered pairs
$(a, a') \in A \times A$ with $a - a' = x$. For every integer $g \ge 1$, let $\eta_g(n)$ be the
least size of a finite set $A$ of integers with $r_{A-A}(x) \ge g$ for every integer
$x \in [1, n]$. Then there is a real number $c > 0$ with $\eta_g(n) / \sqrt{n} \to c$ as
$n \to \infty$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Theorem 1 (`integers-2025-A77-thm-1`). -/
public theorem tendsto_diffBasisNumber_div_sqrt (g : ℕ) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (diffBasisNumber g n : ℝ) / Real.sqrt n) atTop (𝓝 c)
    := by
  have h_nonneg : ∀ n : ℕ, (0 : ℝ) ≤ (diffBasisNumber g n : ℝ) / Real.sqrt n := by
    intro n
    exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have h_upper : ∀ n : ℕ, (diffBasisNumber g n : ℝ) / Real.sqrt n ≤ 4 * (g : ℝ) := by
    intro n
    have hcor := diffBasisNumber_div_sqrt_le g n
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, Real.sqrt_zero, div_zero]
      positivity
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
        have h := Real.sqrt_le_sqrt hnR
        rw [Real.sqrt_one] at h
        exact h
      have hrec : (1 : ℝ) / Real.sqrt n ≤ 1 := by
        have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hsqrt1
        simpa using h
      have h2 : 2 * (1 + 1 / Real.sqrt (n : ℝ)) ≤ 4 := by linarith [hrec]
      have hle : 2 * (1 + 1 / Real.sqrt (n : ℝ)) * (g : ℝ) ≤ 4 * (g : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      exact hcor.trans hle
  have h_lower : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (2 * (g : ℝ)) ≤ (diffBasisNumber g n : ℝ) / Real.sqrt n := by
    filter_upwards [Filter.eventually_gt_atTop 1] with n hn
    exact sqrt_two_mul_le_diffBasisNumber_div_sqrt g n hn
  have B_le : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ => (diffBasisNumber g n : ℝ) / Real.sqrt n) :=
    Filter.isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall (fun n => h_upper n))
  have B_ge : Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ => (diffBasisNumber g n : ℝ) / Real.sqrt n) :=
    Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall (fun n => h_nonneg n))
  set L : ℝ := Filter.liminf (fun n : ℕ => (diffBasisNumber g n : ℝ) / Real.sqrt n)
    Filter.atTop with hL_def
  have hL_ge : Real.sqrt (2 * (g : ℝ)) ≤ L :=
    Filter.le_liminf_of_le B_le.isCoboundedUnder_ge h_lower
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hL_pos : (0 : ℝ) < L := by
    have hsqrt : (0 : ℝ) < Real.sqrt (2 * (g : ℝ)) :=
      Real.sqrt_pos.2 (mul_pos two_pos hgR)
    exact lt_of_lt_of_le hsqrt hL_ge
  have h_low : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      L - ε < (diffBasisNumber g n : ℝ) / Real.sqrt n := by
    intro ε hε
    exact Filter.eventually_lt_of_lt_liminf (sub_lt_self L hε) B_ge
  have h_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (diffBasisNumber g n : ℝ) / Real.sqrt n < L + ε := by
    intro ε hε
    obtain ⟨v, hv1, hav⟩ : ∃ v : ℕ, 1 < v ∧
        (diffBasisNumber g v : ℝ) / Real.sqrt v < L + ε / 2 := by
      by_contra hcon
      push Not at hcon
      have hev : ∀ᶠ v : ℕ in Filter.atTop,
          L + ε / 2 ≤ (diffBasisNumber g v : ℝ) / Real.sqrt v := by
        filter_upwards [Filter.eventually_gt_atTop 1] with v hv
        exact hcon v hv
      have hle : L + ε / 2 ≤ L :=
        Filter.le_liminf_of_le B_le.isCoboundedUnder_ge hev
      linarith
    set cc : ℝ := ε / (4 * (L + ε)) with hcc
    have hLε : (0 : ℝ) < L + ε := by linarith
    have hcc_pos : (0 : ℝ) < cc := by
      rw [hcc]
      exact div_pos hε (mul_pos (by norm_num) hLε)
    obtain ⟨X₀, hX₀⟩ := exists_prime_Icc_mul_self_of_large cc hcc_pos
    set E : ℝ := (diffBasisNumber g v : ℝ) with hE_def
    have hE_nonneg : (0 : ℝ) ≤ E := by
      rw [hE_def]
      exact Nat.cast_nonneg _
    set N0 : ℕ := max 2 (max ⌈X₀ ^ 2 * (v : ℝ)⌉₊ (⌈(4 * E / ε) ^ 2⌉₊ + 1)) with hN0
    have hN0_ge2 : 2 ≤ N0 := by
      rw [hN0]
      exact le_max_left _ _
    have hN0_ceil1 : ⌈X₀ ^ 2 * (v : ℝ)⌉₊ ≤ N0 := by
      rw [hN0]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hN0_ceil2 : ⌈(4 * E / ε) ^ 2⌉₊ + 1 ≤ N0 := by
      rw [hN0]
      exact (le_max_right _ _).trans (le_max_right _ _)
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    have hn2 : 2 ≤ n := hN0_ge2.trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_n : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hsqrt_v : (0 : ℝ) < Real.sqrt v := Real.sqrt_pos.2 hv_pos
    have hNv : X₀ ^ 2 * (v : ℝ) ≤ (N0 : ℝ) :=
      (Nat.le_ceil (X₀ ^ 2 * (v : ℝ))).trans (Nat.cast_le.mpr hN0_ceil1)
    have hnx : X₀ ≤ Real.sqrt ((n : ℝ) / (v : ℝ)) := by
      have h2 : X₀ ^ 2 * (v : ℝ) ≤ (n : ℝ) := hNv.trans (Nat.cast_le.mpr hn)
      have h1 : X₀ ^ 2 ≤ (n : ℝ) / (v : ℝ) := by
        rw [le_div_iff₀ hv_pos]
        exact h2
      have h3 : Real.sqrt (X₀ ^ 2) ≤ Real.sqrt ((n : ℝ) / (v : ℝ)) :=
        Real.sqrt_le_sqrt h1
      have h4 : Real.sqrt (X₀ ^ 2) = |X₀| := Real.sqrt_sq_eq_abs _
      rw [h4] at h3
      exact le_trans (le_abs_self _) h3
    obtain ⟨q, hq_prime, hxq, hqx⟩ := hX₀ _ hnx
    have hnqv : n ≤ q ^ 2 * v := by
      have hnpos : (0 : ℝ) ≤ (n : ℝ) / (v : ℝ) :=
        div_nonneg (le_of_lt hn_pos) (le_of_lt hv_pos)
      have hsq : (Real.sqrt ((n : ℝ) / (v : ℝ))) ^ 2 ≤ (q : ℝ) ^ 2 := by
        have hmul := mul_le_mul hxq hxq (Real.sqrt_nonneg _)
          (le_trans (Real.sqrt_nonneg _) hxq)
        rw [pow_two, pow_two]
        exact hmul
      rw [Real.sq_sqrt hnpos] at hsq
      have hvn : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
      have h1 : (n : ℝ) = ((n : ℝ) / (v : ℝ)) * (v : ℝ) :=
        (div_mul_cancel₀ _ hvn).symm
      have h2 : ((n : ℝ) / (v : ℝ)) * (v : ℝ) ≤ (q : ℝ) ^ 2 * (v : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (le_of_lt hv_pos)
      have h3 : ((q ^ 2 * v : ℕ) : ℝ) = (q : ℝ) ^ 2 * (v : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
      have hcast : (n : ℝ) ≤ ((q ^ 2 * v : ℕ) : ℝ) := by
        rw [h1, h3]
        exact h2
      exact_mod_cast hcast
    have hcor := diffBasisNumber_le_succ_mul g q n v hq_prime hnqv
    have hcorR : (diffBasisNumber g n : ℝ) ≤ ((q : ℝ) + 1) * E := by
      have h : (diffBasisNumber g n : ℝ) ≤ (((q + 1) * diffBasisNumber g v : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcor
      push_cast at h
      simp only [hE_def]
      exact h
    have hsimp : (((q : ℝ) + 1) * E) / Real.sqrt n
        = (q : ℝ) * E / Real.sqrt n + E / Real.sqrt n := by
      rw [add_mul, one_mul, add_div]
    have hsqrt_div : Real.sqrt ((n : ℝ) / (v : ℝ))
        = Real.sqrt n / Real.sqrt v :=
      Real.sqrt_div (le_of_lt hn_pos) _
    have hqE : (q : ℝ) * E / Real.sqrt n
        ≤ (1 + cc) * ((diffBasisNumber g v : ℝ) / Real.sqrt v) := by
      have h1 : (q : ℝ) * E / Real.sqrt n
          ≤ ((1 + cc) * Real.sqrt ((n : ℝ) / (v : ℝ))) * E / Real.sqrt n := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hsqrt_n)
        exact mul_le_mul_of_nonneg_right hqx hE_nonneg
      have h2 : ((1 + cc) * Real.sqrt ((n : ℝ) / (v : ℝ))) * E / Real.sqrt n
          = (1 + cc) * (E / Real.sqrt v) := by
        rw [hsqrt_div]
        have hn0 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt_n
        have hv0 : Real.sqrt (v : ℝ) ≠ 0 := ne_of_gt hsqrt_v
        field_simp
      rw [h2] at h1
      simpa [hE_def] using h1
    have hN0_3 : (4 * E / ε) ^ 2 < (N0 : ℝ) := by
      have h1 : (4 * E / ε) ^ 2 ≤ (⌈(4 * E / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(4 * E / ε) ^ 2⌉₊ : ℝ) < (⌈(4 * E / ε) ^ 2⌉₊ : ℝ) + 1 :=
        lt_add_one _
      have h3 : (⌈(4 * E / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (N0 : ℝ) := by
        exact_mod_cast hN0_ceil2
      linarith [h1, h2, h3]
    have hEv : E / Real.sqrt n < ε / 4 := by
      have hNn : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hsqN : (4 * E / ε) ^ 2 < (n : ℝ) := hN0_3.trans_le hNn
      have h4E : (0 : ℝ) ≤ 4 * E / ε :=
        div_nonneg (mul_nonneg (by norm_num) hE_nonneg) (le_of_lt hε)
      have hlt : 4 * E / ε < Real.sqrt n := by
        by_contra hcon
        push Not at hcon
        have hsq_le : Real.sqrt n * Real.sqrt n ≤ (4 * E / ε) * (4 * E / ε) :=
          mul_le_mul hcon hcon (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hcon)
        have hn_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hn_pos)
        rw [hn_eq, ← pow_two] at hsq_le
        linarith [hsqN, hsq_le]
      have hε0 : (ε : ℝ) ≠ 0 := ne_of_gt hε
      have hEE : (ε / 4) * (4 * E / ε) = E := by
        field_simp
      have hElt : E < (ε / 4) * Real.sqrt n := by
        rw [← hEE]
        exact mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < ε / 4)
      exact (div_lt_iff₀ hsqrt_n).mpr hElt
    have hmain_le : (diffBasisNumber g n : ℝ) / Real.sqrt n
        ≤ (1 + cc) * ((diffBasisNumber g v : ℝ) / Real.sqrt v) + ε / 4 := by
      have hdiv : (diffBasisNumber g n : ℝ) / Real.sqrt n
          ≤ (((q : ℝ) + 1) * E) / Real.sqrt n :=
        div_le_div_of_nonneg_right hcorR (le_of_lt hsqrt_n)
      rw [hsimp] at hdiv
      exact hdiv.trans (add_le_add hqE (le_of_lt hEv))
    have hcc_bound : cc * (L + ε / 2) ≤ ε / 4 := by
      have hpos : (0 : ℝ) < 4 * (L + ε) := mul_pos (by norm_num) hLε
      rw [hcc, div_mul_eq_mul_div, div_le_iff₀ hpos]
      have he : (ε / 4) * (4 * (L + ε)) = ε * (L + ε) := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε)
    have hfinal : (diffBasisNumber g n : ℝ) / Real.sqrt n < L + ε := by
      have h1 : (1 + cc) * ((diffBasisNumber g v : ℝ) / Real.sqrt v)
          < (1 + cc) * (L + ε / 2) :=
        mul_lt_mul_of_pos_left hav (by linarith : (0 : ℝ) < 1 + cc)
      have h2 : (1 + cc) * (L + ε / 2) + ε / 4 ≤ L + ε := by
        have e : (1 + cc) * (L + ε / 2) = (L + ε / 2) + cc * (L + ε / 2) := by ring
        rw [e]
        linarith [hcc_bound]
      have h3 : (1 + cc) * ((diffBasisNumber g v : ℝ) / Real.sqrt v) + ε / 4
          < L + ε := by
        linarith [h1, h2]
      exact lt_of_le_of_lt hmain_le h3
    exact hfinal
  have h_tendsto : Filter.Tendsto
      (fun n : ℕ => (diffBasisNumber g n : ℝ) / Real.sqrt n)
      Filter.atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h_low ε hε).and (h_up ε hε))
    exact ⟨N, fun n hn => by
      have hlo := (hN n hn).1
      have hhi := (hN n hn).2
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨L, hL_pos, h_tendsto⟩

end

end MetaMathlibExt
