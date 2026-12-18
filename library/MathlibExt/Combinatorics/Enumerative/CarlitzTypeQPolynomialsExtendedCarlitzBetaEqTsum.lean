/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Monoid
import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms

/-!
# Series for the extended Carlitz $q$-Bernoulli numbers

For real `q` with `0 < q < 1`, the extended Carlitz `q`-Bernoulli numbers
`β_n^{(r)} = β_n^{(r)}(0)` are given by convergent series in `q`-powers times powers of
`q`-brackets, with an extra closed term when `r = 0`.

## Main statements

* `MetaMathlibExt.extendedCarlitzBeta_eq_tsum`: for `n ≥ 1`,
  `β_n^{(0)} = -n ∑' k, q^k [k]^{n-1} + ((1 - q)^n)⁻¹`, and for `r ≠ 0`,
  `β_n^{(r)} = -n ∑' k, q^{(r+1)k} [k]^{n-1} + r (1 - q) ∑' k, q^{rk} [k]^n`.

## Proof

The finite partial sums satisfy the endpoint identity
`MetaMathlibExt.sum_qpow_mul_qBracket_pow_eq_extendedCarlitzBeta`. Each series is dominated
by a geometric series since `[k] ≤ (1 - q)⁻¹`, and the endpoint term `q^{rN} β_n^{(r)}(N)`
tends to `((1 - q)^n)⁻¹` for `r = 0` and to `0` for `r ≠ 0`, by the closed form
`MetaMathlibExt.extendedCarlitzBetaPoly_closed_forms`.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.11
  (`integers-2026-A85-thm-2-11`).
-/

namespace MetaMathlibExt

open Filter Finset Topology

@[expose] public section

-- The `q`-bracket of a natural number as `(1 - q^k) / (1 - q)`.
private theorem qBracket_eq_div (q : ℝ) (k : ℕ) :
    qBracket q (k : ℝ) = (1 - q ^ k) / (1 - q) := by
  rw [qBracket, Real.rpow_natCast]
  have e1 : q ^ k - 1 = -((1 : ℝ) - q ^ k) := by ring
  have e2 : q - 1 = -((1 : ℝ) - q) := by ring
  rw [e1, e2, neg_div_neg_eq]

-- For `0 < q < 1`, the `q`-bracket of a natural number is nonnegative.
private theorem qBracket_nonneg_of_lt_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 ≤ qBracket q (k : ℝ) := by
  rw [qBracket_eq_div]
  exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) (sub_nonneg.mpr hq1.le)

-- For `0 < q < 1`, `[k] ≤ 1 / (1 - q)` for every natural number `k`.
private theorem qBracket_le_one_div (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    qBracket q (k : ℝ) ≤ 1 / (1 - q) := by
  have hpos : (0 : ℝ) < 1 - q := sub_pos.mpr hq1
  rw [qBracket_eq_div, div_le_div_iff_of_pos_right hpos]
  have h := pow_nonneg hq0.le k
  linarith

-- For `0 < q < 1`, `[k]^m ≤ (1 / (1 - q))^m`.
private theorem qBracket_pow_le (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k m : ℕ) :
    qBracket q (k : ℝ) ^ m ≤ (1 / (1 - q)) ^ m :=
  pow_le_pow_left₀ (qBracket_nonneg_of_lt_one q hq0 hq1 k) (qBracket_le_one_div q hq0 hq1 k) m

-- For `0 < q < 1` and `a ≥ 1`, `q^{ak} [k]^m` is summable over `k`.
private theorem summable_qpow_mul_qBracket_pow (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (a m : ℕ) (ha : 0 < a) :
    Summable fun k : ℕ => q ^ (a * k) * qBracket q (k : ℝ) ^ m := by
  have hqa0 : (0 : ℝ) ≤ q ^ a := pow_nonneg hq0.le a
  have hqa1 : q ^ a < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hgeo : Summable fun k : ℕ => (1 / (1 - q)) ^ m * (q ^ a) ^ k :=
    Summable.mul_left _ (summable_geometric_of_lt_one hqa0 hqa1)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeo
  · exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (qBracket_nonneg_of_lt_one q hq0 hq1 k) _)
  · have hqnn : (0 : ℝ) ≤ q ^ (a * k) := pow_nonneg hq0.le _
    calc q ^ (a * k) * qBracket q (k : ℝ) ^ m
        ≤ q ^ (a * k) * (1 / (1 - q)) ^ m :=
          mul_le_mul_of_nonneg_left (qBracket_pow_le q hq0 hq1 k m) hqnn
      _ = (1 / (1 - q)) ^ m * (q ^ a) ^ k := by rw [pow_mul]; ring

-- `((q - 1)^n)⁻¹ * (-1)^n = ((1 - q)^n)⁻¹`.
private theorem inv_pow_sub_mul_neg_one_pow (q : ℝ) (n : ℕ) :
    ((q - 1) ^ n)⁻¹ * (-1 : ℝ) ^ n = ((1 - q) ^ n)⁻¹ := by
  have key : (-1 : ℝ) ^ n * (1 - q) ^ n = (q - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← key, mul_inv, mul_comm ((-1 : ℝ) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]

-- Coefficient of `q^{(r+k)N}` in the endpoint term `q^{rN} β_n^{(r)}(N)`.
private noncomputable def bndCoeff (q : ℝ) (r n k : ℕ) : ℝ :=
  ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
    (if k + r = 0 then 1 else ((k + r : ℕ) : ℝ) / qBracket q ((k + r : ℕ) : ℝ)))

-- Rearrangement of one summand of the endpoint term.
private theorem boundary_term_eq (A B C D F : ℝ) (h : A * B = F) :
    (A * C) * (D * B) = (C * D) * F := by rw [← h]; ring

-- The endpoint term as an explicit finite sum of geometric terms in `N`.
private theorem boundary_eq_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (r n N : ℕ) :
    q ^ (r * N) * extendedCarlitzBetaPoly q r n (N : ℝ) =
      ∑ k ∈ range (n + 1), bndCoeff q r n k * q ^ ((r + k) * N) := by
  have hc := (extendedCarlitzBetaPoly_closed_forms q hq0 hq1 r).1 n (N : ℝ)
  have hpow : ∀ k : ℕ, q ^ (r * N) * q ^ ((k : ℝ) * (N : ℝ)) = q ^ ((r + k) * N) := by
    intro k
    have hcast : (k : ℝ) * (N : ℝ) = ((k * N : ℕ) : ℝ) := (Nat.cast_mul k N).symm
    rw [hcast, Real.rpow_natCast, ← pow_add]
    congr 1
    ring
  rw [hc, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [bndCoeff]
  exact boundary_term_eq _ _ _ _ _ (hpow k)

-- For `0 < q < 1`, a constant times `q^{cN}` tends to the constant times `1` (if `c = 0`) or `0`.
private theorem tendsto_geom_pow_mul (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c : ℕ) (d : ℝ) :
    Tendsto (fun N : ℕ => d * q ^ (c * N)) atTop (𝓝 (d * (if c = 0 then (1 : ℝ) else 0))) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [ite_eq_right hc]
    have h1 : (0 : ℝ) ≤ q ^ c := pow_nonneg hq0.le c
    have h2 : q ^ c < 1 := pow_lt_one₀ hq0.le hq1 hc
    have hlim : Tendsto (fun N : ℕ => q ^ (c * N)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2
    exact hlim.const_mul d

-- For `0 < q < 1`, the endpoint term `q^{rN} β_n^{(r)}(N)` tends to `((1-q)^n)⁻¹` for `r = 0`,
-- else to `0`.
private theorem tendsto_boundary (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r n : ℕ) :
    Tendsto (fun N : ℕ => q ^ (r * N) * extendedCarlitzBetaPoly q r n (N : ℝ))
      atTop (𝓝 (if r = 0 then ((1 - q) ^ n)⁻¹ else 0)) := by
  have hq1' : q ≠ 1 := ne_of_lt hq1
  have hexpand : (fun N : ℕ => q ^ (r * N) * extendedCarlitzBetaPoly q r n (N : ℝ))
      = fun N : ℕ => ∑ k ∈ range (n + 1), bndCoeff q r n k * q ^ ((r + k) * N) :=
    funext fun N => boundary_eq_sum q hq0 hq1' r n N
  rw [hexpand]
  have hterm : ∀ k ∈ range (n + 1),
      Tendsto (fun N : ℕ => bndCoeff q r n k * q ^ ((r + k) * N)) atTop
        (𝓝 (bndCoeff q r n k * (if r + k = 0 then (1 : ℝ) else 0))) :=
    fun k _ => tendsto_geom_pow_mul q hq0 hq1 (r + k) (bndCoeff q r n k)
  have hsum := tendsto_finsetSum (range (n + 1)) hterm
  have hlim : (∑ k ∈ range (n + 1), bndCoeff q r n k * (if r + k = 0 then (1 : ℝ) else 0))
      = (if r = 0 then ((1 - q) ^ n)⁻¹ else 0) := by
    by_cases hr : r = 0
    · rw [ite_eq_left hr]
      subst hr
      have h0mem : (0 : ℕ) ∈ range (n + 1) := mem_range.mpr (Nat.succ_pos n)
      refine (sum_eq_single 0 (fun k _ hk => ?_) (fun h => absurd h0mem h)).trans ?_
      · have hne : (0 : ℕ) + k ≠ 0 := by omega
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_left rfl, mul_one]
        simp only [bndCoeff, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
        simpa using inv_pow_sub_mul_neg_one_pow q n
    · rw [ite_eq_right hr]
      refine sum_eq_zero fun k _ => ?_
      have hne : r + k ≠ 0 := by omega
      rw [ite_eq_right hne, mul_zero]
  rw [← hlim]
  exact hsum

/-- **Series for the extended Carlitz $q$-Bernoulli numbers.** Let $0 < q < 1$, write
$[x] = (q^x - 1)/(q - 1)$, and let $\beta_n^{(r)} = \beta_n^{(r)}(0)$ be the extended Carlitz
$q$-Bernoulli numbers. For every natural number $n \ge 1$,
$\beta_n^{(0)} = -n \sum_{k=0}^{\infty} q^k [k]^{n-1} + (1 - q)^{-n}$, and for every natural number
$r \ge 1$,
$$
\beta_n^{(r)} = -n \sum_{k=0}^{\infty} q^{(r+1)k} [k]^{n-1} +
r (1 - q) \sum_{k=0}^{\infty} q^{rk} [k]^n.
$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.11
(`integers-2026-A85-thm-2-11`). -/
public theorem extendedCarlitzBeta_eq_tsum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r n : ℕ) (hn : 0 < n) :
    extendedCarlitzBetaPoly q r n 0 =
      if r = 0 then -n * ∑' k : ℕ, q ^ k * qBracket q k ^ (n - 1) + ((1 - q) ^ n)⁻¹
      else -n * ∑' k : ℕ, q ^ ((r + 1) * k) * qBracket q k ^ (n - 1) +
        r * (1 - q) * ∑' k : ℕ, q ^ (r * k) * qBracket q k ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hq1' : q ≠ 1 := ne_of_lt hq1
  have hfin : ∀ N : ℕ, (m.succ : ℝ)
      * ∑ k ∈ range N, q ^ ((r + 1) * k) * qBracket q k ^ (m.succ - 1) +
      (q - 1) * r * ∑ k ∈ range N, q ^ (r * k) * qBracket q k ^ m.succ =
      q ^ (r * N) * extendedCarlitzBetaPoly q r m.succ N - extendedCarlitzBetaPoly q r m.succ 0 :=
    fun N => sum_qpow_mul_qBracket_pow_eq_extendedCarlitzBeta q hq0 hq1' r m.succ N
  by_cases hr : r = 0
  · subst hr
    rw [ite_eq_left rfl]
    have hs1 : Summable fun k : ℕ => q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1) := by
      have h := summable_qpow_mul_qBracket_pow q hq0 hq1 1 (m.succ - 1) (by omega)
      simpa only [one_mul] using h
    have hS1 : Tendsto (fun N : ℕ => ∑ k ∈ range N, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1))
        atTop (𝓝 (∑' k : ℕ, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1))) :=
      hs1.hasSum.tendsto_sum_nat
    have hB : Tendsto (fun N : ℕ => q ^ ((0 : ℕ) * N) * extendedCarlitzBetaPoly q 0 m.succ (N : ℝ))
        atTop (𝓝 (((1 - q) ^ m.succ)⁻¹)) := by
      have h := tendsto_boundary q hq0 hq1 0 m.succ
      rw [ite_eq_left rfl] at h
      exact h
    have hsum1 : ∀ N : ℕ, (∑ k ∈ range N, q ^ ((0 + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1))
        = ∑ k ∈ range N, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1) := by
      intro N
      refine sum_congr rfl fun k _ => ?_
      simp only [Nat.zero_add, one_mul]
    have heq : (fun _ : ℕ => extendedCarlitzBetaPoly q 0 m.succ 0)
        = fun N : ℕ => (q ^ ((0 : ℕ) * N) * extendedCarlitzBetaPoly q 0 m.succ (N : ℝ))
          - (m.succ : ℝ) * ∑ k ∈ range N, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1) := by
      funext N
      have hN := hfin N
      rw [hsum1 N] at hN
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hN
      linear_combination hN
    have hlim : Tendsto
        (fun N : ℕ => (q ^ ((0 : ℕ) * N) * extendedCarlitzBetaPoly q 0 m.succ (N : ℝ))
          - (m.succ : ℝ) * ∑ k ∈ range N, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1))
        atTop
          (𝓝 ((((1 - q) ^ m.succ)⁻¹
            - (m.succ : ℝ) * ∑' k : ℕ, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1)))) :=
      hB.sub (hS1.const_mul (m.succ : ℝ))
    have hconst : Tendsto (fun _ : ℕ => extendedCarlitzBetaPoly q 0 m.succ 0) atTop
        (𝓝 (extendedCarlitzBetaPoly q 0 m.succ 0)) := tendsto_const_nhds
    have hlim' : Tendsto (fun _ : ℕ => extendedCarlitzBetaPoly q 0 m.succ 0) atTop
        (𝓝 ((((1 - q) ^ m.succ)⁻¹
          - (m.succ : ℝ) * ∑' k : ℕ, q ^ k * qBracket q (k : ℝ) ^ (m.succ - 1)))) := by
      rw [heq]
      exact hlim
    have huniq := tendsto_nhds_unique hconst hlim'
    linear_combination huniq
  · rw [ite_eq_right hr]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hs1 : Summable fun k : ℕ => q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1) :=
      summable_qpow_mul_qBracket_pow q hq0 hq1 (r + 1) (m.succ - 1) (by omega)
    have hs2 : Summable fun k : ℕ => q ^ (r * k) * qBracket q (k : ℝ) ^ m.succ :=
      summable_qpow_mul_qBracket_pow q hq0 hq1 r m.succ hrpos
    have hS1 := hs1.hasSum.tendsto_sum_nat
    have hS2 := hs2.hasSum.tendsto_sum_nat
    have hB : Tendsto (fun N : ℕ => q ^ (r * N) * extendedCarlitzBetaPoly q r m.succ (N : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_boundary q hq0 hq1 r m.succ
      rw [ite_eq_right hr] at h
      exact h
    have heq : (fun _ : ℕ => extendedCarlitzBetaPoly q r m.succ 0)
        = fun N : ℕ => (q ^ (r * N) * extendedCarlitzBetaPoly q r m.succ (N : ℝ))
          - ((m.succ : ℝ) * ∑ k ∈ range N, q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1)
            + (q - 1) * (r : ℝ) * ∑ k ∈ range N, q ^ (r * k) * qBracket q (k : ℝ) ^ m.succ) := by
      funext N
      have hN := hfin N
      linear_combination hN
    have hlim : Tendsto (fun N : ℕ => (q ^ (r * N) * extendedCarlitzBetaPoly q r m.succ (N : ℝ))
        - ((m.succ : ℝ) * ∑ k ∈ range N, q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1)
          + (q - 1) * (r : ℝ) * ∑ k ∈ range N, q ^ (r * k) * qBracket q (k : ℝ) ^ m.succ))
        atTop
          (𝓝 (0 - ((m.succ : ℝ) * ∑' k : ℕ, q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1)
          + (q - 1) * (r : ℝ) * ∑' k : ℕ, q ^ (r * k) * qBracket q (k : ℝ) ^ m.succ))) :=
      hB.sub ((hS1.const_mul (m.succ : ℝ)).add (hS2.const_mul ((q - 1) * (r : ℝ))))
    have hconst : Tendsto (fun _ : ℕ => extendedCarlitzBetaPoly q r m.succ 0) atTop
        (𝓝 (extendedCarlitzBetaPoly q r m.succ 0)) := tendsto_const_nhds
    have hlim' : Tendsto (fun _ : ℕ => extendedCarlitzBetaPoly q r m.succ 0) atTop
        (𝓝 (0 - ((m.succ : ℝ) * ∑' k : ℕ, q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (m.succ - 1)
          + (q - 1) * (r : ℝ) * ∑' k : ℕ, q ^ (r * k) * qBracket q (k : ℝ) ^ m.succ))) := by
      rw [heq]
      exact hlim
    have huniq := tendsto_nhds_unique hconst hlim'
    linear_combination huniq

end

end MetaMathlibExt
