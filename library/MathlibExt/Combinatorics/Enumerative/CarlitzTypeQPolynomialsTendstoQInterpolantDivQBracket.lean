/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.NhdsWithin
import MathlibExt.Combinatorics.Enumerative.QFallingFactorialSums

/-!
# Limit of the `q`-power-sum interpolant at `0`: first closed form

For real `q > 0` with `q ≠ 1`, natural numbers `r ≥ 1` and `k`, write `[x] = (q^x - 1)/(q - 1)`,
`[x]_m = [x][x-1]⋯[x-m+1]` (with `[x]_0 = 1`) and `[k]! = [1][2]⋯[k]`. If `P` is a real polynomial
with `P(q^N) = q^{k(k-1)/2} ∑_{i<N} q^{ir} [i]_k` for every positive integer `N`, then `P(q^x)/[x]`
tends, as `x → 0` with `x ≠ 0`, to `(-1)^k [k]! ∑_{i<r} q^{ik} [r-1]_i / [k+r]_{i+1}`.

The main statement is `MetaMathlibExt.tendsto_qInterpolant_div_qBracket`. The proof exhibits an
explicit interpolating polynomial, identifies `P` with it on the infinite set `{q^{N+1}}`, and
evaluates the resulting `0/0` limit by continuity.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Corollary 2.15.
-/

namespace MetaMathlibExt

open Filter Finset Topology

/-- The cofactor of the explicit interpolant after removing the vanishing factor `X - 1`. -/
private noncomputable def remPoly (q : ℝ) (r k : ℕ) : Polynomial ℝ :=
  Polynomial.C (((q - 1) ^ (k + 1))⁻¹) *
    ((∏ j ∈ range k, (Polynomial.X - Polynomial.C (q ^ (j + 1)))) *
      ∑ ℓ ∈ range r, Polynomial.C (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * Polynomial.X ^ (r - ℓ - 1))

/-- The explicit interpolating polynomial `(X - 1) * remPoly`. -/
private noncomputable def interpPoly (q : ℝ) (r k : ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) * remPoly q r k

private theorem qBracket_natCast_ne_zero_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) {n : ℕ}
    (hn : n ≠ 0) : qBracket q n ≠ 0 := by
  have hpow : q ^ n ≠ 1 := fun h => hq1 ((pow_eq_one_iff_of_nonneg hq0.le hn).mp h)
  rw [qBracket, Real.rpow_natCast]
  exact div_ne_zero (sub_ne_zero.mpr hpow) (sub_ne_zero.mpr hq1)

private theorem denom_ne_zero_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (r k ℓ : ℕ)
    (hℓ : ℓ < r) : ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  have hjr : j < k + r := lt_of_lt_of_le (mem_range.mp hj) (by omega)
  rw [← Nat.cast_sub hjr.le]
  exact qBracket_natCast_ne_zero_aux q hq0 hq1 (by omega)

private theorem factor_qBracket_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (N j : ℕ) :
    qBracket q ((N : ℝ) - j) = (q ^ N - q ^ j) / (q ^ j * (q - 1)) := by
  have hsub : q ^ ((N : ℝ) - j) = (q ^ N : ℝ) / q ^ j := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_natCast]
  rw [qBracket, hsub]
  field_simp [(pow_ne_zero j hq0.ne'), sub_ne_zero.mpr hq1]

private theorem full_prod_eq_aux (q Y : ℝ) (k : ℕ) :
    (Y - 1) * ∏ j ∈ range k, (Y - q ^ (j + 1)) = ∏ j ∈ range (k + 1), (Y - q ^ j) := by
  rw [prod_range_succ', pow_zero, mul_comm]

private theorem interpPoly_spec_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (r k N : ℕ)
    (hr : 0 < r) :
    (interpPoly q r k).eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) := by
  have hq1' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hsum := sum_qpow_mul_qFalling q hq0 hq1 r k N hr
  rw [hsum]
  have hB : (∑ ℓ ∈ range r, Polynomial.C (q ^ (ℓ * k) *
      (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
      Polynomial.X ^ (r - ℓ - 1)).eval (q ^ N) =
      ∑ ℓ ∈ range r, (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * (q ^ N) ^ (r - ℓ - 1) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hQeval : (interpPoly q r k).eval (q ^ N) =
      ((q ^ N - 1) * ∏ j ∈ range k, ((q ^ N : ℝ) - q ^ (j + 1))) *
      ((((q - 1) ^ (k + 1))⁻¹) *
        ∑ ℓ ∈ range r, (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * (q ^ N) ^ (r - ℓ - 1)) := by
    simp only [interpPoly, remPoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, hB]
    ring
  rw [hQeval]
  have hden : (∏ j ∈ range (k + 1), q ^ j) * (q - 1) ^ (k + 1)
      = ∏ j ∈ range (k + 1), (q ^ j * (q - 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hfall : ∏ j ∈ range (k + 1), qBracket q ((N : ℝ) - j) =
      (∏ j ∈ range (k + 1), ((q ^ N : ℝ) - q ^ j)) /
        ((∏ j ∈ range (k + 1), q ^ j) * (q - 1) ^ (k + 1)) := by
    rw [hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => factor_qBracket_aux q hq0 hq1 N j
  have hprod : ∏ j ∈ range (k + 1), q ^ j = q ^ (k * (k - 1) / 2) * q ^ k := by
    rw [Finset.prod_range_succ, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  rw [hfall, hprod, full_prod_eq_aux]
  have hSB : (∑ ℓ ∈ range r, q ^ ((r - ℓ - 1) * N + (ℓ + 1) * k) *
      (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) =
      q ^ k * ∑ ℓ ∈ range r, (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * (q ^ N) ^ (r - ℓ - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hden0 : ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j) ≠ 0 :=
      denom_ne_zero_aux q hq0 hq1 r k ℓ (mem_range.mp hℓ)
    have hb : (ℓ + 1) * k = ℓ * k + k := by rw [add_mul, one_mul]
    have hexp_pow : q ^ ((r - ℓ - 1) * N + (ℓ + 1) * k)
        = (q ^ N) ^ (r - ℓ - 1) * (q ^ (ℓ * k) * q ^ k) := by
      rw [pow_add, pow_mul' q (r - ℓ - 1) N, hb, pow_add]
    rw [hexp_pow]
    field_simp
  rw [hSB]
  have hpow1 : ((q : ℝ) - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ hq1'
  have hpow2 : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq0.ne'
  have hpow3 : (q : ℝ) ^ (k * (k - 1) / 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  field_simp

/-- **Polynomial interpolation of weighted $q$-falling factorial sums.** Let $q > 0$ be real
with $q \ne 1$ and let $r$ be a positive integer. For real $x$ write $[x]=(q^x-1)/(q-1)$.
There is a family of real polynomials $(P_k)_{k \ge 0}$ such that for all nonnegative integers
$k$ and $N$, with empty sums equal to $0$ and empty products equal to $1$,

$$P_k(q^N) = q^{k(k-1)/2} \sum_{0 \le i < N} q^{ir} \prod_{0 \le j < k} [i-j].$$ -/
public theorem exists_qFalling_sum_interpolant (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r : ℕ) (hr : 0 < r) :
    ∃ P : ℕ → Polynomial ℝ, ∀ k N : ℕ, (P k).eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) :=
  ⟨interpPoly q r, fun k N => interpPoly_spec_aux q hq0 hq1 r k N hr⟩

private theorem poly_eq_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (r k : ℕ) (hr : 0 < r)
    (P : Polynomial ℝ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j)) :
    P = interpPoly q r k := by
  have hinf : (Set.range (fun N : ℕ => (q : ℝ) ^ (N + 1))).Infinite :=
    Set.infinite_range_of_injective ((pow_right_injective₀ hq0 hq1).comp Nat.succ_injective)
  have hsub : Set.range (fun N : ℕ => (q : ℝ) ^ (N + 1)) ⊆
      {x | P.eval x = (interpPoly q r k).eval x} := by
    rintro y ⟨N, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hP (N + 1) (Nat.succ_pos N), interpPoly_spec_aux q hq0 hq1 r k (N + 1) hr]
  exact Polynomial.eq_of_infinite_eval_eq P (interpPoly q r k) (hinf.mono hsub)

private theorem rpow_ne_one_aux (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) (hx : x ≠ 0) :
    q ^ x ≠ 1 := by
  have h : q ^ x = q ^ (0 : ℝ) ↔ x = 0 := Real.rpow_right_inj hq0 hq1
  rw [Real.rpow_zero] at h
  exact fun heq => hx (h.mp heq)

private theorem one_sub_qpow_eq_aux (q : ℝ) (hq1 : q ≠ 1) (j : ℕ) :
    1 - q ^ (j + 1) = (-1 : ℝ) * ((q - 1) * qBracket q ((j : ℝ) + 1)) := by
  have hcast : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]
  rw [qBracket, hcast, Real.rpow_natCast]
  field_simp [sub_ne_zero.mpr hq1]
  ring

private theorem limit_value_eq_aux (q : ℝ) (hq1 : q ≠ 1) (r k : ℕ) :
    (q - 1) * (remPoly q r k).eval 1 =
      (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        ∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j) := by
  have hq1' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hA : ∏ j ∈ range k, ((1 : ℝ) - q ^ (j + 1))
      = (-1 : ℝ) ^ k * ((q - 1) ^ k * ∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) := by
    have h1 : ∏ j ∈ range k, ((1 : ℝ) - q ^ (j + 1))
        = ∏ j ∈ range k, ((-1 : ℝ) * ((q - 1) * qBracket q ((j : ℝ) + 1))) :=
      Finset.prod_congr rfl fun j _ => one_sub_qpow_eq_aux q hq1 j
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_range]
  have hB1 : (∑ ℓ ∈ range r, Polynomial.C (q ^ (ℓ * k) *
      (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
      Polynomial.X ^ (r - ℓ - 1)).eval (1 : ℝ) =
      ∑ ℓ ∈ range r, q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Polynomial.coe_evalRingHom]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hReval : (remPoly q r k).eval 1 = (((q - 1) ^ (k + 1))⁻¹) *
      ((∏ j ∈ range k, ((1 : ℝ) - q ^ (j + 1))) *
        ∑ ℓ ∈ range r, q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) := by
    simp only [remPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, hB1]
  rw [hReval, hA]
  have hpow1 : ((q : ℝ) - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ hq1'
  field_simp
  rw [pow_succ]
  ring

/-- **Limit of the $q$-power-sum interpolant at $0$: first closed form.** Let $q > 0$ with
$q \ne 1$, let $r \ge 1$ and $k \ge 0$ be integers, and for real $x$ write
$[x] = (q^x - 1)/(q - 1)$, $[x]_m = [x][x-1]\cdots[x-m+1]$ (with $[x]_0 = 1$) and
$[k]! = [1][2]\cdots[k]$. Let $P$ be a real polynomial such that
$P(q^N) = q^{k(k-1)/2} \sum_{i=0}^{N-1} q^{ir} [i]_k$ for every positive integer $N$. Then
$P(q^x)/[x]$ tends, as $x \to 0$ with $x \ne 0$, to
$$(-1)^k [k]! \sum_{i=0}^{r-1} \frac{q^{ik} [r-1]_i}{[k+r]_{i+1}}.$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Corollary 2.15
(`integers-2026-A85-cor-2-15`). -/
public theorem tendsto_qInterpolant_div_qBracket (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r k : ℕ) (hr : 0 < r) (P : Polynomial ℝ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j)) :
    Tendsto (fun x : ℝ => P.eval (q ^ x) / qBracket q x) (𝓝[≠] 0)
      (𝓝 ((-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        ∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)))
    := by
  have hPQ : P = interpPoly q r k := poly_eq_aux q hq0 hq1 r k hr P hP
  have hq1' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have heq : (fun x : ℝ => P.eval (q ^ x) / qBracket q x)
      =ᶠ[𝓝[≠] 0] (fun x : ℝ => (q - 1) * (remPoly q r k).eval (q ^ x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have hPeval : P.eval (q ^ x) = (q ^ x - 1) * (remPoly q r k).eval (q ^ x) := by
      rw [hPQ]
      simp [interpPoly, Polynomial.eval_mul, Polynomial.eval_sub]
    have hbr : qBracket q x = (q ^ x - 1) / (q - 1) := rfl
    rw [hPeval, hbr]
    have hne : (q : ℝ) ^ x - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_aux q hq0 hq1 x hx0)
    field_simp
  have hqx : Tendsto (fun x : ℝ => q ^ x) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuous_const_rpow hq0.ne').tendsto (0 : ℝ)
  have hR : Tendsto (fun x : ℝ => (remPoly q r k).eval (q ^ x)) (𝓝 0)
      (𝓝 ((remPoly q r k).eval 1)) :=
    ((remPoly q r k).continuous.tendsto 1).comp hqx
  have hlim : Tendsto (fun x : ℝ => (q - 1) * (remPoly q r k).eval (q ^ x)) (𝓝 0)
      (𝓝 ((q - 1) * (remPoly q r k).eval 1)) :=
    tendsto_const_nhds.mul hR
  have hlim' : Tendsto (fun x : ℝ => (q - 1) * (remPoly q r k).eval (q ^ x)) (𝓝[≠] 0)
      (𝓝 ((q - 1) * (remPoly q r k).eval 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hval := limit_value_eq_aux q hq1 r k
  rw [hval] at hlim'
  exact hlim'.congr' heq.symm

end MetaMathlibExt
