/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.KnuthOldSum
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Binomial quotients and alternating reciprocal binomial sums

The binomial product identity gives the quotient formula for each coefficient of Knuth's old sum.
The complex Beta integral also converts a finite polynomial identity into an alternating
reciprocal-binomial identity, assuming the real parts of `v`, `u - p k` and `u - q k` are greater
than `-1` over their respective ranges.

## References

* Akalu Tefera and Aklilu Zeleke, *Combinatorial Identities Inspired by Knuth's Old Sum*,
  INTEGERS 26 (2026), Article A68, Theorem 1, equation (1),
  https://math.colgate.edu/~integers/aa68/aa68.pdf.
* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, p. 12, Theorem 9, equation (34) as given by its proof,
  https://math.colgate.edu/~integers/aa19/aa19.pdf.
-/

namespace MathlibExt.Combinatorics.KnuthOldSumWanted

/-- **Tefera–Zeleke identity with binomial quotients.** Let $n$ and $j$ be natural numbers, let
$N = n + 2j + 1$, and let $w(m) = (4^m + 2^m)/2$ be the weight in Knuth's old sum. Then, in the
rational numbers,
$$\sum_{k=0}^{n} \binom{N}{n-k} w(n-k) (-1)^k
= \binom{N}{n} \sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{2j+1+k}{2j+1}} w(n-k) (-1)^k.$$

This is Equation (1) of the paper, whose weight $(2^m + 1) 2^{m-1}$ is written here as
$(4^m + 2^m)/2$.

Source: Akalu Tefera and Aklilu Zeleke, "Combinatorial Identities
Inspired by Knuth's Old Sum", Theorem 1. -/
public theorem knuthOldSum_eq_mul_sum_div (n j : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + 2 * j + 1) (n - k) : ℚ) *
        knuthOldSumWeight (n - k) * (-1 : ℚ) ^ k) =
      (Nat.choose (n + 2 * j + 1) n : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.choose n k : ℚ) /
            (Nat.choose (2 * j + 1 + k) (2 * j + 1) : ℚ)) *
            knuthOldSumWeight (n - k) * (-1 : ℚ) ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have h := Nat.choose_mul (n := n + 2 * j + 1) (Nat.sub_le n k)
  rw [Nat.choose_symm hkn, show n + 2 * j + 1 - (n - k) = 2 * j + 1 + k by omega,
    Nat.sub_sub_self hkn, ← Nat.choose_symm_add] at h
  have hd : ((2 * j + 1 + k).choose (2 * j + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right (2 * j + 1) k)
  simp only [← mul_assoc]
  congr 2
  rw [← mul_div_assoc, eq_div_iff hd]
  exact_mod_cast h.symm

end MathlibExt.Combinatorics.KnuthOldSumWanted

namespace MetaMathlibExt

open Complex Finset MeasureTheory

private theorem cpow_mul_div_pow {z : ℂ} (hz : z ≠ 0) (u a : ℂ) (k : ℕ) :
    z ^ u * (a / z) ^ k = z ^ (u - (k : ℂ)) * a ^ k := by
  rw [div_pow, cpow_sub _ _ hz, cpow_natCast]
  simp only [div_eq_mul_inv]
  ac_rfl

-- On the open interval the bases are nonzero, so the two exponent shifts are valid.
private theorem alternating_beta_density (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∑ k ∈ Icc s n, (-1) ^ p k * f k *
      ((x : ℂ) ^ (u - p k) * (1 - (x : ℂ)) ^ (v + p k))) =
      ∑ k ∈ Icc m r, (-1) ^ q k * g k * ((x : ℂ) ^ (u - q k) * (1 - (x : ℂ)) ^ v) := by
  let z : ℂ := x
  let w : ℂ := 1 - z
  have hz : z ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hw : w ≠ 0 := by
    have hw' : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    simpa only [ofReal_sub, ofReal_one] using (ofReal_ne_zero.mpr hw' : ((1 - x : ℝ) : ℂ) ≠ 0)
  have hbase : 1 + (-1 : ℂ) / z = ((-1) * w) / z := by
    dsimp [w]
    field_simp
    ring
  change (∑ k ∈ Icc s n, (-1) ^ p k * f k * (z ^ (u - p k) * w ^ (v + p k))) =
    ∑ k ∈ Icc m r, (-1) ^ q k * g k * (z ^ (u - q k) * w ^ v)
  calc
    _ = z ^ u * w ^ v * ∑ k ∈ Icc s n, f k * (1 + (-1 : ℂ) / z) ^ p k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hbase, cpow_add _ _ hw, cpow_natCast]
      calc
        _ = w ^ v * f k * (z ^ (u - p k) * ((-1) * w) ^ p k) := by rw [mul_pow]; ring
        _ = _ := by rw [← cpow_mul_div_pow hz]; ring
    _ = z ^ u * w ^ v * ∑ k ∈ Icc m r, g k * ((-1 : ℂ) / z) ^ q k := by rw [hP]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      calc
        _ = w ^ v * g k * (z ^ u * ((-1 : ℂ) / z) ^ q k) := by ring
        _ = _ := by rw [cpow_mul_div_pow hz]; ring

private theorem re_add_one_pos {z : ℂ} (hz : -1 < z.re) : 0 < (z + 1).re := by
  simpa only [add_re, one_re] using (neg_lt_iff_pos_add.mp hz)

private theorem left_beta_coefficient (u v : ℂ) (k : ℕ)
    (hu : -1 < u.re - k) (hv : -1 < v.re) :
    (gammaBinom (u + v) (u - k))⁻¹ =
      (u + v + 1) * betaIntegral (u - k + 1) (v + k + 1) := by
  have ha : 0 < (u - (k : ℂ) + 1).re := re_add_one_pos (by simpa only [sub_re, natCast_re] using hu)
  have hb : 0 < (v + (k : ℂ) + 1).re := re_add_one_pos (by
    simp only [add_re, natCast_re]
    exact hv.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  rw [inv_gammaBinom, betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    show u + v - (u - k) + 1 = v + k + 1 by ring,
    show u - k + 1 + (v + k + 1) = (u + v + 1) + 1 by ring]
  -- The reciprocal recurrence also covers the pole at `u + v + 1 = 0`.
  simp only [div_eq_mul_inv]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (u + v + 1)]
  ring

private theorem right_beta_coefficient (u v : ℂ) (k : ℕ)
    (hu : -1 < u.re - k) (hv : -1 < v.re) :
    (gammaBinom (u - k + v + 1) (v + 1))⁻¹ =
      (v + 1) * betaIntegral (u - k + 1) (v + 1) := by
  have ha : 0 < (u - (k : ℂ) + 1).re := re_add_one_pos (by simpa only [sub_re, natCast_re] using hu)
  have hb := re_add_one_pos hv
  rw [inv_gammaBinom, betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    show u - k + v + 1 - (v + 1) + 1 = u - k + 1 by ring,
    show u - k + 1 + (v + 1) = u - k + v + 1 + 1 by ring,
    Gamma_add_one (v + 1) (ne_zero_of_re_pos hb), ← mul_div_assoc]
  ring

/-- **Alternating reciprocal generalized-binomial sums from a polynomial identity.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers, let
$f, g \colon \mathbb{N} \to \mathbb{C}$ and $p, q \colon \mathbb{N} \to \mathbb{N}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^{p(k)} = \sum_{k=m}^{r} g(k)\, t^{q(k)}
\quad \text{for all } t \in \mathbb{C},$$
and let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re} u - p(j) > -1$ for $s \le j \le n$ and $\operatorname{Re} u - q(j) > -1$ for
$m \le j \le r$. Then
$$\sum_{k=s}^{n} (-1)^{p(k)} f(k) \binom{u+v}{u-p(k)}^{-1}
= \frac{u+v+1}{v+1} \sum_{k=m}^{r} (-1)^{q(k)} g(k) \binom{u-q(k)+v+1}{v+1}^{-1}.$$

This is the paper's equation (34) corrected. The paper prints the last binomial as
$\binom{u-q(k)+1}{v+1}$; that is false (for the identity $1 = 1$, that is $f = g = 1$ and
$p = q = 0$, at $u = v = 1$ the left side is $1/2$ and the printed right side $3/2$), and the
paper's own proof (integration against $(1-x)^v$ with the Beta integral) gives the reading
stated here, which agrees with the printed one at $v = 0$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 9 (`integers-2026-A19-thm-9`). -/
public theorem sum_neg_one_pow_inv_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < u.re - p j)
    (hq : ∀ j ∈ Icc m r, -1 < u.re - q j) :
    ∑ k ∈ Icc s n, (-1) ^ p k * f k * (gammaBinom (u + v) (u - p k))⁻¹ =
      (u + v + 1) / (v + 1) *
        ∑ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (u - q k + v + 1) (v + 1))⁻¹ := by
  have beta_converges (a b : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) :
      IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ a * (1 - (x : ℂ)) ^ b) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      betaIntegral_convergent (re_add_one_pos ha) (re_add_one_pos hb)
  let c (k : ℕ) : ℂ := (-1) ^ p k * f k
  let d (k : ℕ) : ℂ := (-1) ^ q k * g k
  have hL (k : ℕ) (hk : k ∈ Icc s n) :
      IntervalIntegrable (fun x : ℝ => c k * ((x : ℂ) ^ (u - p k) *
        (1 - (x : ℂ)) ^ (v + p k))) volume 0 1 := by
    refine (beta_converges _ _ ?_ ?_).const_mul (c k)
    · simpa only [sub_re, natCast_re] using hp k hk
    · simp only [add_re, natCast_re]
      exact hv.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (p k)))
  have hR (k : ℕ) (hk : k ∈ Icc m r) :
      IntervalIntegrable (fun x : ℝ => d k * ((x : ℂ) ^ (u - q k) *
        (1 - (x : ℂ)) ^ v)) volume 0 1 := by
    refine (beta_converges _ _ ?_ hv).const_mul (d k)
    simpa only [sub_re, natCast_re] using hq k hk
  have hInt : (∑ k ∈ Icc s n, c k * betaIntegral (u - p k + 1) (v + p k + 1)) =
      ∑ k ∈ Icc m r, d k * betaIntegral (u - q k + 1) (v + 1) := by
    simp only [betaIntegral, add_sub_cancel_right, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hL, ← intervalIntegral.integral_finsetSum hR]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hx =>
      alternating_beta_density s n m r f g p q hP u v hx
  change ∑ k ∈ Icc s n, c k * (gammaBinom (u + v) (u - p k))⁻¹ =
    (u + v + 1) / (v + 1) * ∑ k ∈ Icc m r, d k * (gammaBinom (u - q k + v + 1) (v + 1))⁻¹
  calc
    _ = (u + v + 1) * ∑ k ∈ Icc s n, c k * betaIntegral (u - p k + 1) (v + p k + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by rw [left_beta_coefficient u v _ (hp k hk) hv]; ring
    _ = (u + v + 1) * ∑ k ∈ Icc m r, d k * betaIntegral (u - q k + 1) (v + 1) := by rw [hInt]
    _ = _ := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [right_beta_coefficient u v _ (hq k hk) hv]
      have hvne := ne_zero_of_re_pos (re_add_one_pos hv)
      field_simp

end MetaMathlibExt
