/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order

/-!
# A Stirling transform for generalized degenerate harmonic numbers

Comparing partial sums of coefficients in the shifted exponential identity gives a substitution
whose result is the monomial `C (-(1 / α)) * X`. Raising it to the `m`-th power yields the
second-kind Stirling convolution; terms below degree `m` vanish.

## References

* Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and Their
  Applications with Riordan Arrays*, INTEGERS **24** (2024), Article A41, Theorem 9.
-/

namespace MetaMathlibExt

open PowerSeries

private noncomputable def rankPartial (n : ℕ) (f : PowerSeries ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), coeff j f

private lemma rankPartial_C_mul (n : ℕ) (a : ℝ) (f : PowerSeries ℝ) :
    rankPartial n (C a * f) = a * rankPartial n f := by
  simp only [rankPartial, coeff_C_mul, Finset.mul_sum]

private lemma rankPartial_monomial (a : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    rankPartial n ((C a * X) ^ m) = a ^ m := by
  rw [mul_pow, ← map_pow, rankPartial_C_mul]
  simp [rankPartial, coeff_X_pow, Nat.lt_succ_of_le hmn]

private lemma rankPartial_ext {f g : PowerSeries ℝ}
    (h : ∀ n, rankPartial n f = rankPartial n g) : f = g := by
  ext n
  cases n with
  | zero => simpa [rankPartial] using h 0
  | succ n =>
    have step (p : PowerSeries ℝ) :
        rankPartial (n + 1) p = rankPartial n p + coeff (n + 1) p :=
      Finset.sum_range_succ _ _
    have hs := h (n + 1)
    rw [step, step, h n] at hs
    exact add_left_cancel hs

private lemma rankPartial_subst (n : ℕ) (f b : PowerSeries ℝ)
    (hb : HasSubst b) (hb0 : constantCoeff b = 0) :
    rankPartial n (subst b f) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * rankPartial n (b ^ k) := by
  unfold rankPartial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_subst' hb]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hout
  have hj' := Finset.mem_range.mp hj
  have hk' : ¬ k < n + 1 := by simpa using hout
  have hz := nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero k hb0) j (by omega)
  exact hk (by simp [hz])

private lemma rankPartial_neg_pow (n k : ℕ) (L : PowerSeries ℝ) :
    rankPartial n ((-L) ^ k) = (-1 : ℝ) ^ k * rankPartial n (L ^ k) := by
  have he : (-L) ^ k = C ((-1 : ℝ) ^ k) * L ^ k := by
    rw [map_pow, ← mul_pow]
    simp
  rw [he, rankPartial_C_mul]

private lemma rankExp_subst_negLog {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hb : HasSubst (-PowerSeries.mk (degenerateHarmonicTerm lam α))) :
    subst (-PowerSeries.mk (degenerateHarmonicTerm lam α)) (degenerateExpSeries lam - 1) =
      C (-(1 / α)) * X := by
  let L : PowerSeries ℝ := PowerSeries.mk (degenerateHarmonicTerm lam α)
  let E := degenerateExpSeries lam
  change subst (-L) (E - 1) = _
  have hb0 : constantCoeff (-L) = 0 := by simp [L, degenerateHarmonicTerm_zero]
  have he0 : coeff 0 (E - 1) = 0 := by
    simp [E, coeff_zero_eq_constantCoeff, constantCoeff_degenerateExpSeries]
  have he (k : ℕ) : coeff (k + 1) (E - 1) =
      generalizedFallingFactorial 1 lam (k + 1) / (k + 1).factorial := by
    simp [E, degenerateExpSeries, coeff_one]
  apply rankPartial_ext
  intro n
  rw [rankPartial_subst n (E - 1) (-L) hb hb0]
  cases n with
  | zero => simp [E, rankPartial, coeff_C_mul, coeff_X, constantCoeff_degenerateExpSeries]
  | succ n =>
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [he0, zero_mul, add_zero]
    have hr : rankPartial (n + 1) (C (-(1 / α)) * X) = -(1 / α) := by
      simpa only [pow_one] using
        rankPartial_monomial (-(1 / α)) (m := 1) (n := n + 1) (by omega)
    rw [hr]
    calc
      _ = -(∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * generalizedFallingFactorial 1 lam (k + 1) / (k + 1).factorial *
            degenerateHarmonicRank lam α (n + 1) k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [he, rankPartial_neg_pow, pow_succ (-1 : ℝ) k]
        change _ * (_ * degenerateHarmonicRank lam α (n + 1) k) = _
        ring
      _ = _ := by rw [degenerateHarmonicRank_shifted_exp_weighted_sum hlam hα]

/-- **Degenerate harmonic numbers of rank and degenerate Stirling numbers of the second kind.**
Let $\lambda > 0$ and $\alpha > 0$ be real and let $m$ and $n$ be natural numbers with
$1 \le m \le n$. Write $S_{2,\lambda}(k, m)$ for the degenerate Stirling numbers of the second kind
and $H_\lambda(n, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$. Then
$$\sum_{k=m}^{n} \frac{(-1)^k S_{2,\lambda}(k, m) H_\lambda(n, k-1, \alpha)}{k!} =
\frac{(-1)^m}{m! \, \alpha^m}.$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 9
(`integers-2024-A41-thm-9`). -/
public theorem degenerateHarmonicRank_stirlingSecond_sum {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
        (-1 : ℝ) ^ k * degenerateStirlingSecond lam k m * degenerateHarmonicRank lam α n (k - 1) /
          k.factorial =
      (-1) ^ m / (m.factorial * α ^ m) := by
  classical
  let F := degenerateExpSeries lam - 1
  let L := PowerSeries.mk (degenerateHarmonicTerm lam α)
  have hF : constantCoeff F = 0 := by simp [F, constantCoeff_degenerateExpSeries]
  have hb0 : constantCoeff (-L) = 0 := by simp [L, degenerateHarmonicTerm_zero]
  have hb : HasSubst (-L) := HasSubst.of_constantCoeff_zero' hb0
  have hc : subst (-L) F = C (-(1 / α)) * X := rankExp_subst_negLog hlam hα hb
  let s (k : ℕ) := coeff k (F ^ m) * rankPartial n ((-L) ^ k)
  have total : (∑ k ∈ Finset.range (n + 1), s k) = (-(1 / α)) ^ m := by
    dsimp only [s]
    rw [← rankPartial_subst n (F ^ m) (-L) hb hb0, subst_pow hb, hc,
      rankPartial_monomial _ hmn]
  have restrictSum : (∑ k ∈ Finset.Icc m n, s k) = ∑ k ∈ Finset.range (n + 1), s k := by
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hk).2
    · intro k hkn hout
      have hle := Finset.mem_range_succ_iff.mp hkn
      have hlt : k < m := by
        by_contra! hmk
        exact hout (Finset.mem_Icc.mpr ⟨hmk, hle⟩)
      have hz := nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero m hF) k hlt
      simp [s, hz]
  calc
    _ = (∑ k ∈ Finset.Icc m n, s k) / (m.factorial : ℝ) := by
      rw [div_eq_mul_inv (∑ k ∈ Finset.Icc m n, s k), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmk := (Finset.mem_Icc.mp hk).1
      have hr : degenerateHarmonicRank lam α n (k - 1) = rankPartial n (L ^ k) := by
        simp only [degenerateHarmonicRank, rankPartial, L, show k - 1 + 1 = k by omega]
      rw [hr]
      simp only [s, F, degenerateStirlingSecond, rankPartial_neg_pow]
      field_simp
    _ = _ := by
      rw [restrictSum, total, show -(1 / α) = (-1 : ℝ) / α by ring,
        div_pow, div_div, mul_comm (α ^ m)]

end MetaMathlibExt
