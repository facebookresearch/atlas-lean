/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Combinatorics.Discrepancy.LinearDiscrepancy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat Littlewood polynomials: signing the bad intervals

Balister, Bollobás, Morris, Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*,
Ann. of Math. 192 (2020), Lemma 5.3) choose a sign $\alpha_i$ for every interval of a bad family
so that the target coefficients
$\hat\varepsilon_j = 4K\sqrt n \sum_i \alpha_i \int_{I_i} \sin((2j + 1)\theta)\,d\theta$ all lie
in $[-1, 1]$, provided the family has at most $\gamma n$ intervals for a small $\gamma$. The form
for an arbitrary real $K$ (`exists_signs_small`) is derived here; Lemma 5.3, stated there for a
fixed $K > 0$, is the special case $K > 0$.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset
open MathlibExt.Combinatorics.Discrepancy

/-- **Signing the bad intervals (a form of Balister et al., Lemma 5.3; arbitrary $K$ derived
here).** For every real $K$ there is $\gamma \in (0, 1/1000]$ such that for every $n$ every bad
family $I_i = [a_i\pi/n, b_i\pi/n]$, $i < N$ (natural numbers $100 \le a_i < b_i \le a_i + 6$ with
$2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$), with $N \le \gamma n$ has signs
$\alpha_i = \pm 1$ with
$\left|4K\sqrt n \sum_i \alpha_i \int_{I_i} \sin((2j+1)\theta)\,d\theta\right| \le 1$ for every
$j < n$.

Lemma 5.3 itself, for a fixed $K > 0$, is the special case $K > 0$. The case $K < 0$ follows from
the case $-K$, since the quantity only changes sign, and for $K = 0$ the quantity is $0$. -/
theorem exists_signs_small {K : ℝ} :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 1000 ∧ ∀ (n : ℕ) (F : BadFamily n), (F.N : ℝ) ≤ γ * n →
      ∃ α : Fin F.N → ℝ, (∀ i, α i = 1 ∨ α i = -1) ∧ ∀ j : Fin n,
        |4 * K * √n * ∑ i, α i * ∫ θ in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
          sin ((2 * (j : ℝ) + 1) * θ)| ≤ 1 := by
  wlog hK : 0 < K generalizing K with H
  · rcases (not_lt.mp hK).lt_or_eq with hK | rfl
    · obtain ⟨γ, hγ0, hγ1, h⟩ := H (K := -K) (neg_pos.mpr hK)
      refine ⟨γ, hγ0, hγ1, fun n F hN => ?_⟩
      obtain ⟨α, hα, hb⟩ := h n F hN
      refine ⟨α, hα, fun j => ?_⟩
      have := hb j
      rwa [show 4 * -K = -(4 * K) by ring, neg_mul, neg_mul, abs_neg] at this
    · exact ⟨1 / 1000, by norm_num, le_rfl, fun n F _ =>
        ⟨fun _ => 1, fun _ => Or.inl rfl, fun j => by simp⟩⟩
  set A : ℝ := 16384 with hAdef
  set B : ℝ := 96 with hBdef
  set D : ℝ := 4354 with hDdef
  have hA : 0 < A := by norm_num [hAdef]
  have hB : 0 < B := by norm_num [hBdef]
  have hD0 : 0 < D := by norm_num [hDdef]
  set W : ℝ := (24 * π * K) ^ 2 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨min (1 / 1000) (min (1 / (4 * W * D ^ 2)) (1 / (64 * W ^ 2 * A ^ 2 * B))),
    by positivity, min_le_left _ _, fun n F hN => ?_⟩
  have hγ1 : min (1 / 1000) (min (1 / (4 * W * D ^ 2)) (1 / (64 * W ^ 2 * A ^ 2 * B))) ≤
      1 / (4 * W * D ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hγ2 : min (1 / 1000) (min (1 / (4 * W * D ^ 2)) (1 / (64 * W ^ 2 * A ^ 2 * B))) ≤
      1 / (64 * W ^ 2 * A ^ 2 * B) := (min_le_right _ _).trans (min_le_right _ _)
  rcases Nat.eq_zero_or_pos F.N with hN0 | hNpos
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    have : (univ : Finset (Fin F.N)) = ∅ := by
      rw [univ_eq_empty_iff, hN0]; infer_instance
    rw [this, sum_empty, mul_zero, abs_zero]
    norm_num
  have hNr : (1 : ℝ) ≤ F.N := by exact_mod_cast hNpos
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [h0, mul_zero] at hN
    linarith
  have hNpos' : (0 : ℝ) < F.N := by linarith
  set y : ℝ := B * n / F.N with hy
  have hy0 : 0 < y := by positivity
  set c : ℝ := √(2 * A * √y) with hc
  have hc2 : c ^ 2 = 2 * A * √y := Real.sq_sqrt (by positivity)
  set v : Fin n → Fin F.N → ℝ := fun j i =>
    4 * K * √n * ∫ θ in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
      sin ((2 * (j : ℝ) + 1) * θ) with hvdef
  -- the constraint budget
  have hexp : Real.exp (-c ^ 2 / A) ≤ y⁻¹ := by
    rw [hc2, show -(2 * A * √y) / A = -(2 * √y) by field_simp, Real.exp_neg]
    apply inv_anti₀ hy0
    have h1 := Real.add_one_le_exp (√y)
    have h2 : Real.exp (2 * √y) = Real.exp (√y) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [Real.sq_sqrt hy0.le, Real.sqrt_nonneg y]
  have hsum : ∑ _j : Fin n, Real.exp (-c ^ 2 / A) ≤ (F.N : ℝ) / B := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ) * Real.exp (-c ^ 2 / A) ≤ n * y⁻¹ := mul_le_mul_of_nonneg_left hexp hnpos.le
      _ = F.N / B := by rw [hy]; field_simp
  obtain ⟨α, hα, hb⟩ := exists_sign_vector_abs_sum_sub_le v (fun _ => c) (fun _ => 0)
    (fun _ => Real.sqrt_nonneg _) (fun _ => by simp) hsum
  refine ⟨α, hα, fun j => ?_⟩
  -- the size of the constraint vectors
  have hvb : ‖v j‖ ≤ 24 * π * K * √n / n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hab : (F.a i : ℝ) ≤ F.b i := by exact_mod_cast (F.a_lt_b i).le
    have hb6 : (F.b i : ℝ) ≤ F.a i + 6 := by exact_mod_cast F.b_le i
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (F.a i : ℝ) * π / n) (b := (F.b i : ℝ) * π / n) (C := 1)
      (f := fun θ => sin ((2 * (j : ℝ) + 1) * θ))
      (fun θ _ => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
    have hlen : |(F.b i : ℝ) * π / n - F.a i * π / n| ≤ 6 * π / n := by
      rw [← sub_div, ← sub_mul, abs_of_nonneg (div_nonneg
        (mul_nonneg (by linarith) pi_pos.le) hnpos.le)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) pi_pos.le)
        hnpos.le
    simp only [hvdef]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * K * √n)]
    rw [Real.norm_eq_abs] at hint
    calc 4 * K * √n * |∫ θ in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
          sin ((2 * (j : ℝ) + 1) * θ)| ≤ 4 * K * √n * (1 * (6 * π / n)) :=
          mul_le_mul_of_nonneg_left (hint.trans (by linarith)) (by positivity)
      _ = 24 * π * K * √n / n := by ring
  -- the numerical inequality
  have key1 : 4 * W * D ^ 2 * F.N ≤ n := by
    have h := mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_right hγ1 hnpos.le))
      (by positivity : (0 : ℝ) ≤ 4 * W * D ^ 2)
    rwa [show 4 * W * D ^ 2 * (1 / (4 * W * D ^ 2) * n) = n by field_simp] at h
  have key2 : 64 * W ^ 2 * A ^ 2 * B * F.N ≤ n := by
    have h := mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_right hγ2 hnpos.le))
      (by positivity : (0 : ℝ) ≤ 64 * W ^ 2 * A ^ 2 * B)
    rwa [show 64 * W ^ 2 * A ^ 2 * B * (1 / (64 * W ^ 2 * A ^ 2 * B) * n) = n by
      field_simp] at h
  have hz : √y ≤ n / (8 * W * A * F.N) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, hy,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key2 (by positivity : (0 : ℝ) ≤ n * F.N)]
  have hfin : ((c + D) * (24 * π * K) * √(F.N : ℝ)) ^ 2 ≤ n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hW]
    have hcd : (c + D) ^ 2 ≤ 2 * c ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (c - D)]
    have h3 : 4 * W * A * √y * F.N ≤ n / 2 := by
      calc 4 * W * A * √y * F.N ≤ 4 * W * A * (n / (8 * W * A * F.N)) * F.N := by gcongr
        _ = n / 2 := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_right hcd (by positivity : (0 : ℝ) ≤ W * F.N)
    rw [hc2] at h4
    nlinarith
  have hcD : 0 ≤ (c + D) * (24 * π * K) * √(F.N : ℝ) := by positivity
  have hle : (c + D) * (24 * π * K) * √(F.N : ℝ) ≤ √n :=
    (Real.le_sqrt hcD hnpos.le).mpr hfin
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsn : √(n : ℝ) / n = 1 / √n := by
    rw [div_eq_div_iff hnpos.ne' hsq.ne', one_mul, Real.mul_self_sqrt hnpos.le]
  have heq : 4 * K * √n * ∑ i, α i * ∫ θ in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
      sin ((2 * (j : ℝ) + 1) * θ) = ∑ i, (α i - (fun _ => (0 : ℝ)) i) * v j i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [hvdef]; ring
  rw [heq]
  calc _ ≤ (c + D) * √(F.N : ℝ) * ‖v j‖ := hb j
    _ ≤ (c + D) * √(F.N : ℝ) * (24 * π * K * √n / n) :=
        mul_le_mul_of_nonneg_left hvb (by positivity)
    _ = (c + D) * (24 * π * K) * √(F.N : ℝ) * (√n / n) := by ring
    _ ≤ √n * (1 / √n) := by
        rw [hsn]; exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 := by field_simp

end MathlibExt.Analysis.FlatLittlewood
