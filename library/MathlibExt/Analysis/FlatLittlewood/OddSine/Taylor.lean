/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Combinatorics.Discrepancy.LinearDiscrepancy
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat Littlewood polynomials: rounding an odd sine polynomial to signs

Balister, Bollobás, Morris, Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*,
Ann. of Math. 192 (2020), Lemmas 5.4 and 5.5) round the coefficients of a sine polynomial on the
odd frequencies to signs while moving the polynomial by $O(\sqrt n)$ uniformly on $[0, \pi/2]$.
Their Taylor series is replaced here by the finite expansion
$e^{imh} = \sum_{\ell < n} (imh)^\ell/\ell! + R$ at the grid points $k/(8n)$, and the
discrepancy theorem is applied to the real and imaginary parts of the $\ell$-th coefficients.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset
open MathlibExt.Combinatorics.Discrepancy

private theorem norm_exp_sub_sum_le {t : ℝ} (ht : |t| ≤ 1 / 4) {n : ℕ} :
    ‖Complex.exp (t * Complex.I) - ∑ ℓ ∈ range n, ((t : ℂ) * Complex.I) ^ ℓ / ℓ.factorial‖ ≤
      2 * (1 / 4) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · norm_num [Complex.norm_exp_ofReal_mul_I]
  have hn : 1 ≤ n := by omega
  have hnorm : ‖(t : ℂ) * Complex.I‖ = |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hle : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by rw [hnorm]; linarith
  have hb := Complex.exp_bound hle (by omega : 0 < n)
  rw [hnorm] at hb
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) ≤ 2 := by
    rw [mul_inv_le_iff₀ (mul_pos (by linarith) (by linarith))]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hf (by linarith : (0 : ℝ) ≤ n)]
  calc _ ≤ |t| ^ n * ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) := hb
    _ ≤ (1 / 4) ^ n * 2 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht n) hfac (by positivity) (by positivity)
    _ = 2 * (1 / 4) ^ n := mul_comm _ _

private theorem sum_quarter_le (n : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∑ ℓ ∈ range n, (1 / 4 : ℝ) ^ ℓ * (A * ℓ + C) ≤ 2 * A + 2 * C := by
  have hpt : ∀ ℓ : ℕ, (1 / 4 : ℝ) ^ ℓ * (A * ℓ + C) ≤ A * (1 / 2) ^ ℓ + C * (1 / 2) ^ ℓ := by
    intro ℓ
    have h4 : (1 / 4 : ℝ) ^ ℓ = (1 / 2) ^ ℓ * (1 / 2) ^ ℓ := by rw [← mul_pow]; norm_num
    have h2 : (ℓ : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h22 : (1 / 2 : ℝ) ^ ℓ * 2 ^ ℓ = 1 := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) ≤ (1 / 2) ^ ℓ := by positivity
    have hl : (1 / 2 : ℝ) ^ ℓ * ℓ ≤ 1 := by
      calc (1 / 2 : ℝ) ^ ℓ * ℓ ≤ (1 / 2) ^ ℓ * 2 ^ ℓ := mul_le_mul_of_nonneg_left h2 hp
        _ = 1 := h22
    have hq : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hA hp),
      mul_le_mul_of_nonneg_left hq (mul_nonneg hC hp)]
  calc ∑ ℓ ∈ range n, (1 / 4 : ℝ) ^ ℓ * (A * ℓ + C) ≤
        ∑ ℓ ∈ range n, (A * (1 / 2) ^ ℓ + C * (1 / 2) ^ ℓ) := sum_le_sum fun ℓ _ => hpt ℓ
    _ = A * ∑ ℓ ∈ range n, (1 / 2 : ℝ) ^ ℓ + C * ∑ ℓ ∈ range n, (1 / 2 : ℝ) ^ ℓ := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ A * 2 + C * 2 := add_le_add (mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hA)
        (mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC)
    _ = 2 * A + 2 * C := by ring

private theorem re_im_mul_exp (r φ : ℝ) :
    ((r : ℂ) * Complex.exp (φ * Complex.I)).re = r * cos φ ∧
      ((r : ℂ) * Complex.exp (φ * Complex.I)).im = r * sin φ := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Rounding an odd sine polynomial to signs (a form of Balister et al., Lemmas 5.4 and 5.5; the
version for an arbitrary $x_0$ with an unspecified constant $E$ is derived here).** There is
$E \ge 0$ such that for every $n$ and every $x_0 \in [-1, 1]^n$ some $x \in \{-1, 1\}^n$ has
$\left|\sum_{j < n} (x_j - x_{0,j}) \sin((2j + 1)\theta)\right| \le E\sqrt n$ for all
$\theta \in [0, \pi/2]$. For $n = 0$ the sum
is empty. -/
theorem exists_sign_close : ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
    ∀ x₀ : Fin n → ℝ, (∀ j, |x₀ j| ≤ 1) → ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 →
        |∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ)| ≤ E * √n := by
  set A : ℝ := 16384 with hAdef
  set B : ℝ := 96 with hBdef
  set D : ℝ := 4354 with hDdef
  have hA : 0 < A := by norm_num [hAdef]
  have hB : 0 < B := by norm_num [hBdef]
  have hD0 : 0 < D := by norm_num [hDdef]
  set κ : ℝ := 56 * B with hκ
  set C : ℝ := A * κ + 1 + D with hC
  have hκ0 : 0 ≤ κ := by positivity
  have hC0 : 0 ≤ C := by positivity
  refine ⟨4 * A + 4 * C + 4, by positivity, fun n x₀ hx₀ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · exact ⟨x₀, fun j => j.elim0, fun θ _ _ => by simp⟩
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  -- frequencies, grid points and the constraint vectors
  set m : Fin n → ℝ := fun j => 2 * (j : ℝ) + 1 with hmdef
  have hm0 : ∀ j, 0 ≤ m j := fun j => by simp only [hmdef]; positivity
  have hm1 : ∀ j, m j ≤ 2 * n := fun j => by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    simp only [hmdef]; linarith
  set θk : Fin (14 * n) → ℝ := fun k => (k : ℝ) / (8 * n) with hθk
  set v : Fin (14 * n) × Fin n × Bool → Fin n → ℝ := fun t j =>
    (m j / (2 * n)) ^ (t.2.1 : ℕ) *
      (if t.2.2 then cos (m j * θk t.1) else sin (m j * θk t.1)) with hvdef
  set c : Fin (14 * n) × Fin n × Bool → ℝ := fun t => √(A * (((t.2.1 : ℕ) : ℝ) + κ)) with hcdef
  -- the constraint budget
  have hc2 : ∀ t, -(c t) ^ 2 / A = -κ + -(((t.2.1 : ℕ) : ℝ)) := fun t => by
    simp only [hcdef]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hhalf : ∀ ℓ : ℕ, Real.exp (-(ℓ : ℝ)) ≤ (1 / 2) ^ ℓ := fun ℓ => by
    rw [show -(ℓ : ℝ) = ℓ * (-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 ℓ
  have hgeo : ∑ ℓ : Fin n, (1 / 2 : ℝ) ^ (ℓ : ℕ) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun ℓ => (1 / 2 : ℝ) ^ ℓ)]
    exact sum_geometric_two_le n
  have hκexp : Real.exp (-κ) * (56 * n) ≤ n / B := by
    have h1 := Real.add_one_le_exp κ
    have h2 : Real.exp (-κ) ≤ (56 * B)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith)
    calc Real.exp (-κ) * (56 * n) ≤ (56 * B)⁻¹ * (56 * n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = n / B := by field_simp
  have hsum : ∑ t, Real.exp (-(c t) ^ 2 / A) ≤ n / B := by
    calc ∑ t, Real.exp (-(c t) ^ 2 / A) =
          ∑ t : Fin (14 * n) × Fin n × Bool,
            Real.exp (-κ) * Real.exp (-(((t.2.1 : ℕ) : ℝ))) :=
          sum_congr rfl fun t _ => by rw [hc2, Real.exp_add]
      _ ≤ ∑ t : Fin (14 * n) × Fin n × Bool, Real.exp (-κ) * (1 / 2) ^ (t.2.1 : ℕ) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hhalf _) (Real.exp_pos _).le
      _ = Real.exp (-κ) * (14 * n * (2 * ∑ ℓ : Fin n, (1 / 2 : ℝ) ^ (ℓ : ℕ))) := by
          rw [← mul_sum]
          congr 1
          simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
          push_cast
          ring
      _ ≤ Real.exp (-κ) * (56 * n) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          nlinarith
      _ ≤ n / B := hκexp
  obtain ⟨x, hx, hxb⟩ :=
    exists_sign_vector_abs_sum_sub_le v c x₀
      (fun t => Real.sqrt_nonneg _) hx₀ hsum
  refine ⟨x, hx, fun θ hθ0 hθ1 => ?_⟩
  -- every constraint holds with the explicit bound
  have hvn : ∀ t, ‖v t‖ ≤ 1 := fun t => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    simp only [hvdef]
    rw [abs_mul, abs_pow]
    have h1 : |m j / (2 * n)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hm0 j) (by positivity)), div_le_one (by positivity)]
      exact hm1 j
    have h2 : |(if t.2.2 then cos (m j * θk t.1) else sin (m j * θk t.1))| ≤ 1 := by
      split_ifs
      · exact abs_cos_le_one _
      · exact abs_sin_le_one _
    calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcD : ∀ t, |∑ j, (x j - x₀ j) * v t j| ≤
      (A * (((t.2.1 : ℕ) : ℝ) + κ) + 1 + D) * √n := fun t => by
    have hct : c t ≤ A * (((t.2.1 : ℕ) : ℝ) + κ) + 1 := by
      simp only [hcdef]
      have hy : 0 ≤ A * (((t.2.1 : ℕ) : ℝ) + κ) := by positivity
      have := Real.sq_sqrt hy
      nlinarith [Real.sqrt_nonneg (A * (((t.2.1 : ℕ) : ℝ) + κ)),
        sq_nonneg (√(A * (((t.2.1 : ℕ) : ℝ) + κ)) - 1 / 2)]
    have hcn : 0 ≤ (c t + D) * √n :=
      mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hD0.le) (Real.sqrt_nonneg _)
    calc _ ≤ (c t + D) * √n * ‖v t‖ := hxb t
      _ ≤ (c t + D) * √n * 1 := mul_le_mul_of_nonneg_left (hvn t) hcn
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- the grid point below θ
  have h8 : 0 ≤ 8 * (n : ℝ) * θ := by positivity
  have hfl := Nat.floor_le h8
  have hfl2 := Nat.lt_floor_add_one (8 * (n : ℝ) * θ)
  have hk : ⌊8 * (n : ℝ) * θ⌋₊ < 14 * n := by
    have h1 := mul_le_mul_of_nonneg_left hθ1 hn0.le
    have h2 := mul_lt_mul_of_pos_left pi_lt_d2 hn0
    have : (⌊8 * (n : ℝ) * θ⌋₊ : ℝ) < 14 * n := by nlinarith
    exact_mod_cast this
  set kk : Fin (14 * n) := ⟨⌊8 * (n : ℝ) * θ⌋₊, hk⟩ with hkk
  set δ : ℝ := θ - θk kk with hδ
  have hδ8 : 8 * n * δ = 8 * n * θ - ⌊8 * (n : ℝ) * θ⌋₊ := by
    simp only [hδ, hθk, hkk]
    field_simp
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ 8 * n * δ := by rw [hδ8]; linarith
    nlinarith
  have hδ1 : 2 * n * δ ≤ 1 / 4 := by
    have : 8 * n * δ ≤ 1 := by rw [hδ8]; linarith
    linarith
  -- the complex form of the difference
  set d : Fin n → ℝ := fun j => x j - x₀ j with hddef
  have hd : ∀ j, |d j| ≤ 2 := fun j => by
    have h1 := hx₀ j
    rw [abs_le] at h1 ⊢
    simp only [hddef]
    rcases hx j with h | h <;> rw [h] <;> constructor <;> linarith [h1.1, h1.2]
  set e : Fin n → ℂ := fun j => Complex.exp ((m j * θk kk : ℝ) * Complex.I) with hedef
  set a : ℕ → ℂ := fun ℓ => ((2 * n * δ : ℝ) * Complex.I) ^ ℓ / ℓ.factorial with hadef
  set R : Fin n → ℂ := fun j => Complex.exp ((m j * δ : ℝ) * Complex.I) -
    ∑ ℓ ∈ range n, ((m j * δ : ℝ) * Complex.I) ^ ℓ / ℓ.factorial with hRdef
  set W : ℕ → ℂ := fun ℓ => ∑ j, ((d j * (m j / (2 * n)) ^ ℓ : ℝ) : ℂ) * e j with hWdef
  have hexpand : ∀ j, Complex.exp ((m j * θ : ℝ) * Complex.I) =
      e j * (∑ ℓ ∈ range n, a ℓ * ((m j / (2 * n)) ^ ℓ : ℝ) + R j) := fun j => by
    have hθ : θ = θk kk + δ := by simp only [hδ]; ring
    have hsplit : Complex.exp ((m j * θ : ℝ) * Complex.I) =
        e j * Complex.exp ((m j * δ : ℝ) * Complex.I) := by
      simp only [hedef]
      rw [← Complex.exp_add, hθ]
      congr 1
      push_cast
      ring
    have hterm : ∀ ℓ ∈ range n, ((m j * δ : ℝ) * Complex.I) ^ ℓ / ℓ.factorial =
        a ℓ * ((m j / (2 * n)) ^ ℓ : ℝ) := fun ℓ _ => by
      simp only [hadef]
      have hr : m j * δ = 2 * n * δ * (m j / (2 * n)) := by
        field_simp
      have : ((m j * δ : ℝ) : ℂ) * Complex.I =
          ((2 * n * δ : ℝ) * Complex.I) * ((m j / (2 * n) : ℝ) : ℂ) := by
        rw [hr]
        push_cast
        ring
      rw [this, mul_pow]
      push_cast
      ring
    rw [hsplit, ← sum_congr rfl hterm]
    simp only [hRdef]
    ring
  have hZ : ∑ j, ((d j : ℝ) : ℂ) * Complex.exp ((m j * θ : ℝ) * Complex.I) =
      ∑ ℓ ∈ range n, a ℓ * W ℓ + ∑ j, ((d j : ℝ) : ℂ) * e j * R j := by
    calc ∑ j, ((d j : ℝ) : ℂ) * Complex.exp ((m j * θ : ℝ) * Complex.I) =
          ∑ j, (∑ ℓ ∈ range n, a ℓ * (((d j * (m j / (2 * n)) ^ ℓ : ℝ) : ℂ) * e j) +
            ((d j : ℝ) : ℂ) * e j * R j) := sum_congr rfl fun j _ => by
          rw [hexpand j, mul_add, mul_add, mul_sum, mul_sum]
          congr 1
          · exact sum_congr rfl fun ℓ _ => by push_cast; ring
          · ring
      _ = ∑ ℓ ∈ range n, a ℓ * W ℓ + ∑ j, ((d j : ℝ) : ℂ) * e j * R j := by
          rw [sum_add_distrib, sum_comm]
          simp only [hWdef, mul_sum]
  -- bounds on the pieces
  have hW : ∀ ℓ ∈ range n, ‖W ℓ‖ ≤ 2 * ((A * ℓ + C) * √n) := fun ℓ hℓ => by
    have hℓn : ℓ < n := mem_range.mp hℓ
    have hre : (W ℓ).re = ∑ j, (x j - x₀ j) * v (kk, ⟨ℓ, hℓn⟩, true) j := by
      simp only [hWdef, Complex.re_sum, hedef, (re_im_mul_exp _ _).1, hvdef, hddef, ↓reduceIte]
      exact sum_congr rfl fun j _ => by ring
    have him : (W ℓ).im = ∑ j, (x j - x₀ j) * v (kk, ⟨ℓ, hℓn⟩, false) j := by
      simp only [hWdef, Complex.im_sum, hedef, (re_im_mul_exp _ _).2, hvdef, hddef]
      exact sum_congr rfl fun j _ => by simp; ring
    have h1 := hcD (kk, ⟨ℓ, hℓn⟩, true)
    have h2 := hcD (kk, ⟨ℓ, hℓn⟩, false)
    simp only at h1 h2
    calc ‖W ℓ‖ ≤ |(W ℓ).re| + |(W ℓ).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (A * (ℓ + κ) + 1 + D) * √n + (A * (ℓ + κ) + 1 + D) * √n := by
          rw [hre, him]; exact add_le_add h1 h2
      _ = 2 * ((A * ℓ + C) * √n) := by simp only [hC]; ring
  have ha : ∀ ℓ, ‖a ℓ‖ ≤ (1 / 4) ^ ℓ := fun ℓ => by
    simp only [hadef]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
    calc (2 * n * δ) ^ ℓ / ℓ.factorial ≤ (2 * n * δ) ^ ℓ / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hf
      _ = (2 * n * δ) ^ ℓ := div_one _
      _ ≤ (1 / 4) ^ ℓ := pow_le_pow_left₀ (by positivity) hδ1 ℓ
  have hR : ∀ j, ‖R j‖ ≤ 2 * (1 / 4) ^ n := fun j => by
    simp only [hRdef]
    apply norm_exp_sub_sum_le
    rw [abs_of_nonneg (mul_nonneg (hm0 j) hδ0)]
    have := mul_le_mul_of_nonneg_right (hm1 j) hδ0
    linarith
  have he : ∀ j, ‖e j‖ = 1 := fun j => by
    simp only [hedef]; exact Complex.norm_exp_ofReal_mul_I _
  have hn4 : (n : ℝ) * (1 / 4) ^ n ≤ 1 := by
    have h4 : (n : ℝ) ≤ 4 ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  have hsqrt : 1 ≤ √(n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  -- assemble
  have hIm : (∑ j, ((d j : ℝ) : ℂ) * Complex.exp ((m j * θ : ℝ) * Complex.I)).im =
      ∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ) := by
    simp only [Complex.im_sum, (re_im_mul_exp _ _).2, hddef, hmdef]
  rw [← hIm]
  calc _ ≤ ‖∑ j, ((d j : ℝ) : ℂ) * Complex.exp ((m j * θ : ℝ) * Complex.I)‖ :=
        Complex.abs_im_le_norm _
    _ = ‖∑ ℓ ∈ range n, a ℓ * W ℓ + ∑ j, ((d j : ℝ) : ℂ) * e j * R j‖ := by rw [hZ]
    _ ≤ ∑ ℓ ∈ range n, ‖a ℓ * W ℓ‖ + ∑ j, ‖((d j : ℝ) : ℂ) * e j * R j‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ ∑ ℓ ∈ range n, (1 / 4 : ℝ) ^ ℓ * (2 * ((A * ℓ + C) * √n)) +
          ∑ _j : Fin n, 2 * (2 * (1 / 4 : ℝ) ^ n) := by
        apply add_le_add
        · refine sum_le_sum fun ℓ hℓ => ?_
          rw [norm_mul]
          exact mul_le_mul (ha ℓ) (hW ℓ hℓ) (norm_nonneg _) (by positivity)
        · refine sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hd j) (hR j) (norm_nonneg _) (by norm_num)
    _ = 2 * √n * ∑ ℓ ∈ range n, (1 / 4 : ℝ) ^ ℓ * (A * ℓ + C) + 4 * ((n : ℝ) * (1 / 4) ^ n) := by
        rw [mul_sum]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        · exact sum_congr rfl fun ℓ _ => by ring
        · ring
    _ ≤ 2 * √n * (2 * A + 2 * C) + 4 * 1 := by
        gcongr
        exact sum_quarter_le n hA.le hC0
    _ ≤ (4 * A + 4 * C + 4) * √n := by nlinarith

end MathlibExt.Analysis.FlatLittlewood
