/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein

/-!
# Eisenstein-series formula for `φ(q²)²φ(q⁵)²`

We prove `MetaMathlibExt.phi_sq_two_mul_phi_sq_five_eisenstein` for complex `q` with `‖q‖ < 1`.
Theta-square parity and the sign-change identity for the Eisenstein Lambert series reduce the
formula to `MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein`.

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*,
INTEGERS 25 (2025), Article A24, Lemma 3.3, Equation (3.14).
-/

namespace MetaMathlibExt

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

/-- **The Eisenstein series $P$ at $-q$.** For complex $q$ with $|q| < 1$, write
$P(x) = 1 - 24 \sum_{m \ge 1} m x^m / (1 - x^m)$. Then $P(-q) = -P(q) + 6 P(q^2) - 4 P(q^4)$. -/
public lemma eisenstein_neg (q : ℂ) (hq : ‖q‖ < 1) :
    𝐏 (-q) = -𝐏 q + 6 * 𝐏 (q ^ 2) - 4 * 𝐏 (q ^ 4) := by
  let f (x : ℂ) (n : ℕ) := (n : ℂ) * x ^ n / (1 - x ^ n)
  have hs (x : ℂ) (hx : ‖x‖ < 1) : Summable (f x) := by
    simpa only [f, pow_one] using summable_norm_pow_mul_geometric_div_one_sub 1 hx
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hneg : ‖-q‖ < 1 := by simpa using hq
  have hsplit (x : ℂ) (hx : ‖x‖ < 1) :
      (∑' n, f x (2 * n)) + (∑' n, f x (2 * n + 1)) = ∑' n, f x n :=
    tsum_even_add_odd ((hs x hx).comp_injective (by intro a b h; change 2 * a = 2 * b at h; omega))
      ((hs x hx).comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  have heven (x : ℂ) : (∑' n, f x (2 * n)) = 2 * ∑' n, f (x ^ 2) n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    ring
  have hodd : (∑' n, f (-q) (2 * n + 1)) + (∑' n, f q (2 * n + 1)) =
      2 * ∑' n, f (q ^ 2) (2 * n + 1) := by
    have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro a b h
      change 2 * a + 1 = 2 * b + 1 at h
      omega
    have hsneg : Summable (fun n => f (-q) (2 * n + 1)) := (hs (-q) hneg).comp_injective hi
    have hspos : Summable (fun n => f q (2 * n + 1)) := (hs q hq).comp_injective hi
    rw [← hsneg.tsum_add hspos, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hn : 2 * n + 1 ≠ 0 := by omega
    have hnq : ‖q ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq hn
    have hminus : 1 - q ^ (2 * n + 1) ≠ 0 := by
      intro h
      have he : q ^ (2 * n + 1) = 1 := by linear_combination -h
      simp [he] at hnq
    have hplus : 1 + q ^ (2 * n + 1) ≠ 0 := by
      intro h
      have he : q ^ (2 * n + 1) = -1 := by linear_combination h
      simp [he] at hnq
    have hsquare : 1 - (q ^ (2 * n + 1)) ^ 2 ≠ 0 := by
      have he : 1 - (q ^ (2 * n + 1)) ^ 2 =
          (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by ring
      rw [he]
      exact mul_ne_zero hminus hplus
    have hoddn : Odd (2 * n + 1) := ⟨n, by omega⟩
    simp only [f, hoddn.neg_pow, sub_neg_eq_add]
    rw [show (q ^ 2) ^ (2 * n + 1) = (q ^ (2 * n + 1)) ^ 2 by ring]
    field_simp [hminus, hplus, hsquare]
    ring
  have htotal : (∑' n, f (-q) n) + (∑' n, f q n) =
      6 * (∑' n, f (q ^ 2) n) - 4 * (∑' n, f (q ^ 4) n) := by
    have he : (∑' n, f (-q) (2 * n)) = ∑' n, f q (2 * n) := by
      apply tsum_congr
      intro n
      simp [f, pow_mul]
    have h₁ := hsplit (-q) hneg
    have h₂ := hsplit q hq
    have h₃ := hsplit (q ^ 2) hq2
    rw [he] at h₁
    rw [heven] at h₁ h₂ h₃
    simp only [← pow_mul, Nat.reduceMul] at h₃
    linear_combination -h₁ - h₂ + hodd + 2 * h₃
  have hP (x : ℂ) (hx : ‖x‖ < 1) : 𝐏 x = 1 - 24 * ∑' n, f x n := by
    rw [(hs x hx).tsum_eq_zero_add]
    simp [f]
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  rw [hP (-q) hneg, hP q hq, hP (q ^ 2) hq2, hP (q ^ 4) hq4]
  linear_combination -24 * htotal

private lemma phi_square_even (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 2 + (φ (-q)) ^ 2 = 2 * (φ (q ^ 2)) ^ 2 := by
  simpa only [← sq, mul_assoc] using
    ramanujanTheta_mul_add_mul_neg (a := q) (b := q) (c := q) (d := q) rfl
      (by rw [← sq, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero)

private lemma phi_sq_mul_phi_sq_five (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 2 * (φ (q ^ 5)) ^ 2 =
      -(1 / 18) * (𝐏 q + 5 * 𝐏 (q ^ 5) - 4 * 𝐏 (q ^ 4) - 20 * 𝐏 (q ^ 20))
        + 8 / 3 * q * (𝔣 (q ^ 2)) ^ 2 * (𝔣 (q ^ 10)) ^ 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < (2 : ℕ))
  have hr1 : ‖r‖ < 1 := by
    apply (pow_lt_one_iff_of_nonneg (norm_nonneg r) two_ne_zero).mp
    simpa only [← norm_pow, hr] using hq
  have hplus := phi_sq_mul_phi_sq_ten_eisenstein r hr1
  have hminus := phi_sq_mul_phi_sq_ten_eisenstein (-r) (by simpa using hr1)
  simp only [(by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow,
    (by decide : Even 8).neg_pow, (by decide : Even 10).neg_pow,
    (by decide : Even 20).neg_pow, (by decide : Even 40).neg_pow,
    (by decide : Odd 3).neg_pow, (by decide : Odd 5).neg_pow] at hminus
  have hphi := phi_square_even r hr1
  have hE := eisenstein_neg r hr1
  have hr5 : ‖r ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr1 (by decide)
  have hE5 := eisenstein_neg (r ^ 5) hr5
  norm_num only [← pow_mul, Nat.reduceMul] at hE5
  have havg : (φ (r ^ 2)) ^ 2 * (φ (r ^ 10)) ^ 2 =
      -(1 / 18) * (𝐏 (r ^ 2) + 5 * 𝐏 (r ^ 10) - 4 * 𝐏 (r ^ 8) - 20 * 𝐏 (r ^ 40))
        + 8 / 3 * r ^ 2 * (𝔣 (r ^ 4)) ^ 2 * (𝔣 (r ^ 20)) ^ 2 := by
    simp only [← pow_mul] at hplus hminus hE hE5 ⊢
    linear_combination (hplus + hminus) / 2 - (φ (r ^ 10)) ^ 2 / 2 * hphi -
      (hE + 5 * hE5) / 72
  simpa only [← hr, ← pow_mul, Nat.reduceMul] using havg

/-- **Eisenstein-series formula for $\varphi(q^2)^2\varphi(q^5)^2$.** Let $q$ be
a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$ for
Ramanujan's theta function, $f_k = \prod_{m \ge 1} (1 - q^{km})$, and $P_k = P(q^k)$, where
$P(x) = 1 - 24 \sum_{m \ge 1} m x^m / (1 - x^m)$ is the weight-two Eisenstein series. Then
$$
\varphi(q^2)^2\varphi(q^5)^2 = -\tfrac{1}{36}(P_1 - P_2 + 2P_4 + 5P_5 - 8P_8 - 5P_{10} + 10P_{20} -
40P_{40}) - \tfrac{2}{3} q f_2^2 f_{10}^2 + \tfrac{8}{3} q^2 f_4^2 f_{20}^2 -
4q^3 \frac{f_4^5 f_{10} f_{40}^2}{f_2 f_8^2 f_{20}}.
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 3.3, Equation (3.14). -/
public theorem phi_sq_two_mul_phi_sq_five_eisenstein (q : ℂ) (hq : ‖q‖ < 1) :
    (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      -(1 / 36) * (𝐏 q - 𝐏 (q ^ 2) + 2 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5) - 8 * 𝐏 (q ^ 8)
          - 5 * 𝐏 (q ^ 10) + 10 * 𝐏 (q ^ 20) - 40 * 𝐏 (q ^ 40))
        - 2 / 3 * q * (𝔣 (q ^ 2)) ^ 2 * (𝔣 (q ^ 10)) ^ 2
        + 8 / 3 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
        - 4 * q ^ 3 * ((𝔣 (q ^ 4)) ^ 5 * 𝔣 (q ^ 10) * (𝔣 (q ^ 40)) ^ 2
          / (𝔣 (q ^ 2) * (𝔣 (q ^ 8)) ^ 2 * 𝔣 (q ^ 20))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have heven := phi_square_even q hq
  have heven5 := phi_square_even (q ^ 5) hq5
  norm_num only [← pow_mul, Nat.reduceMul] at heven5
  have hF := phi_sq_mul_phi_sq_five q hq
  have hFneg := phi_sq_mul_phi_sq_five (-q) (by simpa using hq)
  simp only [(by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow,
    (by decide : Even 10).neg_pow, (by decide : Even 20).neg_pow,
    (by decide : Odd 5).neg_pow] at hFneg
  have hF2 := phi_sq_mul_phi_sq_five (q ^ 2) hq2
  norm_num only [← pow_mul, Nat.reduceMul] at hF2
  have hA := phi_sq_mul_phi_sq_ten_eisenstein q hq
  have hid : (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      2 * ((φ (q ^ 2)) ^ 2 * (φ (q ^ 10)) ^ 2) +
        ((φ q) ^ 2 * (φ (q ^ 5)) ^ 2 - (φ (-q)) ^ 2 * (φ (-(q ^ 5))) ^ 2) / 2 -
        (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 := by
    linear_combination (φ (-(q ^ 5))) ^ 2 / 2 * heven +
      ((φ (q ^ 2)) ^ 2 - (φ q) ^ 2 / 2) * heven5
  rw [hid, hF2, hF, hFneg, hA, eisenstein_neg q hq, eisenstein_neg (q ^ 5) hq5]
  norm_num only [← pow_mul, Nat.reduceMul]
  ring

end MetaMathlibExt
