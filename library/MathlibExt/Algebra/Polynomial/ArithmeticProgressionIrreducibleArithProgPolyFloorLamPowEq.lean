/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Analysis.SpecialFunctions.RpowRationalLowerBound

/-!
# Exact floor at a power of the arithmetic-progression auxiliary root

`arithProgPoly_floor_lam_pow_eq` proves the exact floor for positive natural coefficients
`a`, `d`, degree `m ≥ 2`, and `1 ≤ p ≤ m - 1` satisfying `p * (m - p) * d ^ 2 < 2 * a`,
when the positive real root solves the auxiliary equation.

The single-exponent bound controls the quadratic defect in a fractional-power lower bound.
A cubic comparison gives the upper bound at the weak cutoff; when that cutoff fails,
the integer hypotheses give `d = 1` and `m = 2 * a`, and a sharper rational comparison applies.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive Arithmetic
  Progression*, INTEGERS 26 (2026), Article A92, Proposition 5.
* The private fractional-power estimates are adapted from `rpow_nat_div` and
  `second_order_lower` in
  `MathlibExt/Algebra/Polynomial/ArithmeticProgressionAuxiliaryFloor.lean` at
  https://github.com/facebookresearch/atlas-lean/pull/8083
  (revision `4b0c374bd66cda6a732381bf49635607776f6fbe`).
-/

namespace MetaMathlibExt

private theorem rpow_nat_div {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (x ^ n) ^ ((p : ℝ) / n) = x ^ p := by
  rw [← Real.rpow_natCast_mul hx, mul_div_cancel₀ (p : ℝ) (Nat.cast_ne_zero.mpr hn),
    Real.rpow_natCast]

private theorem second_order_lower {r u : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hu : 0 ≤ u) :
    1 + r * u - r * (1 - r) * u ^ 2 / 2 ≤ (1 + u) ^ r := by
  have monotone (f f' : ℝ → ℝ) (h : ∀ x ≥ 0, HasDerivAt f (f' x) x)
      (hn : ∀ x ≥ 0, 0 ≤ f' x) : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun x hx ↦ (h x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(h x hx.le).deriv]
      exact hn x hx.le
  have hpow (q x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q) (q * (1 + x) ^ (q - 1)) x := by
    have hx' : 1 + x ≠ 0 := by positivity
    simpa only [id, one_mul] using
      ((hasDerivAt_id x).const_add 1).rpow_const (p := q) (Or.inl hx')
  let D (x : ℝ) := (1 + x) ^ (r - 1) - 1 + (1 - r) * x
  have hD : MonotoneOn D (Set.Ici 0) := by
    refine monotone D (fun x ↦ (r - 1) * (1 + x) ^ (r - 1 - 1) + (1 - r)) ?_ ?_
    · intro x hx
      exact ((hpow (r - 1) x hx).sub_const 1).add (hasDerivAt_const_mul (1 - r))
    · intro x hx
      have hq := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + x by linarith)
        (show r - 1 - 1 ≤ 0 by linarith)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hq)]
  have hD₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ D x := by
    simpa [D] using hD (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  let E (x : ℝ) := (1 + x) ^ r - (1 + r * x - r * (1 - r) * x ^ 2 / 2)
  have hE : MonotoneOn E (Set.Ici 0) := by
    refine monotone E (fun x ↦ r * D x) ?_ ?_
    · intro x hx
      apply ((hpow r x hx).sub (((hasDerivAt_const_mul r).const_add 1).sub
        ((((hasDerivAt_id x).pow 2).const_mul (r * (1 - r))).div_const 2))).congr_deriv
      simp only [D, id, Nat.cast_ofNat, mul_one]
      ring
    · intro x hx
      exact mul_nonneg hr (hD₀ x hx)
  exact sub_nonneg.mp (by simpa [E] using hE (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu)

private theorem cubic_pos_of_le {u t x y : ℝ} (hu : 0 < u) (ht : 0 < t)
    (ht₁ : t ≤ 1) (hy : 0 < y) (hyx : y ≤ x)
    (hNy : 0 < (1 + u) * (y ^ 3 + (1 - t) * y ^ 2) -
      (1 + (u + 2 * t)) * y - (1 + (u + t))) :
    0 < (1 + u) * (x ^ 3 + (1 - t) * x ^ 2) -
      (1 + (u + 2 * t)) * x - (1 + (u + t)) := by
  let N (z : ℝ) := (1 + u) * (z ^ 3 + (1 - t) * z ^ 2) -
    (1 + (u + 2 * t)) * z - (1 + (u + t))
  have hx : 0 < x := hy.trans_le hyx
  have hratio (z : ℝ) (hz : 0 < z) : N z / z =
      (1 + u) * (z ^ 2 + (1 - t) * z) - (1 + (u + 2 * t)) -
      (1 + (u + t)) / z := by
    dsimp only [N]
    field_simp [hz.ne']
  have hmono : N y / y ≤ N x / x := by
    rw [hratio y hy, hratio x hx]
    have ht₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    gcongr
  exact (div_pos_iff_of_pos_right hx).mp ((div_pos hNy hy).trans_le hmono)

private theorem cubic_pos_weak {u t x : ℝ} (hu : 0 < u) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcut : u + 2 * t ≤ 2) (hx : (2 + (u + 2 * t)) / (2 + u) < x) :
    0 < (1 + u) * (x ^ 3 + (1 - t) * x ^ 2) -
      (1 + (u + 2 * t)) * x - (1 + (u + t)) := by
  let v := u + 2 * t
  let y := (2 + v) / (2 + u)
  let N (z : ℝ) := (1 + u) * (z ^ 3 + (1 - t) * z ^ 2) -
    (1 + v) * z - (1 + (u + t))
  have hv : 0 < v := by dsimp only [v]; positivity
  have hden : 0 < 2 + u := by positivity
  have hy : 0 < y := div_pos (by positivity) hden
  have hNy : 0 < N y := by
    have hid : N y * (2 + u) ^ 3 =
        u * t * ((2 + u) * (4 - v ^ 2) + 4 * t ^ 2) := by
      dsimp only [N, y, v]
      field_simp [hden.ne']
      ring
    have hgap : 0 ≤ 4 - v ^ 2 := by nlinarith
    have hpos : 0 < N y * (2 + u) ^ 3 := by rw [hid]; positivity
    exact pos_of_mul_pos_left hpos (by positivity)
  exact cubic_pos_of_le hu ht ht₁ hy hx.le hNy

private theorem cutoff_or_even {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (hbase : (m - 1) * d ^ 2 < 2 * a) :
    (m + 1) * d ≤ 2 * a ∨ (d = 1 ∧ m = 2 * a) := by
  by_cases hd₁ : d = 1
  · norm_num [hd₁] at hbase ⊢
    omega
  have hd₂ : 2 ≤ d := by omega
  left
  by_cases hm₂ : m = 2
  · subst m
    norm_num at hbase ⊢
    by_cases hd₃ : d = 2
    · subst d
      norm_num at hbase ⊢
      omega
    have hd₃' : 3 ≤ d := by omega
    have hdsq : 3 * d ≤ d ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right d hd₃'
    omega
  have hm₃ : 3 ≤ m := by omega
  have hc₀ := Nat.mul_le_mul_left (m - 1) hd₂
  have hc : m + 1 ≤ (m - 1) * d := by omega
  have hc' := Nat.mul_le_mul_right d hc
  nlinarith

private theorem cubic_pos_even {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x)
    (hpow : (3 : ℝ) < x ^ (2 * a)) :
    0 < (3 - 1 / (a : ℝ)) * (x ^ 3 + (1 - 1 / (a : ℝ)) * x ^ 2) -
      (3 + 1 / (a : ℝ)) * x - 3 := by
  by_cases ha₁ : a = 1
  · subst a
    norm_num at hpow ⊢
    have hx₁ : (3 / 2 : ℝ) < x := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hpow hx]
  have ha₂ : 2 ≤ a := by omega
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha₂
  have ha₀ : (0 : ℝ) < a := by positivity
  have hhalf : (19 / 11 : ℝ) < x ^ a := by
    rw [mul_comm 2 a, pow_mul] at hpow
    have hp : 0 < x ^ a := by positivity
    nlinarith
  have ht : (0 : ℝ) < 8 / (11 * (a : ℝ)) := by positivity
  have hrat := one_add_mul_rpow_inv_gt ha₂ ht
  have hbase : (1 : ℝ) + a * (8 / (11 * (a : ℝ))) = 19 / 11 := by field_simp; ring
  rw [hbase] at hrat
  have hroot : (19 / 11 : ℝ) ^ (1 / (a : ℝ)) < x := by
    simpa only [one_div, Real.pow_rpow_inv_natCast hx.le (by omega : a ≠ 0)] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 19 / 11) hhalf
        (by positivity : (0 : ℝ) < 1 / (a : ℝ))
  let y : ℝ := (15 * a + 4) / (15 * a - 4)
  have hd : (0 : ℝ) < 15 * a - 4 := by linarith
  have heq : (2 + ((a : ℝ) + 1) * (8 / (11 * (a : ℝ)))) /
      (2 + ((a : ℝ) - 1) * (8 / (11 * (a : ℝ)))) = y := by
    dsimp only [y]
    field_simp [ha₀.ne', hd.ne']
    ring_nf
    field_simp [show (-8 + (a : ℝ) * 30) ≠ 0 by linarith,
      show (-4 + (a : ℝ) * 15) ≠ 0 by linarith]
    ring
  rw [heq] at hrat
  have hyx : y < x := hrat.trans hroot
  have hy : 0 < y := by dsimp only [y]; positivity
  let N (z : ℝ) := (3 - 1 / (a : ℝ)) * (z ^ 3 + (1 - 1 / (a : ℝ)) * z ^ 2) -
    (3 + 1 / (a : ℝ)) * z - 3
  have hNy : 0 < N y := by
    have hid : N y * ((a : ℝ) ^ 2 * (15 * a - 4) ^ 3) =
        1350 * ((a : ℝ) - 1) ^ 4 + 3375 * ((a : ℝ) - 1) ^ 3 +
        3405 * ((a : ℝ) - 1) ^ 2 + 1973 * ((a : ℝ) - 1) + 529 := by
      dsimp only [N, y]
      have hd₃ : (-64 + (a : ℝ) * 720 - (a : ℝ) ^ 2 * 2700 +
          (a : ℝ) ^ 3 * 3375) ≠ 0 := by
        have h : (15 * (a : ℝ) - 4) ^ 3 ≠ 0 := pow_ne_zero 3 hd.ne'
        convert h using 1; ring
      field_simp [ha₀.ne', hd.ne']
      ring_nf
      field_simp [hd₃]
      ring
    have hpos : 0 < N y * ((a : ℝ) ^ 2 * (15 * a - 4) ^ 3) := by
      rw [hid]
      have : 0 ≤ (a : ℝ) - 1 := by linarith
      positivity
    exact pos_of_mul_pos_left hpos (by positivity)
  have hu : (0 : ℝ) < 2 - 1 / (a : ℝ) := by
    have : 1 / (a : ℝ) ≤ 1 := (div_le_one ha₀).2 (by linarith)
    linarith
  have ht₁ : 1 / (a : ℝ) ≤ 1 := (div_le_one ha₀).2 (by linarith)
  have h := cubic_pos_of_le hu (by positivity : (0 : ℝ) < 1 / (a : ℝ)) ht₁ hy hyx.le
    (by dsimp only [N] at hNy; convert hNy using 1; ring)
  convert h using 1; ring

public theorem arithProgPoly_lam_pow_bounds {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (hda : d ≤ a) (hcase : (m + 1) * d ≤ 2 * a ∨ (d = 1 ∧ m = 2 * a))
    (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    (1 + (m : ℝ) * (d / (a : ℝ))) ^ ((p : ℝ) / m) < lam ^ p ∧
      (a : ℝ) * lam ^ p < a + p * d := by
  have ha := hd.trans_le hda
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t : ℝ := d / a
  have ht : 0 < t := div_pos hd' ha'
  have ht₁ : t ≤ 1 := (div_le_one ha').2 (by exact_mod_cast hda)
  have hat : (a : ℝ) * t = d := by dsimp only [t]; field_simp
  have hroot : 1 + (m : ℝ) * t < lam ^ m := by
    apply lt_of_mul_lt_mul_left ?_ ha'.le
    nlinarith only [arithProgPoly_lam_pow_gt hm hd hda lam hlam hG,
      congrArg ((m : ℝ) * ·) hat]
  have hfrac (k : ℕ) (hk : 0 < k) : (1 + (m : ℝ) * t) ^ ((k : ℝ) / m) < lam ^ k := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← rpow_nat_div hlam.le (by omega : m ≠ 0) k]
    exact Real.rpow_lt_rpow (by positivity) hroot (by positivity)
  constructor
  · exact hfrac p hp1
  · let n := m - 1
    have hn : 0 < n := by dsimp only [n]; omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcast : (n : ℝ) = (m : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega)
    let u := (n : ℝ) * t
    have hu : 0 < u := mul_pos hn' ht
    have hv : u + 2 * t = ((m : ℝ) + 1) * t := by dsimp only [u]; rw [hcast]; ring
    have hw : u + t = (m : ℝ) * t := by dsimp only [u]; rw [hcast]; ring
    have hN : 0 < (1 + u) * (lam ^ 3 + (1 - t) * lam ^ 2) -
        (1 + (u + 2 * t)) * lam - (1 + (u + t)) := by
      rcases hcase with hcut | ⟨hd₁, hma⟩
      · have hcut' : u + 2 * t ≤ 2 := by
          rw [hv]
          dsimp only [t]
          rw [← mul_div_assoc, div_le_iff₀ ha']
          exact_mod_cast hcut
        have hrat : (2 + (u + 2 * t)) / (2 + u) < lam := by
          rw [hv]
          dsimp only [u]
          rw [hcast]
          exact (one_add_mul_rpow_inv_gt hm ht).trans (by simpa using hfrac 1 (by decide))
        exact cubic_pos_weak hu ht ht₁ hcut' hrat
      · have hmt : (m : ℝ) * t = 2 := by
          rw [hma]
          push_cast
          have hd₁' : (d : ℝ) = 1 := by exact_mod_cast hd₁
          nlinarith only [hat, hd₁']
        have ht' : t = 1 / (a : ℝ) := by
          dsimp only [t]
          rw [hd₁]
          norm_num
        have hu' : u = 2 - 1 / (a : ℝ) := by
          linarith only [hw, hmt, ht']
        have hthree : (3 : ℝ) < lam ^ (2 * a) := by
          rw [← hma]
          linarith only [hroot, hmt]
        rw [ht', hu']
        convert cubic_pos_even ha hlam hthree using 1; ring
    rw [hv, hw] at hN
    -- Normalize by `a`, then factor `lam ^ n` out of the two highest powers.
    have hnorm : lam ^ (m + 2) + (1 - t) * lam ^ (m + 1) -
        (1 + ((m : ℝ) + 1) * t) * lam - (1 + (m : ℝ) * t) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left ha'.ne'
      linear_combination hG - (lam ^ (m + 1) + ((m : ℝ) + 1) * lam + m) * hat
    have hlast : lam ^ n < 1 + u := by
      rw [show m + 2 = n + 3 by dsimp only [n]; omega,
        show m + 1 = n + 2 by dsimp only [n]; omega, pow_add, pow_add] at hnorm
      have hdiff : 0 < (1 + u - lam ^ n) * (lam ^ 3 + (1 - t) * lam ^ 2) := by
        nlinarith only [hN, hnorm]
      exact sub_pos.mp (pos_of_mul_pos_left hdiff (by positivity))
    -- Interpolate between exponents `0` and `n` with weights `1 - r` and `r`.
    let r : ℝ := p / (n : ℝ)
    have hr : 0 < r := div_pos hp' hn'
    have hr₁ : r ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hpm)
    have hrn : (n : ℝ) * r = p := by dsimp only [r]; field_simp
    have hmean : lam ^ p ≤ r * lam ^ n + (1 - r) := by
      simpa only [← Real.rpow_natCast_mul hlam.le, hrn, Real.rpow_natCast,
        Real.one_rpow, mul_one] using
        Real.geom_mean_le_arith_mean2_weighted (p₁ := lam ^ n) (p₂ := 1)
          hr.le (sub_nonneg.mpr hr₁) (by positivity) zero_le_one (by ring)
    have hpow : lam ^ p < 1 + (p : ℝ) * t := calc
      _ ≤ r * lam ^ n + (1 - r) := hmean
      _ < r * (1 + u) + (1 - r) := by gcongr
      _ = _ := by dsimp only [u]; linear_combination t * hrn
    nlinarith only [mul_lt_mul_of_pos_left hpow ha', congrArg ((p : ℝ) * ·) hat]

/-- **Exact floor at a power of the auxiliary root (single exponent).** Let $m \ge 2$, let $a$,
$d$ be positive integers, and let $p$ be an integer with $1 \le p \le m - 1$ and
$p(m - p)d^2 < 2a$. If $\lambda > 0$ is a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$, then
$\lfloor a \lambda^p \rfloor = a + pd - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 5
(`integers-2026-A92-prop-5`). -/
public theorem arithProgPoly_floor_lam_pow_eq {m a d : ℕ} (hm : 2 ≤ m) (ha : 0 < a)
    (hd : 0 < d) (p : ℕ) (hp1 : 1 ≤ p) (hpm : p ≤ m - 1) (had : p * (m - p) * d ^ 2 < 2 * a)
    (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) :
    ⌊(a : ℝ) * lam ^ p⌋ = (a : ℤ) + p * d - 1 := by
  have hpm₀ : p ≤ m := by omega
  have hmp : 1 ≤ m - p := by omega
  have hprod : m - 1 ≤ p * (m - p) := by
    have hp_sub : p - 1 + 1 = p := by omega
    have hmp_sub : m - p - 1 + 1 = m - p := by omega
    have hm_sub : m - 1 + 1 = m := by omega
    have hsplit : p + (m - p) = m := by omega
    have hnonneg : 0 ≤ (p - 1) * (m - p - 1) := Nat.zero_le _
    nlinarith only [hp_sub, hmp_sub, hm_sub, hsplit, hnonneg]
  have hbase : (m - 1) * d ^ 2 < 2 * a :=
    (Nat.mul_le_mul_right (d ^ 2) hprod).trans_lt had
  have hcase := cutoff_or_even hm hd hbase
  have hda : d ≤ a := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m + 1 by omega)
    omega
  obtain ⟨hfrac, hupper⟩ := arithProgPoly_lam_pow_bounds hm hd hda hcase lam hlam hG p hp1 hpm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm' : (p : ℝ) < m := by exact_mod_cast (show p < m by omega)
  let t : ℝ := d / a
  have hlower : (a : ℝ) + p * d - 1 < a * lam ^ p := by
    have hquad : (p : ℝ) * ((m : ℝ) - p) * (d : ℝ) ^ 2 < 2 * a := by
      have h : (p : ℝ) * ((m - p : ℕ) : ℝ) * (d : ℝ) ^ 2 < 2 * a := by
        exact_mod_cast had
      simpa only [Nat.cast_sub hpm₀] using h
    have hr : (p : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hpm'.le
    have h := second_order_lower (show 0 ≤ (p : ℝ) / m by positivity) hr
      (show 0 ≤ (m : ℝ) * t by positivity)
    have h₁ := mul_le_mul_of_nonneg_left h ha'.le
    have h₂ := mul_lt_mul_of_pos_left hfrac ha'
    have hform : (a : ℝ) * (1 + ((p : ℝ) / m) * ((m : ℝ) * t) -
        ((p : ℝ) / m) * (1 - (p : ℝ) / m) * ((m : ℝ) * t) ^ 2 / 2) =
        a + p * d - (p * ((m : ℝ) - p) * (d : ℝ) ^ 2) / (2 * a) := by
      dsimp only [t]
      field_simp
    rw [hform] at h₁
    have := (div_lt_one (by positivity : 0 < 2 * (a : ℝ))).2 hquad
    linarith
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

end MetaMathlibExt
