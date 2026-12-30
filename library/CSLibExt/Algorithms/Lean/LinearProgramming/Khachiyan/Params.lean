/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Khachiyan's ellipsoid method: numerical facts about the parameters

Real quantities built from the parameters of the method, and the inequalities between them that
its analysis (`Run`) uses. Write $p$ for the precision, $\rho$, $\tau$, $\sigma$ and $e$ for the
exponents of the inner radius, of the box, of the initial radius and of the relaxation, and $N$
for the number of steps. The quantities are the unit of rounding $2^{-p}$, the inner radius
$r = 2^{-\rho}$, the box $2^{\tau}$, the errors of one rounded step and the loss of radius per
step. Each inequality holds for all $m$ and $\beta$ and every $d \ge 2$, and reduces to a
comparison of powers of two.

The finite-precision method of Grötschel, Lovász and Schrijver chooses its number of steps and
its precision in the same way, as explicit functions of the dimension and of the radii.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, (3.2.2)–(3.2.4), p. 87)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

/-- **Unit of rounding.** The real number $2^{-p}$, where $p$ is the precision at $(d, m, \beta)$.
-/
noncomputable def epsR (d m β : ℕ) : ℝ := ((2 : ℝ) ^ precision d m β)⁻¹

/-- **Inner radius.** The real number $r = 2^{-\rho}$, where $\rho$ is the exponent of the inner
radius at $(d, m, \beta)$. -/
noncomputable def radR (d m β : ℕ) : ℝ := ((2 : ℝ) ^ radiusExp d m β)⁻¹

/-- **Box.** The real number $2^{\tau}$, where $\tau$ is the exponent of the box at $(d, m, \beta)$.
-/
noncomputable def boxR (d m β : ℕ) : ℝ := (2 : ℝ) ^ boxExp d m β

/-- **Error of the rounded cut direction.** The real number
$\delta_b = 2^{-p}\bigl(1 + 2 \cdot 2^{\tau} / (r/2)\bigr)$, with $2^{-p}$ the unit of rounding,
$2^{\tau}$ the box and $r$ the inner radius. -/
noncomputable def dirErr (d m β : ℕ) : ℝ := epsR d m β * (1 + 2 * boxR d m β / (radR d m β / 2))

/-- **Error of the rounded centre.** The real number $\varepsilon_c = 2^{-p} + \delta_b$, with
$2^{-p}$ the unit of rounding and $\delta_b$ the error of the rounded cut direction. -/
noncomputable def cenErr (d m β : ℕ) : ℝ := epsR d m β + dirErr d m β

/-- **Error of the rounded matrix.** The real number
$\varepsilon_m = 2^{-p} + \delta_b (2 \cdot 2^{\tau} + 1)$, with $2^{-p}$ the unit of rounding,
$\delta_b$ the error of the rounded cut direction and $2^{\tau}$ the box. -/
noncomputable def matErr (d m β : ℕ) : ℝ := epsR d m β + dirErr d m β * (2 * boxR d m β + 1)

/-- **Loss of radius per step.** The real number
$\lambda = d \varepsilon_c + d \varepsilon_m / (r/2)$, with $\varepsilon_c$ and $\varepsilon_m$ the
errors of the rounded centre and matrix and $r$ the inner radius. -/
noncomputable def lossR (d m β : ℕ) : ℝ :=
  d * cenErr d m β + d * matErr d m β / (radR d m β / 2)

/-- **Initial trace.** The real number $d \cdot 2^{2\sigma}$, the trace of the initial matrix
$2^{2\sigma} I$, where $\sigma$ is the exponent of the initial radius. -/
noncomputable def traceR (d m β : ℕ) : ℝ := d * (2 : ℝ) ^ (2 * boundExp d m β)

variable {d m β : ℕ}

/-- **The unit of rounding is positive.** $2^{-p} > 0$. -/
theorem epsR_pos : 0 < epsR d m β := by unfold epsR; positivity

/-- **The inner radius is positive.** $r > 0$. -/
theorem radR_pos : 0 < radR d m β := by unfold radR; positivity

/-- **The box has radius at least one.** $2^{\tau} \ge 1$. -/
theorem one_le_boxR : 1 ≤ boxR d m β := one_le_pow₀ (by norm_num)

/-- **The inner radius is at most one.** $r \le 1$. -/
theorem radR_le_one : radR d m β ≤ 1 := by
  unfold radR; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

-- `2^{-p} 2^k ≤ 2^{-j}` whenever `k + j ≤ p`.
private theorem inv_two_pow_mul_le {k j p : ℕ} (h : k + j ≤ p) :
    ((2 : ℝ) ^ p)⁻¹ * 2 ^ k ≤ ((2 : ℝ) ^ j)⁻¹ := by
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
  exact two_pow_le_two_pow h

private theorem epsR_mul_le {k j : ℕ} (h : k + j ≤ precision d m β) :
    epsR d m β * 2 ^ k ≤ ((2 : ℝ) ^ j)⁻¹ :=
  inv_two_pow_mul_le h

private theorem epsR_mul_le_one {k : ℕ} (h : k ≤ precision d m β) : epsR d m β * 2 ^ k ≤ 1 := by
  simpa using epsR_mul_le (j := 0) (by omega : k + 0 ≤ precision d m β)

-- `x 2^a ≤ x 2^b` for `x ≥ 0` and `a ≤ b`.
private theorem mul_two_pow_mono {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (h : a ≤ b) :
    x * 2 ^ a ≤ x * 2 ^ b :=
  mul_le_mul_of_nonneg_left (two_pow_le_two_pow h) hx

private theorem precision_eq : precision d m β =
    4 * (boxExp d m β + radiusExp d m β) + iterCount d m β + 2 * d + 20 := rfl

private theorem boxExp_eq : boxExp d m β = 2 * iterCount d m β + 2 * boundExp d m β + d + 2 := rfl

private theorem radiusExp_eq : radiusExp d m β = slackExp d m β + d + β := rfl

private theorem radR_half : radR d m β / 2 = ((2 : ℝ) ^ (radiusExp d m β + 1))⁻¹ := by
  unfold radR
  rw [pow_succ]
  field_simp

private theorem div_radR_half (x : ℝ) : x / (radR d m β / 2) = x * 2 ^ (radiusExp d m β + 1) := by
  unfold radR
  rw [pow_succ]
  field_simp

private theorem dirErr_nonneg : 0 ≤ dirErr d m β := by
  unfold dirErr epsR boxR radR
  positivity

private theorem matErr_nonneg : 0 ≤ matErr d m β := by
  unfold matErr dirErr epsR boxR radR
  positivity

private theorem dirErr_le :
    dirErr d m β ≤ epsR d m β * 2 ^ (boxExp d m β + radiusExp d m β + 3) := by
  unfold dirErr
  refine mul_le_mul_of_nonneg_left ?_ epsR_pos.le
  have e : 2 * boxR d m β / (radR d m β / 2) = 2 ^ (boxExp d m β + radiusExp d m β + 2) := by
    rw [div_radR_half, boxR, pow_add, pow_add, pow_succ, pow_add]
    ring
  rw [e, pow_succ _ (boxExp d m β + radiusExp d m β + 2)]
  have : (1 : ℝ) ≤ 2 ^ (boxExp d m β + radiusExp d m β + 2) := one_le_pow₀ (by norm_num)
  linarith

private theorem cenErr_le :
    cenErr d m β ≤ epsR d m β * 2 ^ (boxExp d m β + radiusExp d m β + 4) := by
  unfold cenErr
  have h := dirErr_le (d := d) (m := m) (β := β)
  have hε := epsR_pos (d := d) (m := m) (β := β)
  have h1 : (1 : ℝ) ≤ 2 ^ (boxExp d m β + radiusExp d m β + 3) := one_le_pow₀ (by norm_num)
  rw [pow_succ _ (boxExp d m β + radiusExp d m β + 3)]
  nlinarith

private theorem matErr_le :
    matErr d m β ≤ epsR d m β * 2 ^ (2 * boxExp d m β + radiusExp d m β + 6) := by
  unfold matErr
  have hε := epsR_pos (d := d) (m := m) (β := β)
  have hM : 2 * boxR d m β + 1 ≤ 2 ^ (boxExp d m β + 2) := by
    have := one_le_boxR (d := d) (m := m) (β := β)
    rw [boxR] at this ⊢
    rw [pow_add]
    linarith
  have h2 : dirErr d m β * (2 * boxR d m β + 1) ≤
      epsR d m β * 2 ^ (2 * boxExp d m β + radiusExp d m β + 5) := by
    calc dirErr d m β * (2 * boxR d m β + 1)
        ≤ epsR d m β * 2 ^ (boxExp d m β + radiusExp d m β + 3) * 2 ^ (boxExp d m β + 2) :=
          mul_le_mul dirErr_le hM (by linarith [one_le_boxR (d := d) (m := m) (β := β)])
            (by positivity)
      _ = epsR d m β * 2 ^ (2 * boxExp d m β + radiusExp d m β + 5) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          ring
  have h1 : (1 : ℝ) ≤ 2 ^ (2 * boxExp d m β + radiusExp d m β + 5) := one_le_pow₀ (by norm_num)
  rw [pow_succ _ (2 * boxExp d m β + radiusExp d m β + 5)]
  nlinarith

-- `d · matErr ≤ 2^{-p} 2^{d + 2τ + ρ + 6}`.
private theorem d_mul_matErr_le :
    (d : ℝ) * matErr d m β ≤ epsR d m β * 2 ^ (d + (2 * boxExp d m β + radiusExp d m β + 6)) := by
  calc (d : ℝ) * matErr d m β
      ≤ 2 ^ d * (epsR d m β * 2 ^ (2 * boxExp d m β + radiusExp d m β + 6)) :=
        mul_le_mul (natCast_le_two_pow d) matErr_le matErr_nonneg (by positivity)
    _ = epsR d m β * 2 ^ (d + (2 * boxExp d m β + radiusExp d m β + 6)) := by
        rw [pow_add]
        ring

/-- **Rounding is finer than the inner radius.** For $d \ge 2$, $2 \cdot 2^{-p} \le r/2$. -/
theorem two_epsR_le (hd : 2 ≤ d) : 2 * epsR d m β ≤ radR d m β / 2 := by
  have h := epsR_mul_le (d := d) (m := m) (β := β) (k := 2) (j := radiusExp d m β + 1)
    (by rw [precision_eq]; omega)
  calc 2 * epsR d m β ≤ epsR d m β * 2 ^ 2 := by nlinarith [epsR_pos (d := d) (m := m) (β := β)]
    _ ≤ ((2 : ℝ) ^ (radiusExp d m β + 1))⁻¹ := h
    _ = radR d m β / 2 := radR_half.symm

/-- **The error of the cut direction is at most one.** For $d \ge 2$, $\delta_b \le 1$. -/
theorem dirErr_le_one (hd : 2 ≤ d) : dirErr d m β ≤ 1 :=
  dirErr_le.trans (epsR_mul_le_one (by rw [precision_eq]; omega))

/-- **The error of the centre is at most one.** For $d \ge 2$, $\varepsilon_c \le 1$. -/
theorem cenErr_le_one (hd : 2 ≤ d) : cenErr d m β ≤ 1 :=
  cenErr_le.trans (epsR_mul_le_one (by rw [precision_eq]; omega))

/-- **The error of the matrix is small.** For $d \ge 2$, $d \varepsilon_m \le 1$. -/
theorem d_mul_matErr_le_one (hd : 2 ≤ d) : (d : ℝ) * matErr d m β ≤ 1 :=
  d_mul_matErr_le.trans (epsR_mul_le_one (by rw [precision_eq]; omega))

/-- **Total loss of radius.** For $d \ge 2$, $N \lambda \le r/2$: over all $N$ steps, the radius of
the ball followed by the analysis drops by at most half the inner radius. -/
theorem iterCount_mul_lossR_le (hd : 2 ≤ d) :
    (iterCount d m β : ℝ) * lossR d m β ≤ radR d m β / 2 := by
  set k := d + 2 * boxExp d m β + 2 * radiusExp d m β + 7 with hk
  have hε := epsR_pos (d := d) (m := m) (β := β)
  -- the two terms of `lossR` are each at most `2^{-p} 2^k`
  have h1 : (d : ℝ) * cenErr d m β ≤ epsR d m β * 2 ^ k := by
    calc (d : ℝ) * cenErr d m β
        ≤ 2 ^ d * (epsR d m β * 2 ^ (boxExp d m β + radiusExp d m β + 4)) :=
          mul_le_mul (natCast_le_two_pow d) cenErr_le
            (by unfold cenErr; linarith [dirErr_nonneg (d := d) (m := m) (β := β)])
            (by positivity)
      _ = epsR d m β * 2 ^ (d + (boxExp d m β + radiusExp d m β + 4)) := by
          rw [pow_add]
          ring
      _ ≤ epsR d m β * 2 ^ k := mul_two_pow_mono hε.le (by omega)
  have h2 : (d : ℝ) * matErr d m β / (radR d m β / 2) ≤ epsR d m β * 2 ^ k := by
    rw [div_radR_half]
    calc (d : ℝ) * matErr d m β * 2 ^ (radiusExp d m β + 1)
        ≤ epsR d m β * 2 ^ (d + (2 * boxExp d m β + radiusExp d m β + 6)) *
            2 ^ (radiusExp d m β + 1) :=
          mul_le_mul_of_nonneg_right d_mul_matErr_le (by positivity)
      _ = epsR d m β * 2 ^ k := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
  have hloss : lossR d m β ≤ epsR d m β * 2 ^ (k + 1) := by
    unfold lossR
    rw [pow_succ]
    linarith
  have hloss0 : 0 ≤ lossR d m β := by
    unfold lossR
    have := matErr_nonneg (d := d) (m := m) (β := β)
    have := radR_pos (d := d) (m := m) (β := β)
    have : 0 ≤ cenErr d m β := by unfold cenErr; linarith [dirErr_nonneg (d := d) (m := m) (β := β)]
    positivity
  calc (iterCount d m β : ℝ) * lossR d m β
      ≤ 2 ^ iterCount d m β * (epsR d m β * 2 ^ (k + 1)) :=
        mul_le_mul (natCast_le_two_pow _) hloss hloss0 (by positivity)
    _ = epsR d m β * 2 ^ (iterCount d m β + (k + 1)) := by
        rw [pow_add]
        ring
    _ ≤ ((2 : ℝ) ^ (radiusExp d m β + 1))⁻¹ := epsR_mul_le (by rw [precision_eq]; omega)
    _ = radR d m β / 2 := radR_half.symm

/-- **Growth of the determinant from rounding.** For $d \ge 2$,
$\bigl(1 + d \varepsilon_m / (r/2)^2\bigr)^d \le e^{1/(2(d+1))}$. -/
theorem detFactor_le (hd : 2 ≤ d) :
    (1 + d * matErr d m β / (radR d m β / 2) ^ 2) ^ d ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) := by
  set x := (d : ℝ) * matErr d m β / (radR d m β / 2) ^ 2 with hx
  have hε := epsR_pos (d := d) (m := m) (β := β)
  have hx0 : 0 ≤ x := by
    have := matErr_nonneg (d := d) (m := m) (β := β)
    have := radR_pos (d := d) (m := m) (β := β)
    positivity
  -- `x ≤ 2^{-p} 2^{d + 2τ + 3ρ + 8}`
  have hxle : x ≤ epsR d m β * 2 ^ (d + 2 * boxExp d m β + 3 * radiusExp d m β + 8) := by
    have e : x = (d : ℝ) * matErr d m β * 2 ^ (2 * radiusExp d m β + 2) := by
      rw [hx, radR, pow_add, pow_mul']
      field_simp
    rw [e]
    calc (d : ℝ) * matErr d m β * 2 ^ (2 * radiusExp d m β + 2)
        ≤ epsR d m β * 2 ^ (d + (2 * boxExp d m β + radiusExp d m β + 6)) *
            2 ^ (2 * radiusExp d m β + 2) :=
          mul_le_mul_of_nonneg_right d_mul_matErr_le (by positivity)
      _ = _ := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
  -- `d x ≤ 2^{-(d+1)} ≤ 1 / (2 (d + 1))`
  have hdx : (d : ℝ) * x ≤ 1 / (2 * ((d : ℝ) + 1)) := by
    have h1 : (d : ℝ) * x ≤ epsR d m β * 2 ^ (2 * d + 2 * boxExp d m β + 3 * radiusExp d m β + 8) :=
      calc (d : ℝ) * x
          ≤ 2 ^ d * (epsR d m β * 2 ^ (d + 2 * boxExp d m β + 3 * radiusExp d m β + 8)) :=
            mul_le_mul (natCast_le_two_pow d) hxle hx0 (by positivity)
        _ = _ := by
            rw [mul_left_comm, ← pow_add]
            congr 2
            omega
    have h2 := epsR_mul_le (d := d) (m := m) (β := β)
      (k := 2 * d + 2 * boxExp d m β + 3 * radiusExp d m β + 8) (j := d + 1)
      (by rw [precision_eq, boxExp_eq]; omega)
    have h3 : 2 * ((d : ℝ) + 1) ≤ 2 ^ (d + 1) := by
      have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      rw [pow_succ]
      have : ((d + 1 : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    calc (d : ℝ) * x ≤ ((2 : ℝ) ^ (d + 1))⁻¹ := h1.trans h2
      _ ≤ 1 / (2 * ((d : ℝ) + 1)) := by
          rw [one_div]
          exact inv_anti₀ (by positivity) h3
  calc (1 + x) ^ d ≤ Real.exp x ^ d := by
        gcongr
        linarith [Real.add_one_le_exp x]
    _ = Real.exp (d * x) := (Real.exp_nat_mul x d).symm
    _ ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) := Real.exp_le_exp.2 hdx

/-- **The determinant cannot stay large.** For $d \ge 2$,
$e^{-N/(2(d+1))} \bigl(2^{2\sigma}\bigr)^d < (r/2)^{2d}$. -/
theorem final_lt (hd : 2 ≤ d) :
    Real.exp (-(iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) *
        ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d < (radR d m β / 2) ^ (2 * d) := by
  set X := 2 * d * (boundExp d m β + radiusExp d m β + 1) with hX
  have hX0 : X ≠ 0 := by
    rw [hX]
    exact Nat.mul_ne_zero (by omega) (by omega)
  -- `2 (d + 1) X ≤ N`, since `d + 1 ≤ 2 d`
  have hNX : 2 * (d + 1) * X ≤ iterCount d m β := by
    rw [hX, iterCount]
    have : d + 1 ≤ 2 * d := by omega
    calc 2 * (d + 1) * (2 * d * (boundExp d m β + radiusExp d m β + 1))
        = 4 * d * (boundExp d m β + radiusExp d m β + 1) * (d + 1) := by ring
      _ ≤ 4 * d * (boundExp d m β + radiusExp d m β + 1) * (2 * d) := by gcongr
      _ = 8 * d * d * (boundExp d m β + radiusExp d m β + 1) := by ring
  have hy : (X : ℝ) ≤ (iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((2 * (d + 1) * X : ℕ) : ℝ) ≤ (iterCount d m β : ℝ) := by exact_mod_cast hNX
    push_cast at this
    linarith
  have h2X : (2 : ℝ) ^ X < Real.exp ((iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
      norm_num at this
      exact this
    calc (2 : ℝ) ^ X < Real.exp 1 ^ X := pow_lt_pow_left₀ he (by norm_num) hX0
      _ = Real.exp X := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.2 hy
  set k := (radiusExp d m β + 1) * (2 * d) with hk
  have hpow : ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d * 2 ^ k = 2 ^ X := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [hk, hX]
    ring
  have hrhs : (radR d m β / 2) ^ (2 * d) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [radR_half, inv_pow, ← pow_mul]
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  rw [hrhs]
  calc Real.exp (-(iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) *
        ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d
      = Real.exp (-(iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) * 2 ^ X * ((2 : ℝ) ^ k)⁻¹ := by
        rw [← hpow]
        field_simp
    _ < Real.exp (-(iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) *
          Real.exp ((iterCount d m β : ℝ) / (2 * ((d : ℝ) + 1))) * ((2 : ℝ) ^ k)⁻¹ := by
        gcongr
    _ = ((2 : ℝ) ^ k)⁻¹ := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]

-- `traceR + 1 ≤ 2^{2σ + d + 1}`.
private theorem traceR_add_one_le :
    traceR d m β + 1 ≤ (2 : ℝ) ^ (2 * boundExp d m β + d + 1) := by
  unfold traceR
  have h1 : (d : ℝ) * 2 ^ (2 * boundExp d m β) ≤ 2 ^ (2 * boundExp d m β + d) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (natCast_le_two_pow d) (by positivity)
  have h2 : (1 : ℝ) ≤ 2 ^ (2 * boundExp d m β + d) := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

/-- **The trace stays in the box.** $2^N \bigl(d \cdot 2^{2\sigma} + 1\bigr) \le 2^{\tau}$. -/
theorem trace_le_boxR :
    (2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) ≤ boxR d m β := by
  calc (2 : ℝ) ^ iterCount d m β * (traceR d m β + 1)
      ≤ 2 ^ iterCount d m β * 2 ^ (2 * boundExp d m β + d + 1) :=
        mul_le_mul_of_nonneg_left traceR_add_one_le (by positivity)
    _ = 2 ^ (iterCount d m β + (2 * boundExp d m β + d + 1)) := (pow_add _ _ _).symm
    _ ≤ boxR d m β := two_pow_le_two_pow (by rw [boxExp_eq]; omega)

/-- **The centre stays in the box.** For $d \ge 2$,
$N \bigl(2^N (d \cdot 2^{2\sigma} + 1) + 1\bigr) \le 2^{\tau}$. -/
theorem center_le_boxR (hd : 2 ≤ d) :
    (iterCount d m β : ℝ) * ((2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) + 1) ≤ boxR d m β := by
  have h1 : (2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) + 1 ≤
      2 ^ (iterCount d m β + 2 * boundExp d m β + d + 2) := by
    have h := mul_le_mul_of_nonneg_left (traceR_add_one_le (d := d) (m := m) (β := β))
      (by positivity : (0 : ℝ) ≤ 2 ^ iterCount d m β)
    rw [← pow_add] at h
    have h2 : (1 : ℝ) ≤ 2 ^ (iterCount d m β + (2 * boundExp d m β + d + 1)) :=
      one_le_pow₀ (by norm_num)
    have e : iterCount d m β + 2 * boundExp d m β + d + 2 =
        iterCount d m β + (2 * boundExp d m β + d + 1) + 1 := by omega
    rw [e, pow_succ]
    linarith
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) + 1 := by
    unfold traceR
    positivity
  calc (iterCount d m β : ℝ) * ((2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) + 1)
      ≤ 2 ^ iterCount d m β * 2 ^ (iterCount d m β + 2 * boundExp d m β + d + 2) :=
        mul_le_mul (natCast_le_two_pow _) h1 h0 (by positivity)
    _ = boxR d m β := by
        rw [← pow_add, boxR, boxExp_eq]
        congr 1
        omega

/-- **The inner ball fits in the relaxation.** $r \cdot d \cdot 2^{\beta} \le 2^{-e}$. -/
theorem radR_mul_le :
    radR d m β * (d * (2 : ℝ) ^ β) ≤ ((2 : ℝ) ^ slackExp d m β)⁻¹ := by
  unfold radR
  calc ((2 : ℝ) ^ radiusExp d m β)⁻¹ * (d * (2 : ℝ) ^ β)
      ≤ ((2 : ℝ) ^ radiusExp d m β)⁻¹ * (2 ^ d * 2 ^ β) := by
        gcongr
        exact natCast_le_two_pow d
    _ = ((2 : ℝ) ^ radiusExp d m β)⁻¹ * 2 ^ (d + β) := by rw [pow_add]
    _ ≤ ((2 : ℝ) ^ slackExp d m β)⁻¹ := inv_two_pow_mul_le (by rw [radiusExp_eq]; omega)

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
