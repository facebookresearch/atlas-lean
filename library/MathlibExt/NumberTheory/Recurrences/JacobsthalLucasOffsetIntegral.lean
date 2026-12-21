/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula

/-!
# An integral representation of Jacobsthal-Lucas numbers with an offset

For all natural numbers `ℓ`, `n` and `r`, we express the Jacobsthal-Lucas numbers at indices
`ℓ * n` and `ℓ * n + r` as interval integrals on `[-1, 1]` with integer exponent `n - 1`.
The shifted sequence has the same recurrence as a companion Jacobsthal sequence, so the
companion integral applies with initial values `j_r` and `j_{r + 1}`. As in Corollary 5, the
step `ℓ` may be zero, in which case the offset formula gives `j_r` for every `n`.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15, Corollary 3 (p. 7),
  Corollary 5 and Theorem 12. <https://math.colgate.edu/~integers/z74/z74.pdf>
* Ahmet İpek, *Integral representations of the Jacobsthal and Jacobsthal-Lucas numbers*,
  Asia Mathematika 8(2) (2024), pp. 1–15, Theorems 3.2 and 4.2 (positive step).
  <https://doi.org/10.5281/zenodo.13948710>
* The proofs use `lucasV_kJacobsthal_mul_eq_integral` and `companionKJacobsthal_mul_eq_integral`
  from `MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral`.
  The Binet specialization to roots `2` and `-1` follows `jacobsthal_mul_add_eq_integral` in
  `MathlibExt.NumberTheory.Recurrences.JacobsthalOffsetIntegral`.
-/

namespace MetaMathlibExt

local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)

/-- **Integral representation of the Jacobsthal-Lucas numbers along arithmetic progressions.**
Let $J_m = U_m(1, -2)$ be the Jacobsthal numbers and $j_m = V_m(1, -2)$ the Jacobsthal-Lucas
numbers ($j_0 = 2$, $j_1 = 1$, $j_{m+2} = j_{m+1} + 2j_m$). For all natural numbers $\ell$, $n$
and $r$, in $\mathbb{R}$,
$$
j_{\ell n + r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
\bigl(9n J_\ell J_r + j_\ell j_r + 3(n+1) J_\ell j_r\,x\bigr)(j_\ell + 3J_\ell x)^{n-1}\,dx,
$$
where $(j_\ell + 3J_\ell x)^{n-1}$ is an integer power (for $n = 0$ it is the reciprocal).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 5 (`integers-2025-A74-cor-5`). -/
public theorem jacobsthalLucas_mul_add_eq_integral (ℓ n r : ℕ) :
    (lucasV (kJacobsthalParams 1) (ℓ * n + r) : ℝ) =
      1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
        (9 * n * J[1, ℓ] * J[1, r] + jL[1, ℓ] * jL[1, r] +
            3 * (n + 1) * J[1, ℓ] * jL[1, r] * x) * (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have hshift (m : ℕ) :
      companionKJacobsthal 1 (lucasV (kJacobsthalParams 1) r)
          (lucasV (kJacobsthalParams 1) (r + 1)) m =
        lucasV (kJacobsthalParams 1) (r + m) := by
    induction m using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more m ih₀ ih₁ =>
        rw [companionKJacobsthal_add_two, ih₀, ih₁, ← Nat.add_assoc r m 2, ← Nat.add_assoc r m 1]
        simp [lucasV, kJacobsthalParams, sub_eq_add_neg]
  have hbinet := (lucas_binet_formulas_of_field (kJacobsthalParams 1) (2 : ℝ) (-1)
    (by norm_num [kJacobsthalParams]) (by norm_num [kJacobsthalParams])).1 (by norm_num)
  have hcoeff : 2 * jL[1, r + 1] - jL[1, r] = 9 * J[1, r] := by
    rw [(hbinet (r + 1)).2, (hbinet r).2, (hbinet r).1, pow_succ, pow_succ]
    ring
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  rw [Nat.add_comm (ℓ * n) r, ← hshift, companionKJacobsthal_mul_eq_integral]
  simp only [Nat.cast_one, mul_one, hsqrt, hcoeff]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

/-- **Integral representation of the Jacobsthal-Lucas numbers at multiples of an index.** Let
$J_m = U_m(1, -2)$ be the Jacobsthal numbers and $j_m = V_m(1, -2)$ the Jacobsthal-Lucas numbers
($j_0 = 2$, $j_1 = 1$, $j_{m+2} = j_{m+1} + 2j_m$). For all natural numbers $\ell$ and $n$, in
$\mathbb{R}$,
$$
j_{\ell n} = \frac{1}{2^n} \int_{-1}^{1}
\bigl(j_\ell + 3(n+1) J_\ell\,x\bigr)(j_\ell + 3J_\ell x)^{n-1}\,dx,
$$
where $(j_\ell + 3J_\ell x)^{n-1}$ is an integer power (for $n = 0$ it is the reciprocal).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 3 (`integers-2025-A74-cor-3`). -/
public theorem jacobsthalLucas_mul_eq_integral (ℓ n : ℕ) :
    (lucasV (kJacobsthalParams 1) (ℓ * n) : ℝ) =
      1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
        (jL[1, ℓ] + 3 * (n + 1) * J[1, ℓ] * x) * (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  simpa only [Nat.cast_one, hsqrt, mul_comm (n + 1 : ℝ) 3] using
    lucasV_kJacobsthal_mul_eq_integral 1 ℓ n

end MetaMathlibExt
