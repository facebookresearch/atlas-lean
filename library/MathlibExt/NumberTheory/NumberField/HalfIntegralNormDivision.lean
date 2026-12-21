/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norm-Euclidean division for small negative discriminants

## References

* H. Graves and N. Ramsey, [*Euclidean ideals in quadratic imaginary fields*](https://arxiv.org/pdf/0909.2593), §1, Theorem 1.1, pp. 1–2, class-number-one row.
-/

namespace QuadraticAlgebra

/-- **Norm division for the half-integral imaginary orders.** Put $\omega^2=\omega-k$ with
$1\le k\le3$. For any $x,y\in\mathbb Z[\omega]$, $y\ne0$, there is $q$ with remainder
$r=x-yq$ of strictly smaller norm. In fact $16N(r)\le (4k+3)N(y)$. The cases $k=2,3$
are the full integer rings of $\mathbb Q(\sqrt{-7})$ and $\mathbb Q(\sqrt{-11})$.

Source: H. Graves and N. Ramsey, [*Euclidean ideals in quadratic imaginary fields*](https://arxiv.org/pdf/0909.2593),
§1, Theorem 1.1, pp. 1–2, class-number-one row. The explicit bound $16N(r)\le(4k+3)N(y)$ is
derived here by rounding first the row coordinate and then the horizontal displacement. -/
public theorem halfIntegral_norm_division {k : ℤ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (x y : QuadraticAlgebra ℤ (-k) 1) (hy : y ≠ 0) :
    ∃ q, 16 * norm (x-y*q) ≤ (4*k+3) * norm y ∧ norm (x-y*q) < norm y := by
  let R := QuadraticAlgebra ℤ (-k) 1
  let K := QuadraticAlgebra ℚ ((-k : ℤ) : ℚ) ((1 : ℤ) : ℚ)
  have hK : Fact (∀ t : ℚ, t^2 ≠ ((-k : ℤ) : ℚ) + ((1 : ℤ) : ℚ)*t) := by
    constructor; intro t ht; push_cast at ht
    have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg (2*t-1)]
  let f := algebraMap R K
  have hy' : f y ≠ 0 := fun h ↦
    hy ((FaithfulSMul.algebraMap_injective R K) (h.trans (map_zero f).symm))
  let z := f x / f y
  let b := round z.im
  let v := z.im - b
  let a := round (z.re + v/2)
  let q : R := ⟨a,b⟩
  let e := z - f q
  have h₁ := abs_sub_round z.im
  have h₂ := abs_sub_round (z.re + v/2)
  have hv : v^2 ≤ (1/2 : ℚ)^2 := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  have hu : (z.re + v / 2 - a)^2 ≤ (1/2 : ℚ)^2 := sq_le_sq' (abs_le.mp h₂).1 (abs_le.mp h₂).2
  have hnorm : 16 * e.norm ≤ 4*(k : ℚ)+3 := by
    change 16 * ((z.re-a)*(z.re-a) + 1*(z.re-a)*v - ((-k : ℤ) : ℚ)*v*v) ≤ _
    push_cast
    have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (show 0 ≤ 4*(k : ℚ)-1 by linarith) (sub_nonneg.mpr hv)]
  have eqr : f (x-y*q) = f y * e := by
    simp only [map_sub, map_mul, e, z, mul_sub, mul_div_cancel₀ _ hy']
  have hh := congrArg norm eqr
  change norm (algebraMap R K (x-y*q)) = norm (f y * e) at hh
  rw [Int.norm_algebraMap_eq, map_mul,
    show norm (f y) = ((norm y : ℤ) : ℚ) from Int.norm_algebraMap_eq y] at hh
  change ((norm (x-y*q) : ℤ) : ℚ) = ((norm y : ℤ) : ℚ) * e.norm at hh
  have hpos : 0 < norm y := by
    rw [norm_def]; by_cases h : y.im = 0
    · have hn : y.re ≠ 0 := fun hr ↦ hy (by ext <;> simp_all)
      simp [h, hn]
    · nlinarith [sq_nonneg (2*y.re+y.im), sq_pos_of_ne_zero h,
        mul_nonneg (show 0 ≤ k-1 by omega) (sq_nonneg y.im)]
  have hle : 16*norm (x-y*q) ≤ (4*k+3)*norm y := by
    have hp : (0 : ℚ) ≤ ((norm y : ℤ) : ℚ) := by exact_mod_cast hpos.le
    have h := mul_le_mul_of_nonneg_right hnorm hp
    rw [mul_right_comm, mul_assoc, ← hh] at h
    exact_mod_cast h
  exact ⟨q, hle, by nlinarith [mul_nonneg (show 0 ≤ 3-k by omega) hpos.le]⟩

end QuadraticAlgebra
