/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PeriodIntegral
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certificates for the two positive quadratic special values

Two conjugate real polynomials give a logarithmic primitive for the periodic character
generating function. All finite identities are checked in the polynomial variable.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Finset Real
open scoped Topology

private lemma partial_fractions {k : ℕ} (hk : 0 < k) (U V D E : ℝ → ℝ) {x : ℝ}
    (hu : HasDerivAt U (D x) x) (hv : HasDerivAt V (E x) x)
    (h : U x ^ 2 - (k : ℝ) * V x ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ (log (U y + sqrt k * V y) - log (U y - sqrt k * V y)) / sqrt k)
      (2 * (U x * E x - D x * V x) / (U x ^ 2 - k * V x ^ 2)) x := by
  have hs : 0 < sqrt k := sqrt_pos.mpr (by exact_mod_cast hk)
  have hm : (U x + sqrt k * V x) * (U x - sqrt k * V x) = U x ^ 2 - k * V x ^ 2 := by
    linear_combination -V x ^ 2 * sq_sqrt (Nat.cast_nonneg k)
  have hn : (U x + sqrt k * V x) * (U x - sqrt k * V x) ≠ 0 := hm ▸ h
  have hplus := (hu.add (hv.const_mul (sqrt k))).log (left_ne_zero_of_mul hn)
  have hminus := (hu.sub (hv.const_mul (sqrt k))).log (right_ne_zero_of_mul hn)
  convert (hplus.sub hminus).div_const (sqrt k) using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [div_sub_div _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), ← hm, div_div]
  apply (div_eq_div_iff hn (mul_ne_zero hn hs.ne')).mpr
  ring

/-- **Logarithmic polynomial certificate for a positive quadratic character.** Let $k>0$ be an
integer. Suppose $U,V$ have continuous derivatives $D=U'$ and $E=V'$ on $\mathbb R$. Write
$F=U^2-kV^2$ and assume $F$ is nonzero on $[0,1]$, $V(0)=0$, and $F(1)=4$. If the period
polynomial $P$ of the nonprincipal Jacobi character satisfies $FP=2(1-x^k)(UV'-U'V)$, its
Dirichlet series tends at one from above to $(2/\sqrt{k})\log |(U(1)+\sqrt{k}V(1))/2|$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§2, Proposition 18.2)][openmaths2026classnumbersii]. The certificate is verified by integration. -/
public theorem positive_character_certificate {k : ℕ} (hk : 0 < k) (U V D E : ℝ → ℝ)
    (hU : ∀ x, HasDerivAt U (D x) x) (hV : ∀ x, HasDerivAt V (E x) x)
    (hD : Continuous D) (hE : Continuous E) (hV0 : V 0 = 0)
    (h1 : U 1 ^ 2 - k * V 1 ^ 2 = 4)
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x ^ 2 - k * V x ^ 2 ≠ 0)
    (hz : (∑ a ∈ range k, jacobiSym ((a : ℤ) + 1) k) = 0)
    (hP : ∀ x : ℝ, (U x ^ 2 - k * V x ^ 2) * (∑ a ∈ range k, (jacobiSym ((a : ℤ) + 1) k : ℝ) *
      x ^ a) = (1 - x ^ k) * (2 * (U x * E x - D x * V x))) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) t) (𝓝[>] 1)
      (𝓝 (Complex.ofReal (2 * log ((U 1 + sqrt k * V 1) / 2) / sqrt k))) := by
  let g (x : ℝ) := 2 * (U x * E x - D x * V x) / (U x ^ 2 - k * V x ^ 2)
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  have hv : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV x).continuousAt
  have hg : ContinuousOn g (Set.Icc 0 1) := by dsimp [g]; fun_prop (disch := assumption)
  have hper (n : ℕ) : jacobiSym ((n + k : ℕ) : ℤ) k = jacobiSym (n : ℤ) k := by
    apply jacobiSym.mod_left'
    simp
  have hw (n : ℕ) : ‖(jacobiSym (n : ℤ) k : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (n : ℤ) k with e | e | e <;> norm_num [e]
  have hlim := period_dirichlet_limit hk (fun n : ℕ ↦ jacobiSym (n : ℤ) k) hper hw
    (by simpa only [Nat.cast_add_one] using hz) hg (fun x hx ↦ by
      dsimp only [g]
      simp only [Nat.cast_add_one]
      rw [← mul_div_assoc, div_eq_iff (hF x hx), ← hP, mul_comm])
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x hx ↦ partial_fractions hk U V D E (hU x) (hV x) (hF x (by simpa using hx)))
    (by simpa only [Set.uIcc_of_le zero_le_one] using hg :
      ContinuousOn g (Set.uIcc 0 1)).intervalIntegrable
  have hp : (U 1 + sqrt k * V 1) * (U 1 - sqrt k * V 1) = 4 := by
    linear_combination h1 - V 1 ^ 2 * sq_sqrt (Nat.cast_nonneg k)
  have hn : (U 1 + sqrt k * V 1) * (U 1 - sqrt k * V 1) ≠ 0 := by rw [hp]; norm_num
  have hl := congrArg log hp
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hl
  convert hlim using 3
  rw [show (∫ x in (0 : ℝ)..1, g x) = _ from hi, hV0, Real.log_div (left_ne_zero_of_mul hn)
    (by norm_num)]
  simp only [mul_zero, add_zero, sub_zero, sub_self, zero_div]
  linear_combination hl / sqrt k

end MetaMathlibExt.StarkHeegner
