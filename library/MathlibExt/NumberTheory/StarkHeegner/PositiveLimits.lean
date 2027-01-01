/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PositiveCertificate
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The positive Dirichlet factors at conductors 21 and 33

The two polynomials $U\pm\sqrt{k}V$ are twice the real quadratic factors of the cyclotomic
polynomial. Only polynomial identities and endpoint evaluations are needed to certify the values.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Polynomial Real
open scoped Topology Polynomial

private lemma certify {k : ℕ} (hk : 0 < k) (u v : ℝ[X]) (T : ℝ → ℝ)
    (hz : (∑ a ∈ Finset.range k, jacobiSym ((a : ℤ) + 1) k) = 0) (hv0 : v.eval 0 = 0)
    (h1 : u.eval 1 ^ 2 - k * v.eval 1 ^ 2 = 4)
    (hT : ∀ x : ℝ, T x * (u.eval x ^ 2 - k * v.eval x ^ 2) = 4 * (1 - x ^ k))
    (hD : ∀ x : ℝ, T x * (u.eval x * v.derivative.eval x - u.derivative.eval x * v.eval x) =
      2 * ∑ a ∈ Finset.range k, (jacobiSym ((a : ℤ) + 1) k : ℝ) * x ^ a) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) t) (𝓝[>] 1)
      (𝓝 (Complex.ofReal (2 * log ((u.eval 1 + sqrt k * v.eval 1) / 2) / sqrt k))) := by
  have hd (p : ℝ[X]) : Continuous (fun x ↦ p.eval x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
  refine positive_character_certificate hk _ _ _ _ u.hasDerivAt v.hasDerivAt
    (hd _) (hd _) hv0 h1 ?_ hz ?_
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · rw [h1]; norm_num
    · intro he
      have h := hT x
      rw [he, mul_zero] at h
      linarith [pow_lt_one₀ hx.1 hlt hk.ne']
  · intro x
    linear_combination (u.eval x ^ 2 - k * v.eval x ^ 2) / 2 * (hD x).symm +
      (u.eval x * v.derivative.eval x - u.derivative.eval x * v.eval x) / 2 * hT x

private lemma period_list (k : ℕ) (x : ℝ) :
    (∑ a ∈ Finset.range k, (jacobiSym ((a : ℤ) + 1) k : ℝ) * x ^ a) =
      ((List.ofFn (fun a : Fin k ↦ (jacobiSym ((a.val : ℤ) + 1) k, a.val))).map
        (fun z : ℤ × ℕ ↦ (z.1 : ℝ) * x ^ z.2)).sum := by
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_range]
  rfl

/-- **Positive quadratic Dirichlet limit at conductor 21.** As real $t$ decreases to one,
$L(t,\chi_{21})$ tends to $2\log((5+\sqrt{21})/2)/\sqrt{21}$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§2, (18.4))][openmaths2026classnumbersii]. -/
public theorem positive_limit_21 :
    Tendsto (fun t : ℝ ↦ LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) 21 : ℂ)) t) (𝓝[>] 1)
      (𝓝 (Complex.ofReal (2 * log ((5 + sqrt 21) / 2) / sqrt 21))) := by
  let u : ℝ[X] := 2 - X + 5 * X ^ 2 - 7 * X ^ 3 + 5 * X ^ 4 - X ^ 5 + 2 * X ^ 6
  let v : ℝ[X] := X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5
  let T (x : ℝ) := (1 - x ^ 7) * (1 + x + x ^ 2)
  have hL := certify (k := 21) (by decide) u v T (by decide +kernel)
    (by norm_num [v]) (by norm_num [u, v]) (fun x ↦ by simp [T, u, v]; ring) (fun x ↦ by
      have hc : List.ofFn (fun a : Fin 21 ↦ (jacobiSym ((a.val : ℤ) + 1) 21, a.val)) =
          [(1, 0), (-1, 1), (0, 2), (1, 3), (1, 4), (0, 5), (0, 6), (-1, 7), (0, 8), (-1, 9),
            (-1, 10), (0, 11), (-1, 12), (0, 13), (0, 14), (1, 15), (1, 16), (0, 17),
            (-1, 18), (1, 19), (0, 20)] := by decide +kernel
      rw [period_list, hc]
      norm_num [u, v, T, derivative_X_pow, derivative_mul]
      ring)
  simpa only [show u.eval 1 = 5 by norm_num [u], show v.eval 1 = 1 by norm_num [v], mul_one,
    Nat.cast_ofNat] using hL

/-- **Positive quadratic Dirichlet limit at conductor 33.** As real $t$ decreases to one,
$L(t,\chi_{33})$ tends to $2\log(23+4\sqrt{33})/\sqrt{33}$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§2, (18.4))][openmaths2026classnumbersii]. -/
public theorem positive_limit_33 :
    Tendsto (fun t : ℝ ↦ LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) 33 : ℂ)) t) (𝓝[>] 1)
      (𝓝 (Complex.ofReal (2 * log (23 + 4 * sqrt 33) / sqrt 33))) := by
  let u : ℝ[X] := 2 - X + 8 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4 + 14 * X ^ 5 + 2 * X ^ 6 +
    5 * X ^ 7 + 8 * X ^ 8 - X ^ 9 + 2 * X ^ 10
  let v : ℝ[X] := X + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 6 + X ^ 7 + X ^ 9
  let T (x : ℝ) := (1 - x ^ 11) * (1 + x + x ^ 2)
  have hL := certify (k := 33) (by decide) u v T (by decide +kernel)
    (by norm_num [v]) (by norm_num [u, v]) (fun x ↦ by simp [T, u, v]; ring) (fun x ↦ by
      have hc : List.ofFn (fun a : Fin 33 ↦ (jacobiSym ((a.val : ℤ) + 1) 33, a.val)) =
          [(1, 0), (1, 1), (0, 2), (1, 3), (-1, 4), (0, 5), (-1, 6), (1, 7), (0, 8), (-1, 9),
            (0, 10), (0, 11), (-1, 12), (-1, 13), (0, 14), (1, 15), (1, 16), (0, 17), (-1, 18),
            (-1, 19), (0, 20), (0, 21), (-1, 22), (0, 23), (1, 24), (-1, 25), (0, 26), (-1, 27),
            (1, 28), (0, 29), (1, 30), (1, 31), (0, 32)] := by decide +kernel
      rw [period_list, hc]
      norm_num [u, v, T, derivative_X_pow, derivative_mul]
      ring)
  simpa only [show u.eval 1 = 46 by norm_num [u], show v.eval 1 = 8 by norm_num [v],
    Nat.cast_ofNat, show (46 + sqrt 33 * 8) / 2 = 23 + 4 * sqrt 33 by ring] using hL

end MetaMathlibExt.StarkHeegner
