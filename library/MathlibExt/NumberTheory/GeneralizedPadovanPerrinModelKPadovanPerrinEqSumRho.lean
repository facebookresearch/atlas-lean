/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PadovanPerrinRho
import Mathlib.Tactic.Ring

/-!
# Combinatorial formula for the `k`-Padovan–Perrin numbers

For the `(k; 1; 2)`-Padovan–Perrin recurrence `v (n + 3) = v (n + 1) + k * v n`, every solution
satisfies, for `n ≥ 3`, `v n = ρ n * (k * v 0 + v 1) + (k * v 1 + v 2) * ρ (n - 1) +
k * v 2 * ρ (n - 2)` with `ρ = padovanPerrinRho 1 k 1 2` (`kPadovanPerrin_eq_sum_rho`).
Both sides satisfy the same recurrence for `n ≥ 3` and agree at `3`, `4` and `5`.

## References

* Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
  *On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*,
  INTEGERS 24 (2024), Article A49.
-/

@[expose] public section

namespace MetaMathlibExt

variable {R : Type*}

/-- **Combinatorial formula for the $k$-Padovan–Perrin numbers.** Let $R$ be a commutative
semiring, let $k \in R$, and let $v \colon \mathbb{N} \to R$ satisfy
$v(n + 3) = v(n + 1) + k\,v(n)$ for every $n$, that is, $v$ solves the Padovan–Perrin
recurrence with $k_1 = 1$, $k_2 = k$, $p = 1$,
$s = 2$. Let $\rho(m) = \rho(m, 3)$ be the Padovan–Perrin coefficient for these parameters:
$\rho(m) = 0$ for $m < 3$, and for $m \ge 3$ it is the sum of $\binom{a+b}{a} k^b$ over all
$a, b \ge 0$ with $2a + 3b = m - 3$. Then for every $n \ge 3$,
$$v(n) = \rho(n)\,(k\,v(0) + v(1)) + (k\,v(1) + v(2))\,\rho(n - 1) + k\,v(2)\,\rho(n - 2).$$

The paper prints the middle coefficient as $k\,v(1)$; the coefficient $k\,v(1) + v(2)$ is the one
its Theorem 3 gives, and the printed form fails for $k = 2$, $(v(0), v(1), v(2)) = (0, 0, 1)$,
$n = 4$, where $v(4) = 1$ but the printed right side is $0$. The paper takes $k \ge 2$ an integer.

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Proposition 8 (`integers-2024-A49-prop-8`). -/
public theorem kPadovanPerrin_eq_sum_rho [CommSemiring R] (k : R) (v : ℕ → R)
    (hv : (padovanPerrinRecurrence 1 k 1 2).IsSolution v) (n : ℕ) (hn : 3 ≤ n) :
    v n = padovanPerrinRho 1 k 1 2 n * (k * v 0 + v 1) +
      (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 (n - 1) +
        k * v 2 * padovanPerrinRho 1 k 1 2 (n - 2) := by
  have hv3 : ∀ t, v (t + 3) = v (t + 1) + k * v t := by
    intro t
    have h := (padovanPerrinRecurrence_isSolution_iff 1 k 1 2 two_pos v).mp hv t
    rw [one_mul] at h
    exact h
  have hrho : ∀ t, padovanPerrinRho 1 k 1 2 (t + 4) =
      padovanPerrinRho 1 k 1 2 (t + 2) + k * padovanPerrinRho 1 k 1 2 (t + 1) := by
    intro t
    have h := padovanPerrinRho_add_succ 1 k 1 2 t two_pos
    rw [one_mul] at h
    exact h
  have h0 : padovanPerrinRho 1 k 1 2 0 = 0 :=
    padovanPerrinRho_of_lt 1 k 1 2 0 (by omega)
  have h1 : padovanPerrinRho 1 k 1 2 1 = 0 :=
    padovanPerrinRho_of_lt 1 k 1 2 1 (by omega)
  have h2 : padovanPerrinRho 1 k 1 2 2 = 0 :=
    padovanPerrinRho_of_lt 1 k 1 2 2 (by omega)
  have h3 : padovanPerrinRho 1 k 1 2 3 = 1 :=
    padovanPerrinRho_self 1 k 1 2 two_pos
  have h4 : padovanPerrinRho 1 k 1 2 4 = 0 := by
    have e : padovanPerrinRho 1 k 1 2 4 =
        padovanPerrinRho 1 k 1 2 2 + k * padovanPerrinRho 1 k 1 2 1 := hrho 0
    rw [e, h2, h1, mul_zero, add_zero]
  have h5 : padovanPerrinRho 1 k 1 2 5 = 1 := by
    have e : padovanPerrinRho 1 k 1 2 5 =
        padovanPerrinRho 1 k 1 2 3 + k * padovanPerrinRho 1 k 1 2 2 := hrho 1
    rw [e, h3, h2, mul_zero, add_zero]
  have v3 : v 3 = v 1 + k * v 0 := hv3 0
  have v4 : v 4 = v 2 + k * v 1 := hv3 1
  have v5 : v 5 = v 3 + k * v 2 := hv3 2
  have b3 : v 3 = padovanPerrinRho 1 k 1 2 3 * (k * v 0 + v 1) +
      (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 2 +
        k * v 2 * padovanPerrinRho 1 k 1 2 1 := by
    rw [v3, h3, h2, h1]
    ring
  have b4 : v 4 = padovanPerrinRho 1 k 1 2 4 * (k * v 0 + v 1) +
      (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 3 +
        k * v 2 * padovanPerrinRho 1 k 1 2 2 := by
    rw [v4, h4, h3, h2]
    ring
  have b5 : v 5 = padovanPerrinRho 1 k 1 2 5 * (k * v 0 + v 1) +
      (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 4 +
        k * v 2 * padovanPerrinRho 1 k 1 2 3 := by
    rw [v5, v3, h5, h4, h3]
    ring
  have key : ∀ t : ℕ,
      (v (t + 3) = padovanPerrinRho 1 k 1 2 (t + 3) * (k * v 0 + v 1) +
        (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 (t + 2) +
          k * v 2 * padovanPerrinRho 1 k 1 2 (t + 1)) ∧
      (v (t + 4) = padovanPerrinRho 1 k 1 2 (t + 4) * (k * v 0 + v 1) +
        (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 (t + 3) +
          k * v 2 * padovanPerrinRho 1 k 1 2 (t + 2)) ∧
      (v (t + 5) = padovanPerrinRho 1 k 1 2 (t + 5) * (k * v 0 + v 1) +
        (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 (t + 4) +
          k * v 2 * padovanPerrinRho 1 k 1 2 (t + 3)) := by
    intro t
    induction t with
    | zero => exact ⟨b3, b4, b5⟩
    | succ t ih =>
      obtain ⟨ih3, ih4, ih5⟩ := ih
      refine ⟨ih4, ih5, ?_⟩
      have vt : v (t + 6) = v (t + 4) + k * v (t + 3) := hv3 (t + 3)
      have rt6 : padovanPerrinRho 1 k 1 2 (t + 6) =
          padovanPerrinRho 1 k 1 2 (t + 4) + k * padovanPerrinRho 1 k 1 2 (t + 3) :=
        hrho (t + 2)
      have rt5 : padovanPerrinRho 1 k 1 2 (t + 5) =
          padovanPerrinRho 1 k 1 2 (t + 3) + k * padovanPerrinRho 1 k 1 2 (t + 2) :=
        hrho (t + 1)
      have rt4 : padovanPerrinRho 1 k 1 2 (t + 4) =
          padovanPerrinRho 1 k 1 2 (t + 2) + k * padovanPerrinRho 1 k 1 2 (t + 1) :=
        hrho t
      have goal6 : v (t + 6) = padovanPerrinRho 1 k 1 2 (t + 6) * (k * v 0 + v 1) +
          (k * v 1 + v 2) * padovanPerrinRho 1 k 1 2 (t + 5) +
            k * v 2 * padovanPerrinRho 1 k 1 2 (t + 4) := by
        rw [vt, ih4, ih3, rt6, rt5, rt4]
        ring
      exact goal6
  obtain ⟨hmain, -, -⟩ := key (n - 3)
  have e1 : (n - 3) + 3 = n := by omega
  have e2 : (n - 3) + 2 = n - 1 := by omega
  have e3 : (n - 3) + 1 = n - 2 := by omega
  rw [e1, e2, e3] at hmain
  exact hmain

end MetaMathlibExt
