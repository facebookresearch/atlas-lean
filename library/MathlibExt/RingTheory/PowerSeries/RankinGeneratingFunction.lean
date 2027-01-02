/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

/-!
# The generating function of the products `h_r(α, β) h_r(γ, δ)`

For elements `α β γ δ` of a commutative ring and `h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`
(`PowerSeries.completeHomogeneousTwo`):

* `PowerSeries.mk_completeHomogeneousTwo_mul`: the formal power series
  `∑_r h_r(α, β) h_r(γ, δ) X ^ r` times `(1 - αγX)(1 - αδX)(1 - βγX)(1 - βδX)` is
  `1 - αβγδ X ^ 2`.

This is the local identity behind Rankin's Euler product for the squared coefficients of a
primitive form. The proof compares coefficients: `h_r(α, β)` satisfies the recurrence of order two
with characteristic roots `α` and `β`, and a product of two such sequences satisfies the
recurrence of order four whose characteristic roots are the four products
(`PowerSeries.mul_linear_recurrence_four`).

## References

* [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (Démonstration 5.2,
  pp. 518–519)][deligne1974formes].
-/

@[expose] public section

set_option autoImplicit false

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- **The complete homogeneous symmetric polynomial of degree `r` in two variables**, evaluated
at `α` and `β`: for a commutative ring `R`, `r : ℕ` and `α β : R`,
`h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`, the sum running over pairs of natural numbers. -/
def completeHomogeneousTwo (r : ℕ) (α β : R) : R :=
  ∑ x ∈ Finset.antidiagonal r, α ^ x.1 * β ^ x.2

-- `h_0(α, β) = 1`.
theorem completeHomogeneousTwo_zero (α β : R) : completeHomogeneousTwo 0 α β = 1 := by
  simp [completeHomogeneousTwo]

-- `h_{r+1}(α, β) = β h_r(α, β) + α ^ (r + 1)`.
theorem completeHomogeneousTwo_succ (r : ℕ) (α β : R) :
    completeHomogeneousTwo (r + 1) α β = β * completeHomogeneousTwo r α β + α ^ (r + 1) := by
  rw [completeHomogeneousTwo, completeHomogeneousTwo, Finset.Nat.antidiagonal_succ',
    Finset.sum_cons, Finset.mul_sum]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Prod.map_fst, Prod.map_snd, Function.Embedding.refl_apply, pow_zero, mul_one, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

-- The recurrence `h_{r+2} = (α + β) h_{r+1} - αβ h_r`.
theorem completeHomogeneousTwo_add_two (r : ℕ) (α β : R) :
    completeHomogeneousTwo (r + 2) α β =
      (α + β) * completeHomogeneousTwo (r + 1) α β - α * β * completeHomogeneousTwo r α β := by
  rw [completeHomogeneousTwo_succ (r + 1), completeHomogeneousTwo_succ r]
  ring

-- The product of two sequences satisfying linear recurrences of order two satisfies the
-- recurrence of order four whose characteristic roots are the products of theirs.
theorem mul_linear_recurrence_four (u v : ℕ → R) (p q p' q' : R)
    (hu : ∀ n, u (n + 2) = p * u (n + 1) - q * u n)
    (hv : ∀ n, v (n + 2) = p' * v (n + 1) - q' * v n) (n : ℕ) :
    u (n + 4) * v (n + 4) - p * p' * (u (n + 3) * v (n + 3)) +
        (p ^ 2 * q' + q * p' ^ 2 - 2 * q * q') * (u (n + 2) * v (n + 2)) -
        p * p' * q * q' * (u (n + 1) * v (n + 1)) + q ^ 2 * q' ^ 2 * (u n * v n) = 0 := by
  have u4 : u (n + 4) = p * u (n + 3) - q * u (n + 2) := hu (n + 2)
  have u3 : u (n + 3) = p * u (n + 2) - q * u (n + 1) := hu (n + 1)
  have v4 : v (n + 4) = p' * v (n + 3) - q' * v (n + 2) := hv (n + 2)
  have v3 : v (n + 3) = p' * v (n + 2) - q' * v (n + 1) := hv (n + 1)
  rw [u4, u3, hu n, v4, v3, hv n]
  ring

/-- **The generating function of `h_r(α, β) h_r(γ, δ)`.** For elements `α β γ δ` of a commutative
ring, with `h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`, the formal power series
`∑_r h_r(α, β) h_r(γ, δ) X ^ r` times `(1 - αγX)(1 - αδX)(1 - βγX)(1 - βδX)` is
`1 - αβγδ X ^ 2`.

Source: [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (Démonstration 5.2,
pp. 518–519)][deligne1974formes], where the Euler factor of Rankin's `L(s)` at `p ∤ N` is the
inverse of the four linear factors above at `α, β = λ_p, μ_p`, `γ, δ` their complex conjugates and
`X = p^{-s}`, and its expression through `∑ |a_n|² n^{-s}` is proved there, with references, using
`λ_p λ̄_p μ_p μ̄_p = p^{2k-2}`. -/
theorem mk_completeHomogeneousTwo_mul (α β γ δ : R) :
    mk (fun r => completeHomogeneousTwo r α β * completeHomogeneousTwo r γ δ) *
        ((1 - C (α * γ) * X) * (1 - C (α * δ) * X) * (1 - C (β * γ) * X) *
          (1 - C (β * δ) * X)) =
      1 - C (α * β * γ * δ) * X ^ 2 := by
  set c : ℕ → R := fun r => completeHomogeneousTwo r α β * completeHomogeneousTwo r γ δ with hc
  set e1 := (α + β) * (γ + δ)
  set e2 := (α + β) ^ 2 * (γ * δ) + α * β * (γ + δ) ^ 2 - 2 * (α * β) * (γ * δ)
  set e3 := (α + β) * (γ + δ) * (α * β) * (γ * δ)
  set e4 := (α * β) ^ 2 * (γ * δ) ^ 2
  have hD : (1 - C (α * γ) * X) * (1 - C (α * δ) * X) * (1 - C (β * γ) * X) *
      (1 - C (β * δ) * X) =
      (1 : R⟦X⟧) - C e1 * X ^ 1 + C e2 * X ^ 2 - C e3 * X ^ 3 + C e4 * X ^ 4 := by
    simp only [e1, e2, e3, e4, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hS : mk c * ((1 : R⟦X⟧) - C e1 * X ^ 1 + C e2 * X ^ 2 - C e3 * X ^ 3 + C e4 * X ^ 4) =
      mk c - C e1 * (X ^ 1 * mk c) + C e2 * (X ^ 2 * mk c) - C e3 * (X ^ 3 * mk c) +
        C e4 * (X ^ 4 * mk c) := by ring
  rw [hD, hS]
  ext r
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases r with _ | _ | _ | _ | n
  · simp [hc, completeHomogeneousTwo_zero]
  · simp [hc, completeHomogeneousTwo_succ, completeHomogeneousTwo_zero, e1]
    ring
  · simp [hc, completeHomogeneousTwo_succ, completeHomogeneousTwo_zero, e1, e2]
    ring
  · simp [hc, completeHomogeneousTwo_succ, completeHomogeneousTwo_zero, e1, e2, e3]
    ring
  · have h := mul_linear_recurrence_four (fun r => completeHomogeneousTwo r α β)
      (fun r => completeHomogeneousTwo r γ δ) (α + β) (α * β) (γ + δ) (γ * δ)
      (fun n => completeHomogeneousTwo_add_two n α β)
      (fun n => completeHomogeneousTwo_add_two n γ δ) n
    have hX : coeff (n + 1 + 1 + 1 + 1) (X ^ 2 : R⟦X⟧) = 0 := by
      rw [coeff_X_pow]
      simp
    simp only [show ¬n + 1 + 1 + 1 + 1 = 0 by omega, ite_false, show 1 ≤ n + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ n + 1 + 1 + 1 + 1 by omega, show 3 ≤ n + 1 + 1 + 1 + 1 by omega,
      show 4 ≤ n + 1 + 1 + 1 + 1 by omega, ite_true, hX, mul_zero, sub_zero, hc]
    rw [show n + 1 + 1 + 1 + 1 - 1 = n + 3 by omega, show n + 1 + 1 + 1 + 1 - 2 = n + 2 by omega,
      show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega, show n + 1 + 1 + 1 + 1 - 4 = n by omega,
      show n + 1 + 1 + 1 + 1 = n + 4 from rfl]
    simp only [e1, e2, e3, e4]
    linear_combination h

end PowerSeries
