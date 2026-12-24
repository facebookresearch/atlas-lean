/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareSplittingConvolution
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.Squarefree

/-!
# The square-splitting convolution in squarefree and square-root coordinates

Every positive integer is `u * v ^ 2` for exactly one squarefree `u` and one `v ≥ 1`, and these
are its squarefree part and its square-root part. Hence the square-splitting divisors of
`u * v ^ 2` are the products `u₁ * v₁ ^ 2` of a divisor of `u` and the square of a divisor of
`v`, each obtained once, and the square-splitting convolution becomes the Dirichlet convolution
in each of the two coordinates.

## Main results

* `MetaMathlibExt.squareSplitConv_bivariate_iso`: the convolution formula in the coordinates
  `(u, v)`, and that an arithmetic function is determined by, and can take, any values on the
  numbers `u * v ^ 2`.

## Implementation notes

For `n ≠ 0` the square-root part of `n` is `Nat.floorRoot 2 n`, whose factorization halves the
exponents of `n` (`Nat.factorization_floorRoot`). For squarefree `u` the halved exponents of
`u * v ^ 2` are those of `v`, and cancelling `v ^ 2` in `u(n) v(n) ^ 2 = n` then identifies the
squarefree part.
-/

namespace MetaMathlibExt

namespace squareSplitConv_bivariate_iso

-- The squarefree and square-root parts of `u * v ^ 2` are `u` and `v`.
private theorem squareSplit_coords {u v : ℕ} (hu : Squarefree u) (hv : v ≠ 0) :
    squareSplitU (u * v ^ 2) = u ∧ squareSplitV (u * v ^ 2) = v := by
  have hn : u * v ^ 2 ≠ 0 := mul_ne_zero hu.ne_zero (pow_ne_zero 2 hv)
  have hroot : Nat.floorRoot 2 (u * v ^ 2) = v := by
    apply Nat.eq_of_factorization_eq (Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩) hv
    intro p
    rw [Nat.factorization_floorRoot, Finsupp.floorDiv_apply, Nat.factorization_mul hu.ne_zero
      (pow_ne_zero 2 hv), Nat.factorization_pow]
    change (u.factorization p + 2 * v.factorization p) / 2 = v.factorization p
    have := hu.natFactorization_le_one p
    omega
  have hV : squareSplitV (u * v ^ 2) = v := by
    simpa [Nat.floorRoot, hn, squareSplitV] using hroot
  have huv := squareSplitU_mul_squareSplitV_sq hn
  rw [hV] at huv
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero 2 hv)) huv, hV⟩

end squareSplitConv_bivariate_iso

open squareSplitConv_bivariate_iso

/-- **Square-splitting convolution as a bivariate Dirichlet convolution.** Let $\star$ be the
square-splitting convolution. For all complex arithmetic functions $f$ and $g$, every squarefree
natural number $u$ and every natural number $v \ge 1$,
$$(f \star g)(u v^2) = \sum_{u_1 \mid u} \sum_{v_1 \mid v} f(u_1 v_1^2)\, g((u/u_1)(v/v_1)^2).$$
Moreover, for every function $F : \mathbb{N} \times \mathbb{N} \to \mathbb{C}$ there is exactly
one complex arithmetic function $f$ with $f(u v^2) = F(u, v)$ for every squarefree $u$ and every
$v \ge 1$.

Thus $f \mapsto \big((u, v) \mapsto f(u v^2)\big)$ is a bijection from complex arithmetic functions
onto functions on $\{(u, v) : u \text{ squarefree},\ v \ge 1\}$, and it turns $\star$ into the
bivariate Dirichlet convolution
$(\Phi \odot \Psi)(u, v) = \sum_{u_1 \mid u} \sum_{v_1 \mid v} \Phi(u_1, v_1)\, \Psi(u/u_1, v/v_1)$.

Source: Champak Talukdar and Helen K. Saikia, *A Square-Splitting
A-Convolution of Narkiewicz Type*, INTEGERS 26 (2026), Article A56, Theorem 2
(`integers-2026-A56-thm-2`). -/
public theorem squareSplitConv_bivariate_iso :
    (∀ (f g : ArithmeticFunction ℂ) (u v : ℕ), Squarefree u → 0 < v →
      squareSplitConv f g (u * v ^ 2) =
        ∑ u₁ ∈ u.divisors, ∑ v₁ ∈ v.divisors,
          f (u₁ * v₁ ^ 2) * g ((u / u₁) * (v / v₁) ^ 2)) ∧
    ∀ F : ℕ → ℕ → ℂ, ∃! f : ArithmeticFunction ℂ,
      ∀ u v, Squarefree u → 0 < v → f (u * v ^ 2) = F u v := by
  refine ⟨fun f g u v hu hv => ?_, fun F => ?_⟩
  · obtain ⟨hU, hV⟩ := squareSplit_coords hu hv.ne'
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2 ^ 2) ↑(u.divisors ×ˢ v.divisors) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
      have h₁ := squareSplit_coords (hu.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
        (Nat.pos_of_mem_divisors hb).ne'
      have h₂ := squareSplit_coords (hu.squarefree_of_dvd (Nat.dvd_of_mem_divisors hc))
        (Nat.pos_of_mem_divisors hd).ne'
      change a * b ^ 2 = c * d ^ 2 at h
      rw [h] at h₁
      exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
    rw [squareSplitConv_apply _ _ (mul_ne_zero hu.ne_zero (pow_ne_zero 2 hv.ne')),
      squareSplitDivisors, hU, hV, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hb' := Nat.dvd_of_mem_divisors hb
    rw [Nat.div_pow hb', Nat.div_mul_div_comm (Nat.dvd_of_mem_divisors ha)
      (pow_dvd_pow_of_dvd hb' 2)]
  · refine ⟨⟨fun n => if n = 0 then 0 else F (squareSplitU n) (squareSplitV n), by simp⟩,
      fun u v hu hv => ?_, fun f hf => ?_⟩
    · obtain ⟨hU, hV⟩ := squareSplit_coords hu hv.ne'
      have hn : u * v ^ 2 ≠ 0 := mul_ne_zero hu.ne_zero (pow_ne_zero 2 hv.ne')
      change (if u * v ^ 2 = 0 then 0 else F (squareSplitU (u * v ^ 2))
        (squareSplitV (u * v ^ 2))) = F u v
      simp only [hn, ↓reduceIte, hU, hV]
    · ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      obtain ⟨a, b, -, hb, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
      obtain ⟨hU, hV⟩ := squareSplit_coords ha hb.ne'
      have hn : a * b ^ 2 ≠ 0 := mul_ne_zero ha.ne_zero (pow_ne_zero 2 hb.ne')
      rw [mul_comm, hf a b ha hb]
      change F a b = if a * b ^ 2 = 0 then 0 else F (squareSplitU (a * b ^ 2))
        (squareSplitV (a * b ^ 2))
      simp only [hn, ↓reduceIte, hU, hV]

end MetaMathlibExt
