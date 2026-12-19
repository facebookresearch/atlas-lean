/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersNorm
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MathlibExt.Combinatorics.Additive.GowersNorm MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open Finset
open scoped BigOperators

private lemma energy {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ ψ : AddChar G ℂ, ‖(Fintype.card G : ℂ)⁻¹ * dftFun f ψ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  have hp := dft_plancherel f f
  simp_rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hp
  have hr : (∑ x, ‖f x‖ ^ 2) = (Fintype.card G : ℝ)⁻¹ * ∑ ψ, ‖dftFun f ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hp
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum,
    Fintype.expect_eq_sum_div_card, hr]
  ring

/-- **The second Gowers norm detects departure from a flat Fourier spectrum.**
Let $G$ be a finite abelian group of size $N$ and $f : G \to \mathbb{C}$. Let
$E = N^{-1}\sum_x |f(x)|^2$ be the mean squared modulus of $f$, and for each additive character
$\psi$ of $G$ let its Fourier energy be $a_\psi = |N^{-1}\sum_x \psi(x) f(x)|^2$. Then
$\|f\|_{U^2}^4 - E^2/N = \sum_\psi (a_\psi - E/N)^2$, the sum running over all characters. Hence
$\|f\|_{U^2}^4 = E^2/N$ exactly when $a_\psi = E/N$ for every $\psi$. Moreover
$E^2/N \le \|f\|_{U^k}^4$ for every integer $k \ge 2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.34(b,i), pp. 168–169, which asks for the Fourier fourth-power
identity and definiteness starting at order two for real binary-cube functions. The quantitative
order-two lower bound, its exact defect and flat-spectrum equality case are proved here for
complex functions on finite abelian groups using the existing Fourier formula. -/
theorem gowers_spectral_flatness_deficit {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    let E := 𝔼 x, ‖f x‖ ^ 2
    let N := (Fintype.card G : ℝ)
    let a := fun ψ : AddChar G ℂ => ‖(Fintype.card G : ℂ)⁻¹ * dftFun f ψ‖ ^ 2
    gowersNorm 2 f ^ 4 - E ^ 2 / N = ∑ ψ, (a ψ - E / N) ^ 2 ∧
      (gowersNorm 2 f ^ 4 = E ^ 2 / N ↔ ∀ ψ, a ψ = E / N) ∧
      ∀ k : ℕ, 2 ≤ k → E ^ 2 / N ≤ gowersNorm k f ^ 4 := by
  classical
  intro E N a
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have en : (∑ ψ, a ψ) = E := energy f
  have fourth : (∑ ψ, (a ψ) ^ 2) = gowersNorm 2 f ^ 4 := by
    rw [gowersNorm_two_pow_four]; apply sum_congr rfl; intro ψ _; dsimp [a]; ring
  have dev : (∑ ψ, (a ψ - E / N) ^ 2) = gowersNorm 2 f ^ 4 - E ^ 2 / N := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, en, fourth]
    simp only [sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul]
    change _ - _ + N * _ = _
    field_simp; ring
  refine ⟨dev.symm, ?_, ?_⟩
  · rw [← sub_eq_zero, ← dev, sum_eq_zero_iff_of_nonneg fun ψ _ => sq_nonneg _]
    simp only [mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
  · intro k hk
    have lo : E ^ 2 / N ≤ gowersNorm 2 f ^ 4 := sub_nonneg.mp (dev ▸ sum_nonneg fun ψ _ =>
      sq_nonneg (a ψ - E / N))
    have mono : Monotone (fun j => gowersNorm j f) :=
      monotone_nat_of_le_succ fun j => gowersNorm_le_gowersNorm_succ j f
    exact lo.trans (pow_le_pow_left₀ (gowersNorm_nonneg 2 f) (mono hk) 4)

end MathlibExt.Complexity
