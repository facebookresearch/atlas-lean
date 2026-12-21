/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Linarith

/-!
# The unconjugated moment of short character sums

Unlike the mean squared modulus, the moment formed by ordinary complex squaring has
zero diagonal and a Jacobi-sum factor on every off-diagonal term.

## References

* N. Elkies, Harvard Math 229 (Spring 2021), *Incomplete character sums I*, Lemma 2,
  (8), pp. 5–6; p. 10, <https://people.math.harvard.edu/~elkies/M229.20/short.pdf>.
-/

namespace DirichletCharacter

open Finset

private lemma noj {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ^ 2 ≠ 1) :
    ‖jacobiSum χ χ‖ = Real.sqrt p := by
  have hc : χ ≠ 1 := fun he ↦ hχ (by rw [he,one_pow])
  have ht := jacobiSum_mul_jacobiSum_inv (F' := ℂ) (F := ZMod p)
    (by simp [ZMod.ringChar_zmod_n, Ne.symm (Fact.out : p.Prime).ne_zero]) hc hc
    (by simpa [sq] using hχ)
  have hj : star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    simp only [jacobiSum, star_sum, star_mul', MulChar.star_apply']
  rw [← hj, RCLike.star_def, Complex.mul_conj', ZMod.card] at ht
  have ht' : ‖jacobiSum χ χ‖^2 = (p : ℝ) := by exact_mod_cast ht
  rw [← ht', Real.sqrt_sq (norm_nonneg _)]

private lemma pairSum {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ^ 2 ≠ 1)
    (a b : ZMod p) : ∑ x : ZMod p, χ (x+a) * χ (x+b) =
    if a = b then 0 else χ ((a-b)*(b-a)) * jacobiSum χ χ := by
  classical
  by_cases h : a = b
  · subst b; simp only [ite_true]
    simp_rw [← MulChar.mul_apply]
    have hs := Equiv.sum_comp (Equiv.addRight a) (fun z ↦ (χ*χ) z)
    simp only [Equiv.coe_addRight] at hs
    rw [hs, MulChar.sum_eq_zero_of_ne_one (by simpa [sq] using hχ)]
  · rw [ite_eq_right h]; let d := a-b
    let e := (Equiv.mulLeft₀ d (sub_ne_zero.mpr h)).trans (Equiv.addRight (-a))
    rw [← Equiv.sum_comp e]; rw [jacobiSum, mul_sum]
    apply sum_congr rfl; intro y _
    have h₁ : e y + a = d*y := by simp [e]
    have h₂ : e y + b = (-d)*(1-y) := by simp [e,d]; ring
    rw [h₁,h₂,show b-a = -d by dsimp [d]; ring, map_mul, map_mul, map_mul]; dsimp only [d]; ring

/-- **Unconjugated moment of translated character sums.** Let $p$ be prime, $\chi$ a complex
Dirichlet character modulo $p$ (zero at zero) with $\chi^2$ nontrivial, and $A$ a subset of $\mathbb
F_p$ of size $N$. Put $S(x)=\sum_{a\in A}\chi(x+a)$ and let $J=\sum_{x}\chi(x)\chi(1-x)$. The sum of
$S(x)^2$ over all $x$ equals $J\sum_{a\ne b}\chi(-(a-b)^2)$, over ordered pairs of distinct $a,b\in
A$; its modulus is at most $\sqrt p N(N-1)$.

Source: N. Elkies, Harvard Math 229 (Spring 2021), *Incomplete character sums I*, Lemma 2,
(8), pp. 5–6 and p. 10, <https://people.math.harvard.edu/~elkies/M229.20/short.pdf>.
The explicit difference formula and removal of the diagonal from the bound are derived here. -/
public theorem unconjugated_shifted_moment {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ^ 2 ≠ 1) (A : Finset (ZMod p)) :
    let M := ∑ x : ZMod p, (∑ a ∈ A, χ (x+a))^2
    M = ∑ a ∈ A, ∑ b ∈ A.erase a, χ ((a-b)*(b-a)) * jacobiSum χ χ ∧
      ‖M‖ ≤ Real.sqrt p * A.card * (A.card-1 : ℕ) := by
  classical
  dsimp only
  have he : ∑ x : ZMod p, (∑ a ∈ A, χ (x+a))^2 =
      ∑ a ∈ A, ∑ b ∈ A.erase a, χ ((a-b)*(b-a)) * jacobiSum χ χ := by
    simp_rw [sq, sum_mul, mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro a ha; rw [sum_comm]; simp_rw [pairSum χ hχ]
    rw [← sum_erase_add _ _ ha]; simp only [ite_true, add_zero]
    apply sum_congr rfl; intro b hb; rw [ite_eq_right (ne_of_mem_erase hb).symm]
  refine ⟨he,?_⟩; rw [he]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A.erase a, Real.sqrt p := by
      apply (norm_sum_le ..).trans; apply sum_le_sum; intro a _
      apply (norm_sum_le ..).trans; apply sum_le_sum; intro b hb
      rw [norm_mul, noj χ hχ]
      exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.sqrt_nonneg _)).trans_eq (one_mul _)
    _ = _ := by simp +contextual [Finset.card_erase_of_mem]; ring

end DirichletCharacter
