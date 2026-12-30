/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.GreedySumSquares

/-!
# A fractional-part bound for normalized additive energy

For a nonempty subset `A` of a finite abelian group `G`, of density `α = |A| / |G|`, the additive
energy of `A` divided by `|G| ^ 3` is at most `α ^ 3 - α ^ 4 * r * (1 - r)`, where `r` is the
fractional part of `1 / α`. The singleton `{0}` in `ℤ/nℤ` attains the bound for every `n ≥ 1`.

## Main result

* `Finset.addEnergy_div_card_pow_three_le_and_sharp`: the bound, and its equality case `{0}`.

## Proof outline

Write `S ψ = ∑ a ∈ A, ψ a` for an additive character `ψ` of `G`. Orthogonality of characters gives
`∑ ψ, ‖S ψ‖ ^ 2 = |G| * |A|` and `∑ ψ, ‖S ψ‖ ^ 4 = |G| * E(A)`, with `E(A)` the additive energy.
The numbers `‖S ψ‖ ^ 2` lie in `[0, |A| ^ 2]`, so `Finset.sum_sq_le_sq_mul_floor_add_fract_sq`
bounds the sum of their squares by `|A| ^ 4 * (⌊1 / α⌋ + r ^ 2)`, and
`⌊1 / α⌋ + r ^ 2 = 1 / α - r * (1 - r)`. Dividing by `|G| ^ 4` gives the bound.
-/

public section

namespace Finset

/-- Orthogonality of characters for a family of elements `f i`, `i` in a finite set `s`, of a finite
abelian group `G`: the sum of `‖∑ i ∈ s, ψ (f i)‖ ^ 2` over the additive characters `ψ` of `G` is
`|G|` times the number of pairs `(i, j) ∈ s ×ˢ s` with `f i = f j`. -/
private lemma sum_norm_sum_addChar_sq {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : Finset ι) (f : ι → G) :
    ∑ ψ : AddChar G ℂ, ‖∑ i ∈ s, ψ (f i)‖ ^ 2 =
      (Fintype.card G : ℝ) * #{p ∈ s ×ˢ s | f p.1 = f p.2} := by
  have key (ψ : AddChar G ℂ) :
      ((‖∑ i ∈ s, ψ (f i)‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ s ×ˢ s, ψ (f p.1 - f p.2) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun p _ => by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, sum_congr rfl fun ψ _ => key ψ, sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  push_cast
  rfl

/-- The bound for a nonempty subset `A` of a finite abelian group `G`: the additive energy of `A`
over `|G| ^ 3` is at most `α ^ 3 - α ^ 4 * r * (1 - r)`, with `α` the density of `A` and `r` the
fractional part of `1 / α`. -/
private lemma addEnergy_div_card_pow_three_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    (A.addEnergy A : ℝ) / (Fintype.card G : ℝ) ^ 3 ≤
      (A.dens : ℝ) ^ 3 - (A.dens : ℝ) ^ 4 * Int.fract (1 / (A.dens : ℝ)) *
        (1 - Int.fract (1 / (A.dens : ℝ))) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  -- the second moment of the character sums over `A`
  have h2 : ∑ ψ : AddChar G ℂ, ‖∑ a ∈ A, ψ a‖ ^ 2 = Fintype.card G * #A := by
    rw [sum_norm_sum_addChar_sq A fun a => a, ← diag_eq_filter, diag_card]
  -- the fourth moment, from the family of pairwise sums
  have h4 : ∑ ψ : AddChar G ℂ, (‖∑ a ∈ A, ψ a‖ ^ 2) ^ 2 = Fintype.card G * A.addEnergy A := by
    rw [addEnergy_eq_card_filter, ← sum_norm_sum_addChar_sq (A ×ˢ A) fun p => p.1 + p.2]
    refine sum_congr rfl fun ψ _ => ?_
    rw [← norm_pow, sq (∑ a ∈ A, ψ a), sum_mul_sum, ← sum_product']
    simp_rw [AddChar.map_add_eq_mul]
  have hmem : ∀ ψ ∈ (univ : Finset (AddChar G ℂ)),
      ‖∑ a ∈ A, ψ a‖ ^ 2 ∈ Set.Icc (0 : ℝ) ((#A : ℝ) ^ 2) := fun ψ _ => by
    refine ⟨by positivity, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    simpa [AddChar.norm_apply] using norm_sum_le A fun a => ψ a
  have h := sum_sq_le_sq_mul_floor_add_fract_sq (by positivity) hmem
  have hdens : (Fintype.card G * #A : ℝ) / (#A : ℝ) ^ 2 = 1 / (A.dens : ℝ) := by
    rw [nnratCast_dens]
    field_simp
  rw [h2, h4, hdens, floor_add_fract_sq_eq_sub] at h
  generalize Int.fract (1 / (A.dens : ℝ)) = r at h ⊢
  rw [nnratCast_dens] at h ⊢
  rw [← sub_nonneg] at h ⊢
  convert div_nonneg h (by positivity : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 4) using 1
  field_simp

/-- **A fractional-part bound for normalized additive energy.** Let $G$ be a finite abelian group
and $A \subseteq G$ a nonempty subset, of density $\alpha = |A|/|G|$, and let
$r = 1/\alpha - \lfloor 1/\alpha \rfloor$ be the fractional part of $1/\alpha$. The additive
energy $E(A)$ is the number of quadruples $(a, b, c, d) \in A^4$ with $a + b = c + d$. Then

$$\frac{E(A)}{|G|^3} \le \alpha^3 - \alpha^4 r (1 - r).$$

The bound is sharp at every density $1/n$ with $n$ a positive integer: the subset $A = \{0\}$ of
$G = \mathbb{Z}/n\mathbb{Z}$ has density $1/n$ and normalized additive energy
$E(A)/|G|^3 = 1/n^3$, and equality holds for it.

In Lean the density is `Finset.dens` and the energy is `Finset.addEnergy A A`, which counts the
same quadruples listed as $((a, c), (b, d))$.

Source: Y. Li, *Undecidability of Polynomial Inequalities in Subset Densities and Additive
Energies*, in Computing and Combinatorics (COCOON 2025), Lecture Notes in Computer Science,
Springer, 2025, pp. 29–40; arXiv:2505.07378v1, §3.1, pp. 9–11, Lemma 5, (17), and the equality
example after its proof (not read; unverified). The proof here is derived independently. -/
theorem addEnergy_div_card_pow_three_le_and_sharp :
    (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}, A.Nonempty →
      (A.addEnergy A : ℝ) / (Fintype.card G : ℝ) ^ 3 ≤
        (A.dens : ℝ) ^ 3 - (A.dens : ℝ) ^ 4 * Int.fract (1 / (A.dens : ℝ)) *
          (1 - Int.fract (1 / (A.dens : ℝ)))) ∧
    ∀ (n : ℕ) [NeZero n],
      let A : Finset (ZMod n) := {0}
      (A.dens : ℝ) = 1 / n ∧
      (A.addEnergy A : ℝ) / (Fintype.card (ZMod n) : ℝ) ^ 3 = 1 / (n : ℝ) ^ 3 ∧
      (A.addEnergy A : ℝ) / (Fintype.card (ZMod n) : ℝ) ^ 3 =
        (A.dens : ℝ) ^ 3 - (A.dens : ℝ) ^ 4 * Int.fract (1 / (A.dens : ℝ)) *
          (1 - Int.fract (1 / (A.dens : ℝ))) := by
  refine ⟨addEnergy_div_card_pow_three_le, fun n _ => ?_⟩
  intro A
  have hd : (A.dens : ℝ) = 1 / n := by simp [A, ZMod.card]
  have hE : (A.addEnergy A : ℝ) / (Fintype.card (ZMod n) : ℝ) ^ 3 = 1 / (n : ℝ) ^ 3 := by
    have : A.addEnergy A = 1 := by simp [A, addEnergy, filter_singleton]
    rw [this, ZMod.card, Nat.cast_one]
  refine ⟨hd, hE, ?_⟩
  rw [hE, hd, one_div_one_div, Int.fract_natCast]
  ring

end Finset
