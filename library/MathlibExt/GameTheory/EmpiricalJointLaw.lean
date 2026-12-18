/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.Probability.FiniteProductMarginal
public import Mathlib.Algebra.BigOperators.Expect

import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Empirical joint laws, marginals and products

Four objects summarize `T ≥ 1` recorded rounds of a finite game with players `ι` and strategies
`S i`, and they must not be confused:

* the *joint frequency* `NoRegretDynamics.empirical play`, the fraction of the recorded rounds in
  which each whole profile was played;
* the *average of the mixed plays* `𝔼 t, μ t` (`Finset.expect`), when in round `t` the profile is
  drawn from a law `μ t`, for instance the product `CorrelatedEquilibrium.productDist (σ t)` of
  the players' mixed strategies in that round;
* the *product of the averages* `productDist (marginal ν)` of either law `ν` above, which treats
  the players' actions as independent: its factors are the observed action frequencies when `ν`
  is the joint frequency, and the average action probabilities when `ν` is the average of the
  mixed plays;
* the *last action* `play (T - 1)`.

All four are finite-horizon objects; nothing here concerns limits. The joint frequency is the
average of the point masses `Pi.single (play t) 1` at the realized profiles, expectations under an
average of laws are averages of expectations, and the marginals of an average are the averages of
the marginals. But a realized joint law is not automatically a product: with the two alternating
diagonal observations `(0, 0)` and `(1, 1)` of two players with two actions each, every
off-diagonal profile has joint mass `0`, while the product of the marginals gives it mass `1 / 4`.

## Main results

* `marginal`, `sum_marginal`, `isDistribution_marginal`: marginals of a law on profiles;
  `marginal_eq_marginalAt` identifies `marginal ν i (s i)` with the one-coordinate marginal
  `MathlibExt.Probability.FiniteProductMarginal.marginalAt {i} ν s`.
* `marginal_empirical`: the marginal of the joint frequency is the frequency of each action.
* `empirical_eq_expect_single`: the joint frequency is the average of the realized point masses.
* `isDistribution_expect`, `sum_expect_mul`, `marginal_expect`: an average of distributions is a
  distribution, and expectations and marginals of an average are averages.
* `marginal_productDist`: the marginals of a product law are its factors when the other players'
  factors each have total mass `1`.
* `marginal_expect_productDist`: the marginals of the average of the round-by-round product laws
  of mixed play are the averages of the mixed strategies.
* `productDist_single`: a point mass is a product, so constant play has a product joint law.
* `diagonal_empirical_offDiag`, `diagonal_product_offDiag`, `diagonal_empirical_ne_product`:
  the alternating diagonal record.

## References

* T. Roughgarden, CS364A *Algorithmic Game Theory*, Lecture #17 "No-regret dynamics", Stanford,
  2013, §3.
* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EmpiricalJointLaw

open Finset
open MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- The marginal of the law `ν` on profiles for player `i`: the mass of the profiles in which
`i` plays `a`. -/
def marginal (ν : (∀ i, S i) → ℝ) (i : ι) (a : S i) : ℝ :=
  ∑ s with s i = a, ν s

/-- The marginal for player `i` at its coordinate of `s` is the one-coordinate marginal
`marginalAt {i}` of `MathlibExt.Probability.FiniteProductMarginal`. -/
theorem marginal_eq_marginalAt (ν : (∀ i, S i) → ℝ) (i : ι) (s : ∀ i, S i) :
    marginal ν i (s i) = MathlibExt.Probability.FiniteProductMarginal.marginalAt {i} ν s := by
  simp [marginal, MathlibExt.Probability.FiniteProductMarginal.marginalAt]

/-- The marginals of `ν` for one player have the total mass of `ν`. -/
theorem sum_marginal (ν : (∀ i, S i) → ℝ) (i : ι) : ∑ a, marginal ν i a = ∑ s, ν s := by
  unfold marginal
  exact Finset.sum_fiberwise univ (fun s : (∀ l, S l) => s i) ν

/-- The marginal of a distribution on profiles is a distribution on actions. -/
theorem isDistribution_marginal {ν : (∀ i, S i) → ℝ} (hν : IsDistribution ν) (i : ι) :
    (∀ a, 0 ≤ marginal ν i a) ∧ ∑ a, marginal ν i a = 1 :=
  ⟨fun _ => sum_nonneg fun s _ => hν.1 s, (sum_marginal ν i).trans hν.2⟩

omit [∀ i, DecidableEq (S i)] in
/-- The average `𝔼 t, μ t` of `T ≥ 1` distributions on profiles is a distribution. -/
theorem isDistribution_expect {T : ℕ} [NeZero T] {μ : Fin T → (∀ i, S i) → ℝ}
    (hμ : ∀ t, IsDistribution (μ t)) : IsDistribution (𝔼 t, μ t) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [Finset.expect_apply]
    exact Finset.expect_nonneg fun t _ => (hμ t).1 s
  · simp only [Finset.expect_apply]
    rw [← Finset.expect_sum_comm]
    simp [fun t => (hμ t).2]

omit [∀ i, DecidableEq (S i)] in
/-- **Expectations under an average of laws are averages of expectations.** -/
theorem sum_expect_mul {T : ℕ} (μ : Fin T → (∀ i, S i) → ℝ) (g : (∀ i, S i) → ℝ) :
    ∑ s, (𝔼 t, μ t) s * g s = 𝔼 t, ∑ s, μ t s * g s := by
  simp only [Finset.expect_apply, Finset.expect_mul]
  exact (Finset.expect_sum_comm _ _ _).symm

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
/-- The joint frequency is the average of the point masses at the realized profiles. -/
theorem empirical_eq_expect_single {T : ℕ} [NeZero T] (play : Fin T → ∀ i, S i) :
    empirical play = 𝔼 t, Pi.single (play t) (1 : ℝ) := by
  ext s
  rw [Finset.expect_apply, Finset.expect_eq_sum_div_card]
  simp [empirical, Pi.single_apply, sum_boole, @eq_comm _ s]

/-- The marginal of the joint frequency is the frequency with which `i` played `a`. -/
theorem marginal_empirical {T : ℕ} [NeZero T] (play : Fin T → ∀ i, S i) (i : ι) (a : S i) :
    marginal (empirical play) i a = (#{t | play t i = a} : ℝ) / T := by
  have h := sum_empirical_mul play fun s => if s i = a then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul] at h
  rw [marginal, h]

/-- Marginals of an average are averages of marginals. -/
theorem marginal_expect {T : ℕ} (μ : Fin T → (∀ i, S i) → ℝ) (i : ι) (a : S i) :
    marginal (𝔼 t, μ t) i a = 𝔼 t, marginal (μ t) i a := by
  simp only [marginal, Finset.expect_apply]
  exact (Finset.expect_sum_comm _ _ _).symm

/-- **The marginals of a product law are its factors.** The factor of player `i` itself need not
be normalized; it suffices that the other players' factors each have total mass `1`. -/
theorem marginal_productDist (σ : ∀ i, S i → ℝ) (i : ι) (hσ1 : ∀ l, l ≠ i → ∑ a, σ l a = 1)
    (a : S i) : marginal (productDist σ) i a = σ i a := by
  let τ : ∀ l, S l → ℝ := Function.update σ i fun x => if x = a then σ i x else 0
  have hτ : ∀ l, l ≠ i → τ l = σ l := fun l hl => Function.update_of_ne hl _ _
  have h1 : ∀ s : ∀ l, S l, (if s i = a then productDist σ s else 0) = ∏ l, τ l (s l) := by
    intro s
    have hrest : ∏ l ∈ univ.erase i, τ l (s l) = othersWeight σ i s :=
      prod_congr rfl fun l hl => congrFun (hτ l (ne_of_mem_erase hl)) (s l)
    rw [← mul_prod_erase univ (fun l => τ l (s l)) (mem_univ i), hrest, productDist_eq_mul σ i s]
    simp only [τ, Function.update_self]
    split_ifs <;> simp_all
  have h2 : marginal (productDist σ) i a = ∑ s : ∀ l, S l, ∏ l, τ l (s l) := by
    rw [marginal, sum_filter]
    exact sum_congr rfl fun s _ => h1 s
  have hrest : ∏ l ∈ univ.erase i, ∑ x, τ l x = 1 :=
    prod_eq_one fun l hl => by
      rw [hτ l (ne_of_mem_erase hl)]; exact hσ1 l (ne_of_mem_erase hl)
  rw [h2, ← Fintype.prod_sum τ, ← mul_prod_erase univ (fun l => ∑ x, τ l x) (mem_univ i), hrest,
    mul_one]
  simp [τ]

/-- **Average of the product laws of mixed play.** If in round `t` the players use the mixed
strategies `σ t`, the marginal of the average of the product laws `productDist (σ t)` is the
average of the mixed strategies. -/
theorem marginal_expect_productDist {T : ℕ} (σ : Fin T → ∀ i, S i → ℝ) (i : ι)
    (hσ1 : ∀ t l, l ≠ i → ∑ a, σ t l a = 1) (a : S i) :
    marginal (𝔼 t, productDist (σ t)) i a = 𝔼 t, σ t i a := by
  rw [marginal_expect]
  exact Finset.expect_congr rfl fun t _ => marginal_productDist (σ t) i (hσ1 t) a

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
/-- A point mass is the product of the point masses of its coordinates. -/
theorem productDist_single (s₀ : ∀ i, S i) :
    productDist (fun i => Pi.single (s₀ i) (1 : ℝ)) = Pi.single s₀ 1 := by
  ext s
  simp only [productDist, Pi.single_apply]
  by_cases h : s = s₀
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-! ### The alternating diagonal record -/

/-- The two-round record of two players with two actions: `(0, 0)` and then `(1, 1)`. -/
def diagonalPlay : Fin 2 → (Fin 2 → Fin 2) :=
  ![![0, 0], ![1, 1]]

/-- In the two-round record `(0, 0), (1, 1)`, each player plays each action in exactly half the
rounds. -/
theorem marginal_diagonal (i a : Fin 2) :
    marginal (empirical diagonalPlay) i a = 1 / 2 := by
  rw [marginal_empirical]
  have : (#{t | diagonalPlay t i = a}) = 1 := by
    fin_cases i <;> fin_cases a <;> decide
  rw [this]
  norm_num

/-- In the two-round record `(0, 0), (1, 1)`, the joint frequency gives both off-diagonal
profiles `(0, 1)` and `(1, 0)` mass `0`. -/
theorem diagonal_empirical_offDiag :
    empirical diagonalPlay ![0, 1] = 0 ∧ empirical diagonalPlay ![1, 0] = 0 := by
  have h1 : (#{t | diagonalPlay t = ![0, 1]}) = 0 := by decide
  have h2 : (#{t | diagonalPlay t = ![1, 0]}) = 0 := by decide
  simp [empirical, h1, h2]

/-- In the two-round record `(0, 0), (1, 1)`, the product of the marginals of the joint frequency
gives both off-diagonal profiles `(0, 1)` and `(1, 0)` mass `1 / 4`. -/
theorem diagonal_product_offDiag :
    productDist (marginal (empirical diagonalPlay)) ![0, 1] = 1 / 4 ∧
      productDist (marginal (empirical diagonalPlay)) ![1, 0] = 1 / 4 := by
  simp only [productDist, Fin.prod_univ_two, marginal_diagonal]
  norm_num

/-- **A realized joint law need not be the product of its marginals.** The joint frequency of the
two-round record `(0, 0), (1, 1)` differs from the product of its marginals. -/
theorem diagonal_empirical_ne_product :
    empirical diagonalPlay ≠ productDist (marginal (empirical diagonalPlay)) := by
  intro h
  have := congrFun h ![0, 1]
  rw [diagonal_empirical_offDiag.1, diagonal_product_offDiag.1] at this
  norm_num at this

end MathlibExt.GameTheory.EmpiricalJointLaw

end
