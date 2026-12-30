/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.PageRank

/-!
# Comparing PageRank iterates

The teleportation term cancels between two starts of equal total mass. On their difference,
each Google step is just the original transition multiplied by the damping factor. This gives
a two-start estimate without requiring either start to be nonnegative. Specializing to the
probability simplex gives the PageRank contraction and the rate to its unique stationary point.
-/

public section

open Matrix

namespace Cslib.InformationRetrieval.PageRank

private theorem pow_mulVec_of_sum_zero {S : Type*} [instFinite : Fintype S]
    [instDecEq : DecidableEq S] {P : Matrix S S ℝ} {v : S → ℝ} {α : ℝ}
    (hP : P ∈ colStochastic ℝ S) {z : S → ℝ}
    (hz : ∑ i, z i = 0) (k : ℕ) :
    googleMatrix P v α ^ k *ᵥ z = α ^ k • ((P ^ k) *ᵥ z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ i, ((P ^ k) *ᵥ z) i = 0 :=
      (sum_mulVec_of_mem_colStochastic (pow_mem hP k)).trans hz
    rw [pow_succ' (googleMatrix P v α), ← mulVec_mulVec, ih, mulVec_smul, googleMatrix_mulVec,
      hsum, mul_zero, zero_smul, add_zero, smul_smul, pow_succ α, pow_succ' P, ← mulVec_mulVec]

/-- For a real column-stochastic matrix `P` on a finite index type with decidable equality,
any real teleport vector `v`, and any nonnegative factor `α`, the `ℓ¹` distance between the
`k`th Google iterates of two real vectors of equal coordinate sum is at most `α ^ k` times
their initial distance, for every natural `k`. The two vectors need not be nonnegative.

Sources: D. F. Gleich, *PageRank beyond the Web*, §2, Theorem 2.2 and its error recursion
(<https://arxiv.org/abs/1407.5107>). The equal-mass two-start formulation is derived here. -/
theorem googleMatrix_pow_l1_sub_le {S : Type*} [instFinite : Fintype S]
    [instDecEq : DecidableEq S] {P : Matrix S S ℝ} {α : ℝ} {x y : S → ℝ}
    (hP : P ∈ colStochastic ℝ S) (v : S → ℝ)
    (hα : 0 ≤ α) (hxy : ∑ i, x i = ∑ i, y i) (k : ℕ) :
    l1Norm (googleMatrix P v α ^ k *ᵥ x - googleMatrix P v α ^ k *ᵥ y) ≤
      α ^ k * l1Norm (x - y) := by
  have hz : ∑ i, (x - y) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hxy, sub_self]
  rw [← mulVec_sub, pow_mulVec_of_sum_zero hP hz]
  calc
    l1Norm (α ^ k • ((P ^ k) *ᵥ (x - y))) = α ^ k * l1Norm ((P ^ k) *ᵥ (x - y)) := by
      simp [l1Norm, abs_mul, abs_of_nonneg (pow_nonneg hα k), Finset.mul_sum]
    _ ≤ α ^ k * l1Norm (x - y) := mul_le_mul_of_nonneg_left
      (l1Norm_mulVec_le_of_mem_colStochastic (pow_mem hP k) _) (pow_nonneg hα k)

/-- **PageRank existence, uniqueness and power-iteration rate.** On a finite nonempty index
type with decidable equality, let `P` be real and column-stochastic, `v` a probability vector,
and `0 < α < 1`. The Google matrix `G` contracts `ℓ¹` distances between probability vectors
by at most `α`, and contracts the `ℓ¹` norm of every zero-sum real vector by that factor.
There is a stationary probability vector `π`; every stationary probability vector equals `π`.
For every probability start `x₀` and every natural `k`, the distance from `G ^ k *ᵥ x₀` to
this same `π` is at most `α ^ k` times the initial distance to `π`. The norm of `G *ᵥ π`
strictly exceeds `α` times the norm of `π`, so the norm bound does not hold on all vectors.

Sources: D. F. Gleich, *PageRank beyond the Web*, §2, Definition 2.1 and Theorem 2.2
(<https://arxiv.org/abs/1407.5107>). The bounds for arbitrary probability starts and zero-sum
vectors follow from the error recursion. -/
theorem googleMatrix_contraction_and_stationary_rate {S : Type*} [instFinite : Fintype S]
    [instDecEq : DecidableEq S] [instNonempty : Nonempty S] {P : Matrix S S ℝ}
    {v : S → ℝ} {α : ℝ}
    (hP : P ∈ colStochastic ℝ S) (hv : IsProbVec v) (hα₀ : 0 < α) (hα₁ : α < 1) :
    let G := googleMatrix P v α
    (∀ x y : S → ℝ, IsProbVec x → IsProbVec y →
      l1Norm (G *ᵥ x - G *ᵥ y) ≤ α * l1Norm (x - y)) ∧
    (∀ z : S → ℝ, (∑ i, z i) = 0 → l1Norm (G *ᵥ z) ≤ α * l1Norm z) ∧
    ∃ π : S → ℝ, IsProbVec π ∧ G *ᵥ π = π ∧
      (∀ ρ : S → ℝ, IsProbVec ρ → G *ᵥ ρ = ρ → ρ = π) ∧
      α * l1Norm π < l1Norm (G *ᵥ π) ∧
      ∀ x₀ : S → ℝ, IsProbVec x₀ → ∀ k : ℕ,
        l1Norm (G ^ k *ᵥ x₀ - π) ≤ α ^ k * l1Norm (x₀ - π) := by
  obtain ⟨π, hπ, hfix⟩ := googleMatrix_exists_stationary hP hv hα₀ hα₁
  refine ⟨?_, fun _ hz => googleMatrix_l1_contraction (v := v) hP hα₀ hz, π, hπ, hfix, ?_, ?_, ?_⟩
  · intro x y hx hy
    simpa only [pow_one] using googleMatrix_pow_l1_sub_le hP v hα₀.le (hx.2.trans hy.2.symm) 1
  · exact fun _ hρ hρfix => googleMatrix_stationary_unique hP hv hα₀ hα₁ hρ hπ hρfix hfix
  · have hnorm : l1Norm π = 1 :=
      (Finset.sum_congr rfl fun i _ => abs_of_nonneg (hπ.1 i)).trans hπ.2
    simpa only [hfix, hnorm, mul_one] using hα₁
  · exact fun _ hx k => googleMatrix_pow_rate hP hv hα₀ hα₁ hπ hx hfix k

end Cslib.InformationRetrieval.PageRank
