/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR
public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Exploration
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHitting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The rate matrix of the epidemic, in half-edges

The rate matrix `sirRateMatrix` on the multigraph of a matching acts as `fixedGen`, and
`epidemicProb` is bounded below by the average hitting probability of the jump chains.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {n : ℕ}

-- The generator of the SIR epidemic, applied to a function.
private theorem sum_sirRateMatrix_mul (M : Fin n → Fin n → ℕ) (β ρ : ℝ) (x : Fin n → Fin 3)
    (g : (Fin n → Fin 3) → ℝ) :
    ∑ y, sirRateMatrix M β ρ x y * (g y - g x) =
      ρ * ∑ i with x i = 1, (g (Function.update x i 2) - g x) +
        β * ∑ i with x i = 0, (∑ j with x j = 1, (M i j : ℝ)) *
          (g (Function.update x i 1) - g x) := by
  have h1 : ∀ y, sirRateMatrix M β ρ x y * (g y - g x) = jumpRate M β ρ x y * (g y - g x) := by
    intro y
    by_cases hy : y = x
    · subst hy; simp
    · simp [sirRateMatrix, hy]
  simp_rw [h1, jumpRate, sum_mul]
  rw [sum_comm, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [add_mul, sum_add_distrib, ite_and, ite_mul, zero_mul]
  rw [add_comm]
  congr 1
  · by_cases hi : x i = 1
    · simp [hi]
    · simp [hi]
  · by_cases hi : x i = 0
    · simp [hi, sum_filter, sum_mul, mul_assoc]
    · simp [hi]

-- On the multigraph of a matching, the epidemic's infections run along its pairs.
private theorem sum_mult_mul {d : Fin n → ℕ} (σ : Matching d) (x : Fin n → Fin 3) (G : Fin n → ℝ) :
    ∑ i with x i = 0, (∑ j with x j = 1, (mult σ i j : ℝ)) * G i =
      ∑ h : HalfEdge d with x h.1 = 1 ∧ x (σ.1 h).1 = 0, G (σ.1 h).1 := by
  have h1 : ∑ h : HalfEdge d with x h.1 = 1 ∧ x (σ.1 h).1 = 0, G (σ.1 h).1 =
      ∑ h : HalfEdge d with x h.1 = 0 ∧ x (σ.1 h).1 = 1, G h.1 := by
    refine sum_nbij' (fun h => σ.1 h) (fun h => σ.1 h) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [(σ.2 h).2]
      exact ⟨hh.2, hh.1⟩
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [(σ.2 h).2]
      exact ⟨hh.2, hh.1⟩
    · exact fun h _ => (σ.2 h).2
    · exact fun h _ => (σ.2 h).2
    · exact fun h _ => rfl
  rw [h1]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := univ.filter fun h : HalfEdge d =>
    x h.1 = 0 ∧ x (σ.1 h).1 = 1) (t := univ.filter fun i => x i = 0) (g := fun h => h.1)
    (fun h hh => by simpa using (mem_filter.1 hh).2.1) fun h => G h.1)
  refine sum_congr rfl fun i hi => ?_
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := (univ.filter fun h : HalfEdge d =>
    x h.1 = 0 ∧ x (σ.1 h).1 = 1).filter fun h => h.1 = i) (t := univ.filter fun j => x j = 1)
    (g := fun h => (σ.1 h).1)
    (fun h hh => by simpa using (mem_filter.1 (mem_filter.1 hh).1).2.2) fun h => G h.1)
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter] at hi hj
  have h2 : (((univ.filter fun h : HalfEdge d => x h.1 = 0 ∧ x (σ.1 h).1 = 1).filter
      fun h => h.1 = i).filter fun h => (σ.1 h).1 = j) =
      univ.filter fun h : HalfEdge d => h.1 = i ∧ (σ.1 h).1 = j := by
    ext h
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h3⟩, h4⟩; exact ⟨h3, h4⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hi.2, hj.2⟩, rfl⟩, rfl⟩
  rw [h2, sum_congr rfl fun h hh => by rw [(mem_filter.1 hh).2.1], sum_const, nsmul_eq_mul, mult]

/-- Let `Q` be the matrix `sirRateMatrix (mult σ) β ρ` of the SIR epidemic on the multigraph of a
matching `σ` of the half-edges. Then `∑ y, Q x y * (g y - g x)` is `fixedGen`, applied to `g` at the
state `x`, for all real `β` and `ρ`. -/
theorem sum_sirRateMatrix_mult_mul {d : Fin n → ℕ} (σ : Matching d) (β ρ : ℝ)
    (x : Fin n → Fin 3) (g : (Fin n → Fin 3) → ℝ) :
    ∑ y, sirRateMatrix (mult σ) β ρ x y * (g y - g x) =
      fixedGen (Sigma.fst : HalfEdge d → Fin n) β ρ σ g x := by
  rw [sum_sirRateMatrix_mul, sum_mult_mul σ x fun i => g (Function.update x i 1) - g x, fixedGen]

/-- Let `S` be the set of all matchings of the half-edges or, if `simple = true`, of those whose
multigraph is simple. The mean over `S` of the probability that the jump chain of the epidemic,
started at `x₀`, visits a state with at most `m` susceptible vertices is at most the probability
(`epidemicProb`) that at most `m` vertices are susceptible at some positive time. (Both sides are
`0` if `S` is empty.) -/
theorem le_epidemicProb (d : Fin n → ℕ) (simple : Bool) (β ρ : ℝ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (m : ℝ) (S : Finset (Matching d)) (hS : ∀ σ, σ ∈ S ↔ (simple → IsSimple σ)) :
    (∑ σ ∈ S, ctmcJumpHitProb (hQ σ) {x | (count 0 x : ℝ) ≤ m} x₀) / #S ≤
      epidemicProb d simple β ρ hQ x₀ fun path =>
        ∃ t : ℝ≥0, 0 < t ∧ (count 0 (path t) : ℝ) ≤ m := by
  classical
  have h1 : S = univ.filter fun σ : Matching d => simple → IsSimple σ := by
    ext σ; simp [hS]
  subst h1
  unfold epidemicProb
  rw [sum_filter]
  have h2 : ∀ (inst : DecidablePred fun σ : Matching d => simple → IsSimple σ),
      #(@Finset.filter _ (fun σ : Matching d => simple → IsSimple σ) inst univ) =
      #(univ.filter fun σ : Matching d => simple → IsSimple σ) := by
    intro inst; congr
  rw [h2]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact ctmcJumpHitProb_le_real_path (hQ σ) _ x₀
  · exact le_rfl

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
