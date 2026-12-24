/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability

/-! Tests for the covariate-assisted local false discovery rate for replicability. With equal
weights $1/8$ and constant non-null densities $2$, the rate is $5/9$ at every point; with zero
weights it is $0$. For equal weights and the non-null densities $2 (1 - u)$, the rate at
$(1/4, 1/2, 1/2)$ is at most its value at $(1/2, 1/2, 1/2)$, by the monotonicity in $p_1$, and at
most its value at $(1/4, 1/2, 3/4)$, by the monotonicity in the covariate (equal weights meet the
condition with equality). The weights of the counterexample violate the condition at
$(k, l) = (0, 0)$. For the increasing rates $1/10$ and $1/2$ and $\alpha = 1/5$, the step-up rule
rejects one feature, the threshold set at $1/10$; every threshold below $1/2$ has estimated false
discovery rate at most $1/5$, while the threshold set at $1/2$ has estimated rate $3/10$. For the
increasing rates $0$, $3/10$, $3/10$ and $\alpha = 3/20$, the step-up rule rejects the first two
features, and no threshold set holds exactly those two. -/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability

open Domains.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability
open MathlibExt.Probability.Statistics.MultipleTesting
open Set

/-- Equal weights $1/8$ and constant non-null densities $2$ give the rate $5/9$. -/
example (p₁ p₂ x : ℝ) :
    covariateLfdr (fun _ _ _ => 1 / 8) (fun _ => 2) (fun _ => 2) (fun _ => 2) p₁ p₂ x = 5 / 9 := by
  simp [covariateLfdr, stateDensity, Fin.sum_univ_two]
  norm_num

/-- Zero weights give the rate $0$. -/
example (f₁₁ f₂₁ f₃₁ : ℝ → ℝ) (p₁ p₂ x : ℝ) :
    covariateLfdr (fun _ _ _ => 0) f₁₁ f₂₁ f₃₁ p₁ p₂ x = 0 := by
  simp [covariateLfdr]

/-- The density $2 (1 - u)$ is non-increasing on $(0, 1)$. -/
theorem antitoneOn_two_mul_one_sub : AntitoneOn (fun u : ℝ => 2 * (1 - u)) (Ioo 0 1) :=
  fun a _ b _ hab => by
    simp only
    linarith

/-- The density $2 (1 - u)$ is positive on $(0, 1)$. -/
theorem two_mul_one_sub_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (fun u : ℝ => 2 * (1 - u)) u :=
  fun u hu => by
    simp only
    linarith [hu.2]

/-- Monotonicity in $p_1$ for equal weights and the densities $2 (1 - u)$. -/
example :
    covariateLfdr (fun _ _ _ => 1 / 8) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u))
        (fun u => 2 * (1 - u)) (1 / 4) (1 / 2) (1 / 2) ≤
      covariateLfdr (fun _ _ _ => 1 / 8) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u))
        (fun u => 2 * (1 - u)) (1 / 2) (1 / 2) (1 / 2) :=
  covariateLfdr_monotoneOn_p₁ (fun _ _ _ => by norm_num) antitoneOn_two_mul_one_sub
    two_mul_one_sub_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Monotonicity in the covariate for equal weights, which meet the condition with equality. -/
example :
    covariateLfdr (fun _ _ _ => 1 / 8) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u))
        (fun u => 2 * (1 - u)) (1 / 4) (1 / 2) (1 / 2) ≤
      covariateLfdr (fun _ _ _ => 1 / 8) (fun u => 2 * (1 - u)) (fun u => 2 * (1 - u))
        (fun u => 2 * (1 - u)) (1 / 4) (1 / 2) (3 / 4) :=
  covariateLfdr_monotoneOn_x (fun _ _ _ => by norm_num) (fun _ _ _ => le_rfl)
    antitoneOn_two_mul_one_sub two_mul_one_sub_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The weights of the counterexample violate the condition at $(k, l) = (0, 0)$. -/
example :
    ¬ ((![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]] :
        Fin 2 → Fin 2 → Fin 2 → ℝ) 0 0 1 *
      (![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]] :
        Fin 2 → Fin 2 → Fin 2 → ℝ) 1 1 0 ≤
      (![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]] :
        Fin 2 → Fin 2 → Fin 2 → ℝ) 0 0 0 *
      (![![![3 / 10, 2 / 5], ![0, 0]], ![![0, 0], ![29 / 100, 1 / 100]]] :
        Fin 2 → Fin 2 → Fin 2 → ℝ) 1 1 1) := by
  norm_num

/-- Of the rates $1/10$ and $1/2$, only the first is at most $1/10$. -/
theorem filter_le_one_tenth :
    (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤
      (![1 / 10, 1 / 2] : Fin 2 → ℝ) 0) = {0} := by
  ext j
  fin_cases j <;> norm_num

/-- For the rates $1/10 \le 1/2$ and $\alpha = 1/5$, the step-up rule rejects the threshold set at
$1/10$, a single feature. -/
example :
    (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤
        (![1 / 10, 1 / 2] : Fin 2 → ℝ) 0) =
      firstCalls 2 (bayesFDRCount (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i) (1 / 5)) ∧
    (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤
        (![1 / 10, 1 / 2] : Fin 2 → ℝ) 0).card = 1 := by
  have hmono : Monotone (![1 / 10, 1 / 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  have hspec := (bayesFDRCount_spec (m := 2) (p := fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i)
    (fun i j hij => by have := hmono hij; simp only; linarith) (γ := 1 / 5) (by norm_num))
  have hk : bayesFDRCount (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i) (1 / 5) = 1 := by
    have hle : bayesFDRCount (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i) (1 / 5) ≤ 2 :=
      Nat.findGreatest_le 2
    have h2 : ¬ posteriorExpectedFDR (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i)
        (firstCalls 2 2) ≤ 1 / 5 := by
      have : firstCalls 2 2 = Finset.univ := by
        ext j
        simp only [firstCalls, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact j.isLt
      rw [this]
      simp [posteriorExpectedFDR, Fin.sum_univ_two]
      norm_num
    have h1 : posteriorExpectedFDR (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i)
        (firstCalls 2 1) ≤ 1 / 5 := by
      have : firstCalls 2 1 = {0} := by
        ext j
        fin_cases j <;> simp [firstCalls]
      rw [this]
      simp [posteriorExpectedFDR]
      norm_num
    rcases Nat.lt_or_ge (bayesFDRCount (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i) (1 / 5))
      1 with h | h
    · exact absurd (hspec.2.2.2 1 h (by norm_num)) (not_lt.2 h1)
    · rcases Nat.eq_or_lt_of_le h with h | h
      · exact h.symm
      · have : bayesFDRCount (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i) (1 / 5) = 2 := by
          omega
        have h := hspec.1
        rw [this] at h
        exact absurd h h2
  refine ⟨(stepUp_threshold hmono (by norm_num)).2 0 (by rw [hk]; rfl) ?_, ?_⟩
  · intro j hj
    fin_cases j
    · exact absurd hj (lt_irrefl _)
    · norm_num
  · rw [filter_le_one_tenth]
    rfl

/-- For the rates $1/10 \le 1/2$, every threshold below $1/2$ has estimated false discovery rate
at most $1/5$, and the threshold set at $1/2$ has estimated rate $3/10$. -/
example :
    (∀ t < (1 / 2 : ℝ), posteriorExpectedFDR (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i)
      (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤ t) ≤ 1 / 5) ∧
    posteriorExpectedFDR (fun i => 1 - (![1 / 10, 1 / 2] : Fin 2 → ℝ) i)
      (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤ 1 / 2) = 3 / 10 := by
  constructor
  · intro t ht
    by_cases h : (1 / 10 : ℝ) ≤ t
    · have : (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤ t) = {0} := by
        ext j
        fin_cases j
        · simpa using h
        · simpa using ht
      rw [this]
      simp [posteriorExpectedFDR]
      norm_num
    · push Not at h
      have : (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤ t) = ∅ := by
        ext j
        fin_cases j
        · simpa using h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_le]
          norm_num
          linarith
      rw [this]
      simp [posteriorExpectedFDR]
  · have : (Finset.univ.filter fun j : Fin 2 => (![1 / 10, 1 / 2] : Fin 2 → ℝ) j ≤ 1 / 2) =
        Finset.univ := by
      ext j
      fin_cases j <;> norm_num
    rw [this]
    simp [posteriorExpectedFDR, Fin.sum_univ_two]
    norm_num

/-- For the rates $0 \le 3/10 \le 3/10$ and $\alpha = 3/20$, the step-up rule rejects the first
two features, and no threshold set holds exactly those two. -/
example :
    bayesFDRCount (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i) (3 / 20) = 2 ∧
    ∀ t : ℝ, (Finset.univ.filter fun j : Fin 3 => (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) j ≤ t) ≠
      firstCalls 3 2 := by
  have hanti : Antitone fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals norm_num
  have hspec := bayesFDRCount_spec hanti (γ := 3 / 20) (by norm_num)
  have h2 : firstCalls 3 2 = {0, 1} := by
    ext j
    fin_cases j <;> simp [firstCalls]
  have h3 : firstCalls 3 3 = Finset.univ := by
    ext j
    simp only [firstCalls, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  have hle2 : posteriorExpectedFDR (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i)
      (firstCalls 3 2) ≤ 3 / 20 := by
    rw [h2]
    simp [posteriorExpectedFDR]
    norm_num
  have hgt3 : ¬ posteriorExpectedFDR (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i)
      (firstCalls 3 3) ≤ 3 / 20 := by
    rw [h3]
    simp [posteriorExpectedFDR, Fin.sum_univ_three]
    norm_num
  have hk : bayesFDRCount (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i) (3 / 20) = 2 := by
    have hle : bayesFDRCount (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i) (3 / 20) ≤ 3 :=
      Nat.findGreatest_le 3
    rcases Nat.lt_or_ge (bayesFDRCount (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i)
      (3 / 20)) 2 with h | h
    · exact absurd (hspec.2.2.2 2 h (by norm_num)) (not_lt.2 hle2)
    · rcases Nat.eq_or_lt_of_le h with h | h
      · exact h.symm
      · have h33 : bayesFDRCount (fun i => 1 - (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) i)
            (3 / 20) = 3 := by omega
        have h' := hspec.1
        rw [h33] at h'
        exact absurd h' hgt3
  refine ⟨hk, fun t ht => ?_⟩
  rw [h2] at ht
  by_cases h : (3 / 10 : ℝ) ≤ t
  · have hmem : (2 : Fin 3) ∈
        (Finset.univ.filter fun j : Fin 3 => (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) j ≤ t) := by
      simpa using h
    rw [ht] at hmem
    simp at hmem
  · have hmem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
    rw [← ht] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact h (by simpa using hmem)

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.CovariateAssistedReplicability
