/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Diploid admixture likelihood and observational equivalence

The experiment sees the matrix product `Q*P`, not either factor separately.
Zero probability has extended log likelihood `⊥`; the real library convention
`log 0 = 0` must not assign an impossible observation a competitive score.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1 and Eq. (1).
-/

@[expose] public section

open Matrix Set Finset
open scoped BigOperators

namespace Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- Rows of `Q` are individuals; columns of `P` are biallelic marker frequencies.
The shared index `K` labels the ancestral populations.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1 and Remark 2.2. -/
structure Factors (I J K : Type*) where
  Q : Matrix I K ℝ
  P : Matrix K J ℝ

/-- Ancestry rows lie in the probability simplex; marker frequencies lie in
`[0,1]`, allowing boundary values.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
def Valid {I J K : Type*} [Fintype K] (q : Factors I J K) : Prop :=
  (∀ i k, 0 ≤ q.Q i k) ∧ (∀ i, ∑ k, q.Q i k = 1) ∧
    ∀ k j, q.P k j ∈ Set.Icc 0 1

/-- The observable probability of the reference allele at an individual-marker pair.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Remark 2.2 and Eq. (1). -/
noncomputable def success {I J K : Type*} [Fintype K] (q : Factors I J K) : Matrix I J ℝ :=
  q.Q * q.P

/-- The observable probabilities are convex averages of the allele frequencies.

Derived here using the nonnegative and unit-sum entries in each ancestry row.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
theorem success_mem_Icc {I J K : Type*} [Fintype K] {q : Factors I J K}
    (hq : Valid q) (i : I) (j : J) : success q i j ∈ Set.Icc 0 1 := by
  obtain ⟨hQ, hsum, hP⟩ := hq
  change (0 ≤ ∑ k, q.Q i k * q.P k j) ∧ (∑ k, q.Q i k * q.P k j) ≤ 1
  exact ⟨sum_nonneg fun k _ => mul_nonneg (hQ i k) (hP k j).1, by
    rw [← hsum i]
    exact sum_le_sum fun k _ => mul_le_of_le_one_right (hQ i k) (hP k j).2⟩

/-- The binomial probability of observing zero, one, or two reference allele
copies in a diploid genotype. The heterozygote probability has a factor of two.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1 and Remark 2.2. -/
noncomputable def genotypeMass (c : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then (1 - c) ^ 2 else if x = 1 then 2 * c * (1 - c) else c ^ 2

/-- The three genotype probabilities sum to one across the entire domain.

Derived here by expanding the binomial square.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
theorem genotypeMass_sum (c : ℝ) : ∑ x, genotypeMass c x = 1 := by
  simp [Fin.sum_univ_succ, genotypeMass]
  ring

/-- Binomial genotype masses are nonnegative on the closed allele-frequency interval.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
theorem genotypeMass_nonneg {c : ℝ} (hc : c ∈ Set.Icc 0 1) (x : Fin 3) :
    0 ≤ genotypeMass c x := by
  fin_cases x
  · exact sq_nonneg _
  · exact mul_nonneg (mul_nonneg (by norm_num) hc.1) (sub_nonneg.mpr hc.2)
  · exact sq_nonneg _

/-- On `[0,1]`, even the two-copy outcome identifies the success parameter,
including both boundary frequencies.

Derived here since its probability is `c²` and `c` is nonnegative.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Remark 2.2 and Eq. (1). -/
theorem success_eq_of_genotypeMass_eq {b c : ℝ} (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (h : genotypeMass b 2 = genotypeMass c 2) : b = c := by
  have h' : b ^ 2 = c ^ 2 := by simpa [genotypeMass] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
  · exact h
  · linarith [hb.1, hc.1]

/-- For a single unconstrained diploid cell, the observed allele fraction is
an MLE, including the degenerate estimates at the two homozygotes.

Derived here by maximizing the corresponding quadratic on `[0,1]`.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
theorem genotypeMass_le_observed_fraction {c : ℝ} (hc : c ∈ Set.Icc 0 1) (x : Fin 3) :
    genotypeMass c x ≤ genotypeMass ((x.val : ℝ) / 2) x := by
  fin_cases x <;> norm_num [genotypeMass]
  · exact abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · nlinarith [sq_nonneg (c - 1 / 2)]
  · exact abs_le.mpr ⟨by linarith [hc.1], hc.2⟩

/-- Joint probability under independent observations over a finite rectangle.
An empty product is one, and zero factors are retained rather than dropped.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
noncomputable def likelihood {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (q : Factors I J K) (x : I → J → Fin 3) : ℝ :=
  ∏ i, ∏ j, genotypeMass (success q i j) (x i j)

/-- The log likelihood is negative infinity exactly for a zero likelihood on
the model domain. Maximizing the product avoids taking real logarithms at zero.

Derived here using an extended-real score to implement the boundary convention.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
noncomputable def logLikelihood {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (q : Factors I J K) (x : I → J → Fin 3) : WithBot ℝ :=
  if likelihood q x = 0 then ⊥ else (Real.log (likelihood q x) : ℝ)

/-- On data with positive cell probabilities, the log likelihood is the sum
of the ordinary real cell log probabilities.

Derived here by taking the log of the positive product.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
theorem logLikelihood_eq_sum {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (q : Factors I J K) (x : I → J → Fin 3)
    (h : ∀ i j, 0 < genotypeMass (success q i j) (x i j)) :
    logLikelihood q x =
      (↑(∑ i, ∑ j, Real.log (genotypeMass (success q i j) (x i j))) : WithBot ℝ) := by
  have hp (i : I) : 0 < ∏ j, genotypeMass (success q i j) (x i j) :=
    prod_pos fun j _ => h i j
  have hp' : 0 < likelihood q x := prod_pos fun i _ => hp i
  rw [logLikelihood, ite_eq_right hp'.ne']
  unfold likelihood
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  congr 1
  exact sum_congr rfl fun i _ => Real.log_prod (fun j _ => (h i j).ne')

/-- An MLE maximizes the finite-product probability, without choosing a
specific maximizer when several valid factorizations attain it.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.1. -/
def IsMLE {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (q : Factors I J K) (x : I → J → Fin 3) : Prop :=
  Valid q ∧ ∀ v : Factors I J K, Valid v → likelihood v x ≤ likelihood q x

/-- The reparametrization multiplies ancestry rows by `S` and marker columns
by its inverse `B`. The two resulting matrices must still satisfy `Valid`.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Eq. (1) and condition (2). -/
noncomputable def transform {I J K : Type*} [Fintype K]
    (q : Factors I J K) (S B : Matrix K K ℝ) : Factors I J K := ⟨q.Q * S, B * q.P⟩

/-- An admissible inverse-pair action preserves the success probabilities.
The algebraic equality itself does not assert admissibility.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Eq. (1). -/
theorem success_transform {I J K : Type*} [Fintype K] [DecidableEq K]
    (q : Factors I J K) (S B : Matrix K K ℝ) (h : S * B = 1) :
    success (transform q S B) = success q := by
  unfold success transform
  change (q.Q * S) * (B * q.P) = q.Q * q.P
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, h, Matrix.one_mul]

/-- Reparametrizations preserving the success matrix preserve every likelihood.

Derived here from the product of binomial masses.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Eq. (1). -/
theorem likelihood_eq_of_success_eq {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {q v : Factors I J K} (h : success q = success v) (x : I → J → Fin 3) :
    likelihood q x = likelihood v x := by simp [likelihood, h]

/-- Relabeling the shared population index. The same permutation is applied
to the ancestry columns and to the rows of the marker matrix.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.3. -/
def relabel {I J K : Type*} (q : Factors I J K) (e : Equiv.Perm K) : Factors I J K :=
  ⟨fun i k => q.Q i (e k), fun k j => q.P (e k) j⟩

/-- The ancestry simplex, frequency bounds, and success probabilities are
unchanged by reindexing the ancestral labels.

Derived here by reindexing the finite sums.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Definition 2.3. -/
theorem relabel_valid_success {I J K : Type*} [Fintype K] {q : Factors I J K}
    (e : Equiv.Perm K) (h : Valid q) : Valid (relabel q e) ∧ success (relabel q e) = success q := by
  obtain ⟨hq, hs, hp⟩ := h
  refine ⟨⟨fun i k => hq i (e k), ?_, fun k j => hp (e k) j⟩, ?_⟩
  · intro i
    simpa [relabel, Equiv.sum_comp] using hs i
  · ext i j
    exact Equiv.sum_comp e (fun k => q.Q i k * q.P k j)

end Domains.Biology.PopulationGenetics.AdmixtureMLE
