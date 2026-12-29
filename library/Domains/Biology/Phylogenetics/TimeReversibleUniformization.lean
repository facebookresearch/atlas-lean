/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SubstitutionModels
public import Domains.Biology.Phylogenetics.UniformizationStability
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Domains.Biology.Phylogenetics.GTRIdentifiability
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniformization stability of time-reversible Markov models

Following Cooper and Sumner, this module proves:

* `isJordanAlgebra_selfAdjointMatricesSubmodule`: for every real square matrix `D`, the matrices
  `A` with `D A = Aᵀ D` (Mathlib's `selfAdjointMatricesSubmodule D`) form a Jordan algebra, and
  `isJordanAlgebra_gtrSubspace`: the time-reversible zero row sum matrices `GTR_π`
  (`gtrSubspace`) form one too;
* `isUniformizationStable_gtrModel`: the model `GTR_π⁺` (`gtrModel`) is uniformization stable;
* `timeReversible_isUniformizationStable`: the general time-reversible model is uniformization
  stable and, on more than two states, not linear; the Tamura–Nei model is uniformization stable;
  a time-reversible model with a permutation symmetry is uniformization stable exactly when each
  of its fixed-distribution parts is.

Time-reversible rate matrices are written with `SubstitutionModels.gtrRate`: `gtrRate π s` has the
entry `s i j * π j` off the diagonal and zero row sums. The Tamura–Nei matrices use the order
`A, C, G, T` of the states of `SubstitutionModels`; the source orders them `A, G, C, T`.

## References

* [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
  structure* (§3, §3.1)][cooper2023uniformization]
-/

public section

namespace MathlibExt.Biology.Phylogenetics.SubstitutionModels

open Matrix Finset ProbabilityTheory WantedExt.Biology.UniformizationStabilityWanted

variable {n : ℕ}

/-! ### Jordan algebras of time-reversible matrices -/

/-- **Transposed commutants are Jordan algebras.** For every real $n \times n$ matrix $D$, the
subspace $\mathrm{Comm}^T(D) = \{A : D A = A^T D\}$ of real $n \times n$ matrices, which is
Mathlib's `selfAdjointMatricesSubmodule D`, is closed under the Jordan product
$A \odot B = A B + B A$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Lemma 3.1)][cooper2023uniformization]. -/
theorem isJordanAlgebra_selfAdjointMatricesSubmodule (D : Matrix (Fin n) (Fin n) ℝ) :
    IsJordanAlgebra n (selfAdjointMatricesSubmodule D) := by
  intro A B hA hB
  rw [mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint, Matrix.IsAdjointPair] at hA hB ⊢
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.add_mul,
    Matrix.mul_assoc Bᵀ, Matrix.mul_assoc Aᵀ, hA, hB, ← Matrix.mul_assoc Bᵀ,
    ← Matrix.mul_assoc Aᵀ, hB, hA, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]

/-- **Zero row sum matrices.** The zero row sum matrices $\mathcal L_n$ (`zeroRowSum`), the real
$n \times n$ matrices whose rows sum to $0$, as a linear subspace.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§2, Definition 2.4)][cooper2023uniformization]. -/
def zeroRowSumSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := zeroRowSum n
  add_mem' {A B} hA hB i := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hA i, hB i, add_zero]
  zero_mem' i := by simp
  smul_mem' c A hA i := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA i, mul_zero]

-- Unfolds membership in `zeroRowSumSubspace`.
theorem mem_zeroRowSumSubspace_iff {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ zeroRowSumSubspace n ↔ Q ∈ zeroRowSum n := by
  rw [zeroRowSumSubspace]
  rfl

private theorem sum_mul_row {A B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ zeroRowSumSubspace n)
    (i : Fin n) : ∑ j, (A * B) i j = 0 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, show ∀ k, ∑ j, B k j = 0 from hB, mul_zero, Finset.sum_const_zero]

/-- **Zero row sum matrices form a Jordan algebra.** The subspace $\mathcal L_n$ of real
$n \times n$ matrices whose rows sum to $0$ (`zeroRowSumSubspace`) is closed under the Jordan
product $A \odot B = A B + B A$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§2, Fact 2.18)][cooper2023uniformization]. -/
theorem isJordanAlgebra_zeroRowSumSubspace (n : ℕ) : IsJordanAlgebra n (zeroRowSumSubspace n) := by
  intro A B hA hB i
  simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_mul_row hB, sum_mul_row hA, add_zero]

/-- **Time-reversible zero row sum matrices.** For a vector $\pi \in \mathbb R^n$ with diagonal
matrix $D(\pi)$, the subspace
$\mathrm{GTR}_\pi = \{Q \in \mathcal L_n : D(\pi) Q = Q^T D(\pi)\}
= \mathrm{Comm}^T(D(\pi)) \cap \mathcal L_n$ of real $n \times n$ matrices with zero row sums that
satisfy detailed balance $\pi_i q_{ij} = \pi_j q_{ji}$, where $\mathrm{Comm}^T(D(\pi))$ is
Mathlib's `selfAdjointMatricesSubmodule (diagonal π)`.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Lemma 3.2)][cooper2023uniformization], for a strictly positive distribution
$\pi$. -/
def gtrSubspace (π : Fin n → ℝ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjointMatricesSubmodule (diagonal π) ⊓ zeroRowSumSubspace n

-- Unfolds `gtrSubspace`.
theorem gtrSubspace_def (π : Fin n → ℝ) :
    gtrSubspace π = selfAdjointMatricesSubmodule (diagonal π) ⊓ zeroRowSumSubspace n := by
  rw [gtrSubspace]

/-- **Time-reversible matrices form a Jordan algebra.** For every vector $\pi \in \mathbb R^n$, the
subspace $\mathrm{GTR}_\pi = \mathrm{Comm}^T(D(\pi)) \cap \mathcal L_n$ of real $n \times n$
matrices with zero row sums and $D(\pi) Q = Q^T D(\pi)$ (`gtrSubspace`) is closed under the Jordan
product $A \odot B = A B + B A$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Lemma 3.2)][cooper2023uniformization], for a strictly positive distribution
$\pi$; the general case is derived here. -/
theorem isJordanAlgebra_gtrSubspace (π : Fin n → ℝ) : IsJordanAlgebra n (gtrSubspace π) := by
  intro A B hA hB
  rw [gtrSubspace_def, Submodule.mem_inf] at hA hB ⊢
  exact ⟨isJordanAlgebra_selfAdjointMatricesSubmodule _ A B hA.1 hB.1,
    isJordanAlgebra_zeroRowSumSubspace n A B hA.2 hB.2⟩

-- Unfolds membership in `gtrSubspace`: detailed balance and zero row sums.
theorem mem_gtrSubspace_iff {π : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ gtrSubspace π ↔ IsDetailedBalance π Q ∧ ∀ i, ∑ j, Q i j = 0 := by
  rw [gtrSubspace_def, Submodule.mem_inf, mem_selfAdjointMatricesSubmodule,
    Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, mem_zeroRowSumSubspace_iff]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] using
      (congrFun (congrFun h i) j).symm
  · ext i j
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] using (h i j).symm

private theorem gtrRate_mem_gtrSubspace (π : Fin n → ℝ) {s : Matrix (Fin n) (Fin n) ℝ}
    (hs : sᵀ = s) : gtrRate π s ∈ gtrSubspace π :=
  mem_gtrSubspace_iff.mpr ⟨isDetailedBalance_gtrRate π fun i j => by
    rw [← transpose_apply s j i, hs], sum_gtrRate π s⟩

/-! ### The general time-reversible model -/

/-- **The time-reversible model with a fixed distribution.** For a vector $\pi \in \mathbb R^n$, the
Markov model $\mathrm{GTR}_\pi^+ = \mathrm{GTR}_\pi \cap \mathcal L_n^+$ of rate matrices $Q$ with
$D(\pi) Q = Q^T D(\pi)$ (`gtrSubspace`, `ProbabilityTheory.IsRateMatrix`).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3)][cooper2023uniformization], for a strictly positive distribution $\pi$. -/
def gtrModel (π : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (gtrSubspace π : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ {Q | IsRateMatrix Q}

-- Unfolds membership in `gtrModel`.
theorem mem_gtrModel_iff {π : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ gtrModel π ↔ Q ∈ gtrSubspace π ∧ IsRateMatrix Q := by
  rw [gtrModel]
  rfl

/-- **The general time-reversible model.** The Markov model
$\mathrm{GTR}^+ = \bigcup_\pi \mathrm{GTR}_\pi^+$ on $n$ states, the union of the models
$\mathrm{GTR}_\pi^+$ (`gtrModel`) over the strictly positive distributions $\pi$ (vectors with
positive entries summing to $1$).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Corollary 3.4)][cooper2023uniformization]. -/
def generalTimeReversibleModel (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ gtrModel π}

-- Unfolds membership in `generalTimeReversibleModel`.
theorem mem_generalTimeReversibleModel_iff {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ generalTimeReversibleModel n ↔
      ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ gtrModel π := by
  rw [generalTimeReversibleModel]
  rfl

/-- **The time-reversible model with a fixed distribution is linear.** For every vector
$\pi \in \mathbb R^n$, $\mathrm{GTR}_\pi^+$ (`gtrModel`) is a linear Markov model
(`IsLinearMarkovModel`): the intersection of the subspace $\mathrm{GTR}_\pi$ (`gtrSubspace`) of
zero row sum matrices with the rate matrices.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, proof of Theorem 3.3)][cooper2023uniformization], for a strictly positive
distribution $\pi$; the general case is derived here. -/
theorem isLinearMarkovModel_gtrModel (π : Fin n → ℝ) : IsLinearMarkovModel n (gtrModel π) :=
  ⟨fun _ hQ => hQ.2, gtrSubspace π, fun _ hQ => hQ.2, rfl⟩

-- The F81 matrix with base frequencies `π`: every off-diagonal exchangeability is `1`.
private theorem f81_mem {π : Fin n → ℝ} (hπ : ∀ i, 0 ≤ π i) :
    gtrRate π (Matrix.of fun _ _ => 1) ∈ gtrSubspace π ∧
      IsRateMatrix (gtrRate π (Matrix.of fun _ _ => 1)) :=
  ⟨gtrRate_mem_gtrSubspace π (by ext; simp), isRateMatrix_gtrRate hπ fun _ _ _ => zero_le_one⟩

/-- **Rate matrices span the time-reversible matrices.** For a vector $\pi$ with positive entries,
the real span of $\mathrm{GTR}_\pi^+$ (`gtrModel`) is $\mathrm{GTR}_\pi$ (`gtrSubspace`).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, proof of Theorem 3.3)][cooper2023uniformization]. -/
theorem span_gtrModel {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    Submodule.span ℝ (gtrModel π) = gtrSubspace π := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hQ => hQ.1) fun Q hQ => ?_
  obtain ⟨hJ, hJr⟩ := f81_mem fun i => (hπ i).le
  set J := gtrRate π (Matrix.of fun _ _ => 1)
  -- A multiple of `J` large enough to make the off-diagonal entries of `Q + c • J` nonnegative.
  set c := ∑ i, ∑ j, |Q i j| / π j
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (abs_nonneg _) (hπ j).le
  have hle (i j : Fin n) : |Q i j| / π j ≤ c :=
    (Finset.single_le_sum (f := fun j => |Q i j| / π j)
      (fun j _ => div_nonneg (abs_nonneg _) (hπ j).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |Q i j| / π j)
        (fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hπ j).le)
        (Finset.mem_univ i))
  have hR : Q + c • J ∈ gtrModel π := by
    refine ⟨(gtrSubspace π).add_mem hQ ((gtrSubspace π).smul_mem c hJ), ?_, fun i => ?_⟩
    · intro i j hij
      have hJij : J i j = π j := by simp [J, gtrRate, hij]
      have h₁ := hle i j
      rw [div_le_iff₀ (hπ j)] at h₁
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJij]
      nlinarith [neg_abs_le (Q i j)]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, show ∑ j, Q i j = 0 from hQ.2 i, hJr.sum_row, mul_zero, add_zero]
  have hJm : J ∈ gtrModel π := ⟨hJ, hJr⟩
  have := (Submodule.span ℝ (gtrModel π)).sub_mem (Submodule.subset_span hR)
    ((Submodule.span ℝ (gtrModel π)).smul_mem c (Submodule.subset_span hJm))
  simpa using this

/-- **The time-reversible model with a fixed distribution is uniformization stable.** For every
vector $\pi \in \mathbb R^n$ with positive entries and every rate matrix
$Q \in \mathrm{GTR}_\pi^+$ (`gtrModel`) and time $t \ge 0$, the matrix $e^{Qt} - I_n$ again lies
in $\mathrm{GTR}_\pi^+$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Theorem 3.3)][cooper2023uniformization], for a strictly positive distribution
$\pi$. -/
theorem isUniformizationStable_gtrModel {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    IsUniformizationStable n (gtrModel π) :=
  (isUniformizationStable_iff_span_isJordanAlgebra n _ (isLinearMarkovModel_gtrModel π)).mpr
    (by rw [span_gtrModel hπ]; exact isJordanAlgebra_gtrSubspace π)

/-! ### The general time-reversible model is not linear on more than two states -/

-- The witnesses on the first three states, by the values of the indices.
private def witnessA : ℕ → ℕ → ℝ
  | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => -3 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2
  | _, _ => 0

private def witnessB (a b : ℕ) : ℝ :=
  if (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) then (if a = b then -1 else 1) else 0

private def witnessWeight (a : ℕ) : ℝ := if a = 2 then 2 else 1

private theorem witnessA_balance (a b : ℕ) :
    witnessWeight a * witnessA a b = witnessWeight b * witnessA b a := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp [witnessA, witnessWeight]

private theorem witnessB_balance (a b : ℕ) : witnessB a b = witnessB b a := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp [witnessB]

private theorem witness_rowSum (hn : 3 ≤ n) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 3 ≤ b → f a b = 0)
    (h3 : ∀ a, f a 0 + f a 1 + f a 2 = 0) (i : Fin n) : ∑ j : Fin n, f i j = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => f i b),
    ← Finset.sum_subset (Finset.range_subset_range.mpr hn) fun b _ hb => hf i b
      (by simpa using hb)]
  simp [Finset.sum_range_succ, h3]

private theorem witness_rate (hn : 3 ≤ n) (f : ℕ → ℕ → ℝ) (hoff : ∀ a b, a ≠ b → 0 ≤ f a b)
    (hf : ∀ a b, 3 ≤ b → f a b = 0) (h3 : ∀ a, f a 0 + f a 1 + f a 2 = 0) :
    IsRateMatrix (Matrix.of fun i j : Fin n => f i j) :=
  ⟨fun i j hij => hoff i j (Fin.val_injective.ne hij), witness_rowSum hn f hf h3⟩

private theorem witness_mem (hn : 3 ≤ n) (f : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (hw : ∀ a, 0 < w a)
    (hbal : ∀ a b, w a * f a b = w b * f b a) (hoff : ∀ a b, a ≠ b → 0 ≤ f a b)
    (hf : ∀ a b, 3 ≤ b → f a b = 0) (h3 : ∀ a, f a 0 + f a 1 + f a 2 = 0) :
    (Matrix.of fun i j : Fin n => f i j) ∈ generalTimeReversibleModel n := by
  have hS : 0 < ∑ i : Fin n, w i :=
    Finset.sum_pos (fun i _ => hw i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun i => w i / ∑ k : Fin n, w k, fun i => div_pos (hw i) hS, ?_, ?_,
    witness_rate hn f hoff hf h3⟩
  · rw [← Finset.sum_div, div_self hS.ne']
  · refine mem_gtrSubspace_iff.mpr ⟨fun i j => ?_, witness_rowSum hn f hf h3⟩
    simp only [of_apply, div_mul_eq_mul_div, hbal i j]

private theorem witnessA_off (a b : ℕ) (h : a ≠ b) : 0 ≤ witnessA a b := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp_all [witnessA]

private theorem witnessA_zero (a b : ℕ) (h : 3 ≤ b) : witnessA a b = 0 := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp_all [witnessA]

private theorem witnessA_rows (a : ℕ) : witnessA a 0 + witnessA a 1 + witnessA a 2 = 0 := by
  rcases a with _ | _ | _ | a <;> simp [witnessA] <;> norm_num

private theorem witnessB_off (a b : ℕ) (h : a ≠ b) : 0 ≤ witnessB a b := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp_all [witnessB]

private theorem witnessB_zero (a b : ℕ) (h : 3 ≤ b) : witnessB a b = 0 := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp_all [witnessB]

private theorem witnessB_rows (a : ℕ) : witnessB a 0 + witnessB a 1 + witnessB a 2 = 0 := by
  rcases a with _ | _ | _ | a <;> simp [witnessB]

/-- **The general time-reversible model is not linear on more than two states.** For $n > 2$,
$\mathrm{GTR}^+$ (`generalTimeReversibleModel`) is not the intersection of a linear subspace of the
zero row sum matrices with the rate matrices.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Corollary 3.4)][cooper2023uniformization]. -/
theorem not_isLinearMarkovModel_generalTimeReversibleModel (hn : 2 < n) :
    ¬ IsLinearMarkovModel n (generalTimeReversibleModel n) := by
  rintro ⟨-, L, -, hL⟩
  have h3 : 3 ≤ n := by omega
  have hA := witness_mem h3 witnessA witnessWeight
    (fun a => by unfold witnessWeight; split_ifs <;> norm_num) witnessA_balance witnessA_off
    witnessA_zero witnessA_rows
  have hB := witness_mem h3 witnessB (fun _ => 1) (fun _ => one_pos)
    (fun a b => by simp [witnessB_balance a b]) witnessB_off witnessB_zero witnessB_rows
  rw [hL] at hA hB
  -- The sum of the two witnesses is a rate matrix, in `L` since `L` is a subspace.
  have hr := witness_rate h3 (fun a b => witnessA a b + witnessB a b)
    (fun a b h => add_nonneg (witnessA_off a b h) (witnessB_off a b h))
    (fun a b h => by simp [witnessA_zero a b h, witnessB_zero a b h])
    (fun a => by linarith [witnessA_rows a, witnessB_rows a])
  have hsum : (Matrix.of fun i j : Fin n => witnessA i j) +
      (Matrix.of fun i j : Fin n => witnessB i j) ∈ generalTimeReversibleModel n := by
    rw [hL]
    exact ⟨L.add_mem hA.1 hB.1, hr⟩
  obtain ⟨ρ, hρ, -, hm, -⟩ := hsum
  have hdb := (mem_gtrSubspace_iff.mp hm).1
  have h01 := hdb ⟨0, by omega⟩ ⟨1, by omega⟩
  have h02 := hdb ⟨0, by omega⟩ ⟨2, by omega⟩
  have h12 := hdb ⟨1, by omega⟩ ⟨2, by omega⟩
  norm_num [Matrix.add_apply, of_apply, witnessA, witnessB] at h01 h02 h12
  have := hρ ⟨0, by omega⟩
  linarith

/-! ### The Tamura–Nei model -/

/-- **Tamura–Nei exchangeabilities.** With the states in the order $A, C, G, T$ of
`SubstitutionModels` (the source orders them $A, G, C, T$), the symmetric exchangeability matrix
with $\kappa_1$ for the transition $A \leftrightarrow G$, $\kappa_2$ for the transition
$C \leftrightarrow T$, and $\mu$ (the source's $\lambda$) for every transversion; its diagonal
is $0$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1)][cooper2023uniformization]. -/
def tn93Exchangeability (κ₁ κ₂ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, μ, κ₁, μ; μ, 0, μ, κ₂; κ₁, μ, 0, μ; μ, κ₂, μ, 0]

-- Unfolds `tn93Exchangeability`.
theorem tn93Exchangeability_def (κ₁ κ₂ μ : ℝ) :
    tn93Exchangeability κ₁ κ₂ μ = !![0, μ, κ₁, μ; μ, 0, μ, κ₂; κ₁, μ, 0, μ; μ, κ₂, μ, 0] := by
  rw [tn93Exchangeability]

/-- **Tamura–Nei rate matrices.** With the states in the order $A, C, G, T$ of
`SubstitutionModels` (the source orders them $A, G, C, T$) and base frequencies $\pi$, the matrix
with entries $\pi_j \kappa_1$ between $A$ and $G$, $\pi_j \kappa_2$ between $C$ and $T$,
$\mu \pi_j$ (the source's $\lambda \pi_j$) for every transversion, from row $i$ to column $j$, and
zero row sums: `gtrRate π (tn93Exchangeability κ₁ κ₂ μ)`.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1)][cooper2023uniformization]. -/
noncomputable def tn93Rate (π : Fin 4 → ℝ) (κ₁ κ₂ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gtrRate π (tn93Exchangeability κ₁ κ₂ μ)

-- Unfolds `tn93Rate`.
theorem tn93Rate_def (π : Fin 4 → ℝ) (κ₁ κ₂ μ : ℝ) :
    tn93Rate π κ₁ κ₂ μ = gtrRate π (tn93Exchangeability κ₁ κ₂ μ) := by
  rw [tn93Rate]

/-- **The Tamura–Nei model with a fixed distribution.** For base frequencies $\pi$, the set
$\mathrm{TN}_\pi^+$ of the Tamura–Nei matrices `tn93Rate π κ₁ κ₂ μ` with
$\kappa_1, \kappa_2, \mu \ge 0$ (rate matrices when $\pi$ has nonnegative entries).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1)][cooper2023uniformization], for a strictly positive distribution $\pi$. -/
def tn93Model (π : Fin 4 → ℝ) : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {Q | ∃ κ₁ κ₂ μ : ℝ, 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ μ ∧ Q = tn93Rate π κ₁ κ₂ μ}

-- Unfolds membership in `tn93Model`.
theorem mem_tn93Model_iff {π : Fin 4 → ℝ} {Q : Matrix (Fin 4) (Fin 4) ℝ} :
    Q ∈ tn93Model π ↔ ∃ κ₁ κ₂ μ : ℝ, 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ μ ∧ Q = tn93Rate π κ₁ κ₂ μ := by
  rw [tn93Model]
  rfl

/-- **The Tamura–Nei model.** The Markov model $\mathrm{TN}^+ = \bigcup_\pi \mathrm{TN}_\pi^+$ on
the states $A, C, G, T$ (in the order of `SubstitutionModels`), the union of the models
$\mathrm{TN}_\pi^+$ (`tn93Model`) over the strictly positive distributions $\pi$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1)][cooper2023uniformization]. -/
def tamuraNeiModel : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {Q | ∃ π : Fin 4 → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ tn93Model π}

-- Unfolds membership in `tamuraNeiModel`.
theorem mem_tamuraNeiModel_iff {Q : Matrix (Fin 4) (Fin 4) ℝ} :
    Q ∈ tamuraNeiModel ↔ ∃ π : Fin 4 → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ tn93Model π := by
  rw [tamuraNeiModel]
  rfl

private theorem tn93Rate_eq (π : Fin 4 → ℝ) (κ₁ κ₂ μ : ℝ) :
    tn93Rate π κ₁ κ₂ μ =
      !![-(μ * π 1 + κ₁ * π 2 + μ * π 3), μ * π 1, κ₁ * π 2, μ * π 3;
        μ * π 0, -(μ * π 0 + μ * π 2 + κ₂ * π 3), μ * π 2, κ₂ * π 3;
        κ₁ * π 0, μ * π 1, -(κ₁ * π 0 + μ * π 1 + μ * π 3), μ * π 3;
        μ * π 0, κ₂ * π 1, μ * π 2, -(μ * π 0 + κ₂ * π 1 + μ * π 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tn93Rate, gtrRate, tn93Exchangeability, Finset.sum_erase_eq_sub, Fin.sum_univ_four]

private theorem tn93Rate_linear (π : Fin 4 → ℝ) (κ₁ κ₂ μ : ℝ) :
    tn93Rate π κ₁ κ₂ μ =
      κ₁ • tn93Rate π 1 0 0 + κ₂ • tn93Rate π 0 1 0 + μ • tn93Rate π 0 0 1 := by
  simp only [tn93Rate_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem tn93_A (π : Fin 4 → ℝ) :
    tn93Rate π 1 0 0 = !![-π 2, 0, π 2, 0; 0, 0, 0, 0; π 0, 0, -π 0, 0; 0, 0, 0, 0] := by
  rw [tn93Rate_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem tn93_B (π : Fin 4 → ℝ) :
    tn93Rate π 0 1 0 = !![0, 0, 0, 0; 0, -π 3, 0, π 3; 0, 0, 0, 0; 0, π 1, 0, -π 1] := by
  rw [tn93Rate_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem tn93_C (π : Fin 4 → ℝ) :
    tn93Rate π 0 0 1 = !![-(π 1 + π 3), π 1, 0, π 3; π 0, -(π 0 + π 2), π 2, 0;
      0, π 1, -(π 1 + π 3), π 3; π 0, 0, π 2, -(π 0 + π 2)] := by
  rw [tn93Rate_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- The Jordan products of the three generators of `TN_π`, as combinations of the generators.
private theorem tn93_AA (π : Fin 4 → ℝ) :
    tn93Rate π 1 0 0 * tn93Rate π 1 0 0 + tn93Rate π 1 0 0 * tn93Rate π 1 0 0 =
      (-2 * (π 0 + π 2)) • tn93Rate π 1 0 0 := by
  rw [tn93_A]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem tn93_BB (π : Fin 4 → ℝ) :
    tn93Rate π 0 1 0 * tn93Rate π 0 1 0 + tn93Rate π 0 1 0 * tn93Rate π 0 1 0 =
      (-2 * (π 1 + π 3)) • tn93Rate π 0 1 0 := by
  rw [tn93_B]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem tn93_AB (π : Fin 4 → ℝ) :
    tn93Rate π 1 0 0 * tn93Rate π 0 1 0 + tn93Rate π 0 1 0 * tn93Rate π 1 0 0 = 0 := by
  rw [tn93_A, tn93_B]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem tn93_AC (π : Fin 4 → ℝ) :
    tn93Rate π 1 0 0 * tn93Rate π 0 0 1 + tn93Rate π 0 0 1 * tn93Rate π 1 0 0 =
      (-2 * (π 1 + π 3)) • tn93Rate π 1 0 0 := by
  rw [tn93_A, tn93_C]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem tn93_BC (π : Fin 4 → ℝ) :
    tn93Rate π 0 1 0 * tn93Rate π 0 0 1 + tn93Rate π 0 0 1 * tn93Rate π 0 1 0 =
      (-2 * (π 0 + π 2)) • tn93Rate π 0 1 0 := by
  rw [tn93_B, tn93_C]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem tn93_CC (π : Fin 4 → ℝ) :
    tn93Rate π 0 0 1 * tn93Rate π 0 0 1 + tn93Rate π 0 0 1 * tn93Rate π 0 0 1 =
      (2 * (π 1 + π 3)) • tn93Rate π 1 0 0 + (2 * (π 0 + π 2)) • tn93Rate π 0 1 0 +
        (-2 * (π 0 + π 1 + π 2 + π 3)) • tn93Rate π 0 0 1 := by
  rw [tn93_A, tn93_B, tn93_C]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem isJordanAlgebra_span_of_forall {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : ∀ X ∈ S, ∀ Y ∈ S, X * Y + Y * X ∈ Submodule.span ℝ S) :
    IsJordanAlgebra n (Submodule.span ℝ S) := by
  -- The Jordan product with a fixed matrix is linear in the other factor.
  let jordan (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _ :=
    LinearMap.mulLeft ℝ X + LinearMap.mulRight ℝ X
  have hj (X Y : Matrix (Fin n) (Fin n) ℝ) : jordan X Y = X * Y + Y * X := rfl
  have h₁ (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ S) :
      Submodule.span ℝ S ≤ (Submodule.span ℝ S).comap (jordan X) :=
    Submodule.span_le.mpr fun Y hY => by simpa [hj] using h X hX Y hY
  have h₂ (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ Submodule.span ℝ S) :
      Submodule.span ℝ S ≤ (Submodule.span ℝ S).comap (jordan Y) :=
    Submodule.span_le.mpr fun X hX => by
      have := h₁ X hX hY
      rw [Submodule.mem_comap, hj] at this
      rw [SetLike.mem_coe, Submodule.mem_comap, hj, add_comm]
      exact this
  intro A B hA hB
  have := h₂ B hB hA
  rw [Submodule.mem_comap, hj, add_comm] at this
  exact this

/-- **The Tamura–Nei model with a fixed distribution is uniformization stable.** For base
frequencies $\pi$ with positive entries, every Tamura–Nei rate matrix $Q \in \mathrm{TN}_\pi^+$
(`tn93Model`) and every time $t \ge 0$, the matrix $e^{Qt} - I_4$ again lies in
$\mathrm{TN}_\pi^+$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1, proof of Theorem 3.5)][cooper2023uniformization], for a strictly positive
distribution $\pi$. -/
theorem isUniformizationStable_tn93Model {π : Fin 4 → ℝ} (hπ : ∀ i, 0 < π i) :
    IsUniformizationStable 4 (tn93Model π) := by
  set A := tn93Rate π 1 0 0
  set B := tn93Rate π 0 1 0
  set C := tn93Rate π 0 0 1
  set L := Submodule.span ℝ ({A, B, C} : Set (Matrix (Fin 4) (Fin 4) ℝ))
  have hAL : A ∈ L := Submodule.subset_span (by simp)
  have hBL : B ∈ L := Submodule.subset_span (by simp)
  have hCL : C ∈ L := Submodule.subset_span (by simp)
  have hmem (κ₁ κ₂ μ : ℝ) : tn93Rate π κ₁ κ₂ μ ∈ L := by
    rw [tn93Rate_linear]
    exact L.add_mem (L.add_mem (L.smul_mem _ hAL) (L.smul_mem _ hBL)) (L.smul_mem _ hCL)
  have hmodel : tn93Model π = (L : Set (Matrix (Fin 4) (Fin 4) ℝ)) ∩ {Q | IsRateMatrix Q} := by
    ext Q
    constructor
    · rintro ⟨κ₁, κ₂, μ, h₁, h₂, h₃, rfl⟩
      refine ⟨hmem κ₁ κ₂ μ, isRateMatrix_gtrRate (fun i => (hπ i).le) fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [tn93Exchangeability]
    · rintro ⟨hQ, hr⟩
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, Q = a • A + b • B + c • C := by
        rcases Submodule.mem_span_insert.mp hQ with ⟨a, Y, hY, rfl⟩
        rcases Submodule.mem_span_insert.mp hY with ⟨b, Z, hZ, rfl⟩
        rcases Submodule.mem_span_singleton.mp hZ with ⟨c, rfl⟩
        exact ⟨a, b, c, by abel⟩
      rw [← tn93Rate_linear] at hr ⊢
      have h02 := hr.nonneg_of_ne (i := 0) (j := 2) (by decide)
      have h13 := hr.nonneg_of_ne (i := 1) (j := 3) (by decide)
      have h01 := hr.nonneg_of_ne (i := 0) (j := 1) (by decide)
      simp only [tn93Rate_eq, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_two, cons_val_three, empty_val', cons_val_fin_one] at h02 h13 h01
      exact ⟨a, b, c, nonneg_of_mul_nonneg_left h02 (hπ 2),
        nonneg_of_mul_nonneg_left h13 (hπ 3), nonneg_of_mul_nonneg_left h01 (hπ 1), rfl⟩
  have hlin : IsLinearMarkovModel 4 (tn93Model π) := by
    refine ⟨fun Q hQ => (hmodel ▸ hQ).2, L, fun Q hQ i => ?_, hmodel⟩
    rcases Submodule.mem_span_insert.mp hQ with ⟨a, Y, hY, rfl⟩
    rcases Submodule.mem_span_insert.mp hY with ⟨b, Z, hZ, rfl⟩
    rcases Submodule.mem_span_singleton.mp hZ with ⟨c, rfl⟩
    have hA0 : ∑ j, A i j = 0 := sum_gtrRate π _ i
    have hB0 : ∑ j, B i j = 0 := sum_gtrRate π _ i
    have hC0 : ∑ j, C i j = 0 := sum_gtrRate π _ i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA0, hB0, hC0, mul_zero, add_zero]
  have hspan : Submodule.span ℝ (tn93Model π) = L := by
    refine le_antisymm (Submodule.span_le.mpr fun Q hQ => (hmodel ▸ hQ).1)
      (Submodule.span_le.mpr ?_)
    have hin (κ₁ κ₂ μ : ℝ) (h₁ : 0 ≤ κ₁) (h₂ : 0 ≤ κ₂) (h₃ : 0 ≤ μ) :
        tn93Rate π κ₁ κ₂ μ ∈ Submodule.span ℝ (tn93Model π) :=
      Submodule.subset_span ⟨κ₁, κ₂, μ, h₁, h₂, h₃, rfl⟩
    rintro Q (rfl | rfl | rfl)
    · exact hin 1 0 0 zero_le_one le_rfl le_rfl
    · exact hin 0 1 0 le_rfl zero_le_one le_rfl
    · exact hin 0 0 1 le_rfl le_rfl zero_le_one
  refine (isUniformizationStable_iff_span_isJordanAlgebra 4 _ hlin).mpr ?_
  rw [hspan]
  refine isJordanAlgebra_span_of_forall ?_
  have hAA : A * A + A * A = (-2 * (π 0 + π 2)) • A := tn93_AA π
  have hBB : B * B + B * B = (-2 * (π 1 + π 3)) • B := tn93_BB π
  have hCC : C * C + C * C = (2 * (π 1 + π 3)) • A + (2 * (π 0 + π 2)) • B +
      (-2 * (π 0 + π 1 + π 2 + π 3)) • C := tn93_CC π
  have hAB : A * B + B * A = 0 := tn93_AB π
  have hAC : A * C + C * A = (-2 * (π 1 + π 3)) • A := tn93_AC π
  have hBC : B * C + C * B = (-2 * (π 0 + π 2)) • B := tn93_BC π
  rintro X (rfl | rfl | rfl) Y (rfl | rfl | rfl)
  · rw [hAA]; exact L.smul_mem _ hAL
  · rw [hAB]; exact L.zero_mem
  · rw [hAC]; exact L.smul_mem _ hAL
  · rw [add_comm, hAB]; exact L.zero_mem
  · rw [hBB]; exact L.smul_mem _ hBL
  · rw [hBC]; exact L.smul_mem _ hBL
  · rw [add_comm, hAC]; exact L.smul_mem _ hAL
  · rw [add_comm, hBC]; exact L.smul_mem _ hBL
  · rw [hCC]
    exact L.add_mem (L.add_mem (L.smul_mem _ hAL) (L.smul_mem _ hBL)) (L.smul_mem _ hCL)

/-! ### Time-reversible models with a permutation symmetry -/

/-- **Equivariant time-reversible matrices with a fixed distribution.** For a vector
$\pi \in \mathbb R^n$ and a group $G$ of permutations of the $n$ states, the subspace
$\mathrm{TR}_{(\pi, G)}$ of the matrices $Q(s, \pi)$ (`gtrRate π s`, with the entry $s_{ij} \pi_j$
off the diagonal and zero row sums) for the symmetric real matrices $S = (s_{ij})$ with
$s_{\sigma(i) \sigma(j)} = s_{ij}$ for all states $i, j$ and every $\sigma \in G$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1, Definition 3.6)][cooper2023uniformization], for a strictly positive distribution
$\pi$; Definition 3.6 writes the condition on $Q(s, \pi)$ with permutation matrices, and the
source states before it that the condition is equivalent to this symmetry of $S$. -/
def equivariantSubspace (π : Fin n → ℝ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {Q | ∃ s : Matrix (Fin n) (Fin n) ℝ,
    sᵀ = s ∧ (∀ σ ∈ G, s.submatrix σ σ = s) ∧ Q = gtrRate π s}
  add_mem' := by
    rintro _ _ ⟨s, hs, hG, rfl⟩ ⟨s', hs', hG', rfl⟩
    refine ⟨s + s', by rw [transpose_add, hs, hs'], fun σ hσ => ?_, ?_⟩
    · rw [show (s + s').submatrix σ σ = s.submatrix σ σ + s'.submatrix σ σ by ext; rfl,
        hG σ hσ, hG' σ hσ]
    · ext i j
      by_cases h : i = j
      · simp [gtrRate, h, Finset.sum_add_distrib, add_mul]; ring
      · simp [gtrRate, h, add_mul]
  zero_mem' := ⟨0, by simp, fun σ _ => by simp, by ext i j; simp [gtrRate]⟩
  smul_mem' := by
    rintro c _ ⟨s, hs, hG, rfl⟩
    refine ⟨c • s, by rw [transpose_smul, hs], fun σ hσ => ?_,
      (GTRIdentifiability.gtrRate_smul π s c).symm⟩
    rw [show (c • s).submatrix σ σ = c • s.submatrix σ σ by ext; rfl, hG σ hσ]

-- Unfolds membership in `equivariantSubspace`.
theorem mem_equivariantSubspace_iff {π : Fin n → ℝ} {G : Subgroup (Equiv.Perm (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ equivariantSubspace π G ↔ ∃ s : Matrix (Fin n) (Fin n) ℝ,
      sᵀ = s ∧ (∀ σ ∈ G, s.submatrix σ σ = s) ∧ Q = gtrRate π s := by
  rw [equivariantSubspace]
  rfl

/-- **Equivariant time-reversible models with a fixed distribution.** For a vector
$\pi \in \mathbb R^n$ and a group $G$ of permutations of the states, the Markov model
$\mathrm{TR}_{(\pi, G)}^+ = \mathrm{TR}_{(\pi, G)} \cap \mathcal L_n^+$ of the rate matrices in
$\mathrm{TR}_{(\pi, G)}$ (`equivariantSubspace`).

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1, Definition 3.6)][cooper2023uniformization], for a strictly positive distribution
$\pi$. -/
def equivariantModel (π : Fin n → ℝ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  (equivariantSubspace π G : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ {Q | IsRateMatrix Q}

-- Unfolds membership in `equivariantModel`.
theorem mem_equivariantModel_iff {π : Fin n → ℝ} {G : Subgroup (Equiv.Perm (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ equivariantModel π G ↔ Q ∈ equivariantSubspace π G ∧ IsRateMatrix Q := by
  rw [equivariantModel]
  rfl

/-- **Equivariant time-reversible models.** For a group $G$ of permutations of the $n$ states, the
$G$-equivariant time-reversible Markov model
$\mathrm{TR}_G^+ = \bigcup_\pi \mathrm{TR}_{(\pi, G)}^+$, the union of the models
$\mathrm{TR}_{(\pi, G)}^+$ (`equivariantModel`) over the strictly positive distributions $\pi$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1, Definition 3.6)][cooper2023uniformization]. -/
def equivariantReversibleModel (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ equivariantModel π G}

-- Unfolds membership in `equivariantReversibleModel`.
theorem mem_equivariantReversibleModel_iff {G : Subgroup (Equiv.Perm (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ equivariantReversibleModel G ↔
      ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Q ∈ equivariantModel π G := by
  rw [equivariantReversibleModel]
  rfl

/-- **Equivariant time-reversible models are uniformization stable exactly on each fixed
distribution.** For every group $G$ of permutations of the $n$ states, the model
$\mathrm{TR}_G^+$ (`equivariantReversibleModel`) is uniformization stable if and only if
$\mathrm{TR}_{(\pi, G)}^+$ (`equivariantModel`) is uniformization stable for every strictly
positive distribution $\pi$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3.1, Lemma 3.7)][cooper2023uniformization]. -/
theorem isUniformizationStable_equivariantReversibleModel_iff
    (G : Subgroup (Equiv.Perm (Fin n))) :
    IsUniformizationStable n (equivariantReversibleModel G) ↔
      ∀ π : Fin n → ℝ, (∀ i, 0 < π i) → ∑ i, π i = 1 →
        IsUniformizationStable n (equivariantModel π G) := by
  constructor
  swap
  · rintro h t ht Q ⟨π, hπ, hs, hQ⟩
    obtain ⟨R, hR, he⟩ := h π hπ hs t ht Q hQ
    exact ⟨R, ⟨π, hπ, hs, hR⟩, he⟩
  intro hU π hπ hs t ht Q hQ
  have hgtr (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ equivariantSubspace π G) :
      X ∈ gtrSubspace π := by
    obtain ⟨s, hsT, -, rfl⟩ := hX
    exact gtrRate_mem_gtrSubspace π hsT
  -- `e^{Qt} - I` is a rate matrix, as `Q` lies in the uniformization stable `GTR_π⁺`.
  obtain ⟨Qhat, hQhat, he₀⟩ :=
    isUniformizationStable_gtrModel hπ t ht Q ⟨hgtr Q hQ.1, hQ.2⟩
  refine ⟨ctmcTransition Q t - 1, ⟨?_, he₀ ▸ hQhat.2⟩, rfl⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp
  -- The F81 matrix lies in every `TR_(π,G)` and has positive rates off the diagonal.
  set J := gtrRate π (Matrix.of fun _ _ => 1)
  have hJ : J ∈ equivariantSubspace π G :=
    ⟨Matrix.of fun _ _ => 1, by ext; simp, fun σ _ => by ext; simp, rfl⟩
  -- For `ε > 0`, the matrix `e^{(Q + ε J) t} - I` lies in `TR_(π,G)`.
  have hpert (ε : ℝ) (hε : 0 < ε) :
      ctmcTransition (Q + ε • J) t - 1 ∈ equivariantSubspace π G := by
    have hQε : Q + ε • J ∈ equivariantSubspace π G :=
      (equivariantSubspace π G).add_mem hQ.1 ((equivariantSubspace π G).smul_mem ε hJ)
    have hoff (i j : Fin n) (h : i ≠ j) : 0 < (Q + ε • J) i j := by
      have hJij : J i j = π j := by simp [J, gtrRate, h]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJij]
      exact add_pos_of_nonneg_of_pos (hQ.2.nonneg_of_ne h) (mul_pos hε (hπ j))
    have hQεr : IsRateMatrix (Q + ε • J) := by
      obtain ⟨s, -, -, hQs⟩ := hQε
      exact ⟨fun i j h => (hoff i j h).le, fun i => by rw [hQs]; exact sum_gtrRate π s i⟩
    obtain ⟨R, ⟨π', hπ', hs', ⟨s', hs'T, hs'G, hR⟩, -⟩, he⟩ :=
      hU t ht.le (Q + ε • J) ⟨π, hπ, hs, hQε, hQεr⟩
    -- `R` is in detailed balance with `π`, with positive rates off the diagonal.
    have hdb : IsDetailedBalance π R := by
      have h₁ := (mem_gtrSubspace_iff.mp (hgtr _ hQε)).1.ctmcTransition t
      intro i j
      rw [← he]
      by_cases hij : i = j
      · subst hij; ring
      · simpa [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
          using h₁ i j
    have hpos (i j : Fin n) (h : i ≠ j) : 0 < R i j := by
      rw [← he, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
      exact hQεr.ctmcTransition_pos hoff ht i j
    -- So `R = gtrRate π s₀` for the symmetric exchangeabilities `s₀ i j = R i j / π j`,
    -- positive off the diagonal; a GTR rate matrix determines its base frequencies: `π' = π`.
    set s₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => R i j / π j
    have hrow (i : Fin n) : ∑ j, R i j = 0 := by rw [hR]; exact sum_gtrRate π' s' i
    have hR₀ : gtrRate π s₀ = R := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have h₁ := hrow i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h₁
        simp only [gtrRate, of_apply, ite_true, s₀]
        rw [Finset.sum_congr rfl fun k _ => div_mul_cancel₀ (R i k) (hπ k).ne']
        linarith
      · simp [gtrRate, hij, s₀, div_mul_cancel₀ _ (hπ j).ne']
    have hp : GTRIdentifiability.IsGTRParam π s₀ :=
      ⟨hπ, hs, fun i j => by
        simp only [s₀, of_apply]
        rw [div_eq_div_iff (hπ j).ne' (hπ i).ne']
        linear_combination hdb i j, fun i j h => div_pos (hpos i j h) (hπ j)⟩
    obtain rfl := GTRIdentifiability.eq_of_gtrRate_eq hp hs'
      (fun i j => by rw [← transpose_apply s' j i, hs'T]) (hR₀.trans hR)
    rw [he]
    exact ⟨s', hs'T, hs'G, hR⟩
  -- Let `ε` tend to `0` in the closed subspace `TR_(π,G)`.
  open scoped Matrix.Norms.Operator in
  have hcont : Continuous fun ε : ℝ => ctmcTransition (Q + ε • J) t - 1 := by
    unfold ctmcTransition
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_smul, add_zero] at hlim
  open scoped Matrix.Norms.Operator in
  exact (equivariantSubspace π G).isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hpert ε hε)

/-! ### The theorem -/

/-- **Uniformization stability of time-reversible models.** On $n$ states, a rate matrix is a real
$n \times n$ matrix with nonnegative entries off the diagonal and rows summing to $0$; a set of
rate matrices (a Markov model) is uniformization stable (`IsUniformizationStable`) when
$e^{Qt} - I_n$ lies in it for every matrix $Q$ in it and every time $t \ge 0$; it is linear
(`IsLinearMarkovModel`) when it is the intersection of a linear subspace of the zero row sum
matrices with the rate matrices. For $\pi \in \mathbb R^n$, write $D(\pi)$ for the diagonal
matrix of $\pi$. Then:

1. for every $\pi$ with positive entries, the model $\mathrm{GTR}_\pi^+$ (`gtrModel`) of the rate
   matrices $Q$ with $D(\pi) Q = Q^T D(\pi)$ is uniformization stable;
2. the general time-reversible model $\mathrm{GTR}^+ = \bigcup_\pi \mathrm{GTR}_\pi^+$
   (`generalTimeReversibleModel`), the union over the strictly positive distributions $\pi$
   (positive entries summing to $1$), is uniformization stable, and for $n > 2$ it is not linear;
3. the Tamura–Nei model $\mathrm{TN}^+$ (`tamuraNeiModel`) on the states $A, C, G, T$, in the
   order of `SubstitutionModels` (the source orders them $A, G, C, T$), the union over the
   strictly positive distributions $\pi$ of the rate matrices with the entry
   $\kappa_1 \pi_j$ between $A$ and $G$, $\kappa_2 \pi_j$ between $C$ and $T$, and $\mu \pi_j$
   (the source's $\lambda \pi_j$) for every other pair of distinct states, from row $i$ to
   column $j$, for $\kappa_1, \kappa_2, \mu \ge 0$, is uniformization stable;
4. for every group $G$ of permutations of the $n$ states, the $G$-equivariant time-reversible
   model $\mathrm{TR}_G^+ = \bigcup_\pi \mathrm{TR}_{(\pi, G)}^+$
   (`equivariantReversibleModel`) is uniformization stable if and only if
   $\mathrm{TR}_{(\pi, G)}^+$ (`equivariantModel`) is uniformization stable for every strictly
   positive distribution $\pi$; here $\mathrm{TR}_{(\pi, G)}^+$ is the set of rate matrices with
   the entry $s_{ij} \pi_j$ off the diagonal for a symmetric real matrix $(s_{ij})$ with
   $s_{\sigma(i) \sigma(j)} = s_{ij}$ for all states $i, j$ and every $\sigma \in G$.

Source: [L. Cooper and J. Sumner, *Uniformization stable Markov models and their Jordan algebraic
structure* (§3, Theorem 3.3 and Corollary 3.4; §3.1, Theorem 3.5, Definition 3.6 and
Lemma 3.7)][cooper2023uniformization], with item 1 for strictly positive distributions. -/
theorem timeReversible_isUniformizationStable :
    (∀ π : Fin n → ℝ, (∀ i, 0 < π i) → IsUniformizationStable n (gtrModel π)) ∧
    IsUniformizationStable n (generalTimeReversibleModel n) ∧
    (2 < n → ¬ IsLinearMarkovModel n (generalTimeReversibleModel n)) ∧
    IsUniformizationStable 4 tamuraNeiModel ∧
    ∀ G : Subgroup (Equiv.Perm (Fin n)), IsUniformizationStable n (equivariantReversibleModel G) ↔
      ∀ π : Fin n → ℝ, (∀ i, 0 < π i) → ∑ i, π i = 1 →
        IsUniformizationStable n (equivariantModel π G) := by
  refine ⟨fun π hπ => isUniformizationStable_gtrModel hπ, ?_,
    not_isLinearMarkovModel_generalTimeReversibleModel, ?_,
    isUniformizationStable_equivariantReversibleModel_iff⟩
  · rintro t ht Q ⟨π, hπ, hs, hQ⟩
    obtain ⟨R, hR, he⟩ := isUniformizationStable_gtrModel hπ t ht Q hQ
    exact ⟨R, ⟨π, hπ, hs, hR⟩, he⟩
  · rintro t ht Q ⟨π, hπ, hs, hQ⟩
    obtain ⟨R, hR, he⟩ := isUniformizationStable_tn93Model hπ t ht Q hQ
    exact ⟨R, ⟨π, hπ, hs, hR⟩, he⟩

end MathlibExt.Biology.Phylogenetics.SubstitutionModels
