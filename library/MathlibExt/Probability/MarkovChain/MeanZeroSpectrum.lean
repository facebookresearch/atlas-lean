/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.CanonicalPaths

/-! # The mean-zero spectrum of an irreducible reversible stochastic matrix -/

public section

open Matrix ProbabilityTheory MetaMathlibExt.Matrix

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Mean-zero eigenvalues of an irreducible reversible chain.**
Let $P$ be a row-stochastic matrix on a finite space with at least two states, and let
$\pi$ be a strictly positive probability vector in detailed balance with $P$. If every state
is reachable from every other with positive probability in finitely many steps, then $1$ is
a simple root of the characteristic polynomial. A real number $r$ has a nonzero eigenvector
of $\pi$-mean zero exactly when $r\ne1$ and $r$ is an eigenvalue of $P$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed. (2017),
[§12.1, Lemmas 12.1(ii), 12.2(i) and 12.3, pp. 161–163](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=177),
for the constant eigenspace, diagonalizability and zero mean of the other eigenvectors. -/
theorem meanZero_eigenvalues_iff_of_irreducible [Nontrivial S]
    (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (hirr : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y) :
    Polynomial.rootMultiplicity 1 P.charpoly = 1 ∧ ∀ r : ℝ,
      (∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val) ↔
        r ≠ 1 ∧ ∃ f : S → ℝ, f ≠ 0 ∧ P *ᵥ f = r • f := by
  have hs : IsSupportIrreducible P := by
    intro i j
    refine Relation.reflTransGen_closed ?_ i j
      ((exists_pow_apply_pos_iff_reflTransGen hP.1 i j).mp (hirr i j))
    intro a b hab
    rcases eq_or_ne a b with rfl | h
    · exact .refl
    · exact .single ⟨h, hab.ne'⟩
  have hn : ∀ i j : S, i ≠ j → 0 ≤ P i j := fun i j _ ↦ hP.1 i j
  have hu : π ᵥ* P = (1 : ℝ) • π := by
    rw [one_smul]; funext y
    change ∑ x, π x * P x y = π y
    simp_rw [hrev _ y]; rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]
  have hv : P *ᵥ (1 : S → ℝ) = (1 : ℝ) • (1 : S → ℝ) := by
    rw [one_smul, one_vecMul_of_mem_rowStochastic hP]
  refine ⟨hs.rootMultiplicity_charpoly_eq_one hn hπ (fun _ ↦ zero_lt_one) hv hu, fun r ↦ ?_⟩
  constructor
  · rintro ⟨f, he⟩; refine ⟨?_, f.val, f.property.1, he⟩
    rintro rfl
    obtain ⟨a, ha⟩ := hs.eq_smul_of_mulVec_eq_smul hn (fun _ ↦ zero_lt_one) hv he
    have h := f.property.2
    rw [ha] at h
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.sum_mul, hπ₁,
      one_mul] at h
    exact f.property.1 (by rw [ha, h, zero_smul])
  · rintro ⟨hr, f, hf, he⟩
    exact ⟨⟨f, hf, CanonicalPaths.sum_mul_eq_zero_of_eigenvector
      (sum_row_of_mem_rowStochastic hP) hrev he hr⟩, he⟩

end MathlibExt.Probability.AbsoluteSpectralGap
