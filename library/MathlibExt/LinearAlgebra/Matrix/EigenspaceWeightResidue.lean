/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A coordinate's eigenspace weight from the principal-minor resolvent

For a Hermitian matrix, the ratio of the characteristic polynomial of a deleted principal
submatrix to that of the original matrix is a diagonal resolvent entry. Multiplying by the
linear factor $z-r$ and taking the punctured complex limit picks out the weight of the entire
eigenspace at $r$, not the weight of one arbitrarily chosen eigenvector inside it.
-/

open Filter Complex
open scoped Topology

namespace Matrix

-- The diagonal adjugate entry is a principal cofactor, so its sign is positive.
private lemma minor_quotient_eq_inv {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (j : Fin (n + 1)) (z : ℂ) :
    (A.submatrix j.succAbove j.succAbove).charpoly.eval z / A.charpoly.eval z =
      (scalar (Fin (n + 1)) z - A)⁻¹ j j := by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have h : (scalar _ z - A).submatrix j.succAbove j.succAbove =
      scalar (Fin n) z - A.submatrix j.succAbove j.succAbove := by
    change (diagonal (fun _ => z)).submatrix j.succAbove j.succAbove - _ = _
    rw [submatrix_diagonal _ _ j.succAbove_right_injective]; rfl
  rw [h, eval_charpoly, eval_charpoly, div_eq_inv_mul]

-- Equal eigenvalues contribute their full weights; each other term tends to zero.
private lemma weighted_pole_limit {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : ι → ℂ) (r : ℝ) :
    Tendsto (fun z : ℂ => (z - r) * ∑ k, w k / (z - d k)) (𝓝[≠] (r : ℂ))
      (𝓝 (∑ k with d k = r, w k)) := by
  classical
  simp only [Finset.mul_sum, Finset.sum_filter]
  apply tendsto_finsetSum
  intro k _
  by_cases hk : d k = r
  · rw [ite_eq_left hk, hk]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ (r : ℂ) at hz
    field_simp
  · rw [ite_eq_right hk]
    have hne : (r : ℂ) - d k ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hk))
    have hh : ContinuousAt (fun z : ℂ => (z - r) * (w k / (z - d k))) (r : ℂ) := by
      fun_prop (disch := assumption)
    have hh' := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {(r : ℂ)}ᶜ))
    simpa only [sub_self, zero_mul] using hh'

-- Read the diagonal resolvent entry in the orthonormal eigenbasis.
private lemma resolvent_diagonal {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) (z : ℂ) (hz : ∀ k, z ≠ (hA.eigenvalues k : ℂ)) (j : Fin (n + 1)) :
    (scalar (Fin (n + 1)) z - A)⁻¹ j j =
      ∑ k, (Complex.normSq (hA.eigenvectorBasis k j) : ℂ) / (z - ↑(hA.eigenvalues k)) := by
  let e := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let d := fun k => z - (hA.eigenvalues k : ℂ)
  have hdiag : diagonal d = scalar _ z - diagonal (RCLike.ofReal ∘ hA.eigenvalues) :=
    (diagonal_sub _ _).symm
  have hshift : e (diagonal d) = scalar _ z - A := by
    rw [hdiag, map_sub, ← hA.spectral_theorem]
    exact congrArg (· - A) (AlgHomClass.commutes e z)
  have hinv : (scalar _ z - A)⁻¹ = e (diagonal fun k => (d k)⁻¹) := by
    apply inv_eq_right_inv
    rw [← hshift, ← map_mul, diagonal_mul_diagonal]
    simp [d, sub_ne_zero.mpr (hz _)]
  rw [hinv, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_diagonal, Complex.normSq_eq_conj_mul_self, div_eq_mul_inv]
  let v := hA.eigenvectorBasis k j
  change v * (d k)⁻¹ * star v = star v * v * (d k)⁻¹
  ac_rfl

/-- **Eigenspace coordinate weight as a principal-minor residue.**
Let $M_j$ be obtained by deleting row and column $j$ from a complex Hermitian matrix $A$. As
$z$ tends to a real number $r$ through complex values other than $r$, the quantity
$(z-r)p_{M_j}(z)/p_A(z)$ tends to the sum of $|u_k(j)|^2$ over all orthonormal eigenbasis
vectors $u_k$ with eigenvalue $r$. Here $p$ denotes the characteristic polynomial. The sum
includes the entire multiplicity of $r$ and is zero if $r$ is not an eigenvalue.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.2, Remark 8, p. 9, equation (16),
for an eigenvalue of any multiplicity. The zero limit off the spectrum is derived here. -/
public theorem IsHermitian.tendsto_principal_minor_eigenspace_weight {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian) (j : Fin (n + 1)) (r : ℝ) :
    Tendsto (fun z : ℂ => (z - r) * (A.submatrix j.succAbove j.succAbove).charpoly.eval z /
      A.charpoly.eval z) (𝓝[≠] (r : ℂ))
      (𝓝 (∑ k with hA.eigenvalues k = r, (normSq (hA.eigenvectorBasis k j) : ℂ))) := by
  apply (weighted_pole_limit hA.eigenvalues
    (fun k => (normSq (hA.eigenvectorBasis k j) : ℂ)) r).congr'
  have havoid : ∀ᶠ z : ℂ in 𝓝[≠] (r : ℂ), ∀ k, z ≠ (hA.eigenvalues k : ℂ) := by
    apply Filter.eventually_all.mpr
    intro k
    by_cases he : hA.eigenvalues k = r
    · rw [he]; exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin (Complex.ofReal_injective.ne (Ne.symm he))
  filter_upwards [havoid] with z hz
  rw [mul_div_assoc, minor_quotient_eq_inv, resolvent_diagonal hA z hz j]

end Matrix
