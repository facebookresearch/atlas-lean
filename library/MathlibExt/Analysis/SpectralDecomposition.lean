/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpectralProjectors

/-!
# Spectral decomposition of a complex square matrix

The decomposition uses the projectors onto maximal generalized eigenspaces, so the
matrix need not be diagonalizable.
-/

namespace MathlibExt.Analysis.SpectralProjectors

open MathlibExt.LinearAlgebra.SpectralProjectors

/-- **Spectral decomposition.** For a complex square matrix `A`, index the spectral projectors
`P i` by the distinct roots `i` of the characteristic polynomial. The nilpotent part
`D i = (A - i • 1) * P i` has nilpotency index equal to the stabilization index of the
corresponding generalized eigenspace. The sum of `i • P i + D i` is `A`. Multiplication
on either side by `P i` fixes `D i` and annihilates each other `D j`. The projector commutes
with `A` and all its natural powers: the product with `A` is `i • P i + D i`, and the product
with `A ^ k` is `(i • 1 + D i) ^ k * P i`, including at `k = 0`.

The mixed products `P i * D j` and `D j * P i` are derived here from the projector laws.
In particular, idempotence gives `D i * P i = (A - i • 1) * P i ^ 2 = D i`.
The citation below concerns the decomposition and the products with `A` and its powers only.

Source: [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011 (§1.8.2, Theorem 1.3 and (1.22)–(1.23)) (not read; unverified)][saad2011eigenvalue]. -/
public theorem spectral_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    let _ : DecidableEq ℂ := Classical.decEq ℂ
    let ι := A.charpoly.roots.toFinset
    let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
    ∃ h : DirectSum.IsInternal (fun i : ι ↦ f.maxGenEigenspace (i : ℂ)),
      let P : ι → Matrix n n ℂ := fun i ↦
        Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
      let D := fun i : ι ↦ (A - (i : ℂ) • 1) * P i
      (∀ i, IsLeast {k : ℕ | 0 < k ∧ D i ^ k = 0} (f.maxGenEigenspaceIndex (i : ℂ))) ∧
      A = ∑ i : ι, ((i : ℂ) • P i + D i) ∧
      (∀ i j, P i * D j = D j * P i ∧ D j * P i = if i = j then D i else 0) ∧
      (∀ i, A * P i = P i * A ∧ P i * A = (i : ℂ) • P i + D i) ∧
      (∀ i (k : ℕ), A ^ k * P i = P i * A ^ k ∧
        P i * A ^ k = ((i : ℂ) • 1 + D i) ^ k * P i) := by
  classical
  obtain ⟨h, _, hr, hz, hsum, _, _, _, hnil⟩ := spectral_projectors A
  let ι := A.charpoly.roots.toFinset
  let f := Matrix.toLinAlgEquiv' A
  let P : ι → Matrix n n ℂ := fun i ↦
    Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
  let D := fun i : ι ↦ (A - (i : ℂ) • 1) * P i
  have hc (i : ι) : Commute A (P i) := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul]
    simpa only [P, AlgEquiv.apply_symm_apply] using
      (commute_projector f (fun j : ι ↦ (j : ℂ)) h i).eq
  have hAP (i : ι) : A * P i = (i : ℂ) • P i + D i := by
    dsimp only [D]
    rw [sub_mul, smul_mul_assoc, one_mul, add_comm, sub_add_cancel]
  have hDP (i j : ι) : D j * P i = if i = j then D i else 0 := by
    dsimp only [D]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, mul_assoc, (hr i).2]
    · rw [ite_eq_right hij, mul_assoc, hz j i (Ne.symm hij), mul_zero]
  refine ⟨h, hnil, ?_, ?_, fun i ↦ ⟨(hc i).eq, (hc i).eq.symm.trans (hAP i)⟩, ?_⟩
  · change A = ∑ i : ι, ((i : ℂ) • P i + D i)
    simp_rw [← hAP]
    rw [← Finset.mul_sum, hsum, mul_one]
  · intro i j
    have hPP : Commute (P i) (P j) := by
      by_cases hij : i = j
      · subst j
        exact Commute.refl _
      · exact (hz i j hij).trans (hz j i (Ne.symm hij)).symm
    have hshift := (hc i).symm.sub_right ((Commute.one_right (P i)).smul_right (j : ℂ))
    exact ⟨(hshift.mul_right hPP).eq, hDP i j⟩
  · intro i k
    have hs : SemiconjBy (P i) A ((i : ℂ) • 1 + D i) := by
      rw [SemiconjBy, (hc i).eq.symm, hAP, add_mul, smul_mul_assoc, one_mul,
        hDP, ite_eq_left rfl]
    exact ⟨((hc i).pow_left k).eq, (hs.pow_right k).eq⟩

end MathlibExt.Analysis.SpectralProjectors
