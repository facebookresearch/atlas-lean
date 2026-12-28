/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Data.Nat.Choose.Sum

/-!
# The multivariable determinantal Hlawka inequality

Stack Gram factors for all the summands. A diagonal row mask realizes a subset sum as a Gram
matrix, so Cauchy–Binet expresses its determinant in squared maximal minors. A minor involving
the set of blocks $T$ occurs in exactly the subsets containing $T$. Alternating over supersets
cancels it unless $T$ is the full set. Surviving minors have nonnegative weight; none can
survive when the number of blocks exceeds the number of selected rows.
-/

@[expose] public section

open Finset Set.powersetCard
open scoped ComplexOrder MatrixOrder

namespace Matrix
namespace AlternatingDeterminant

variable {m d : ℕ}

private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev Rows (m d : ℕ) := Set.powersetCard (Fin (m * d)) d
private abbrev select (r : Rows m d) := ofFinEmbEquiv.symm r
private def blocks (r : Rows m d) := univ.image (fun i ↦ (select r i).divNat)

private def stack (X : Fin m → M d) : Matrix (Fin (m * d)) (Fin d) ℂ :=
  of (fun r j ↦ X r.divNat r.modNat j)

private def mask (S : Finset (Fin m)) (r : Fin (m * d)) : ℂ := if r.divNat ∈ S then 1 else 0

private noncomputable def weight (X : Fin m → M d) (r : Rows m d) :=
  Complex.normSq (((stack X).submatrix (select r) id).det)

private lemma gram (X : Fin m → M d) (S : Finset (Fin m)) :
    (stack X)ᴴ * (diagonal (mask (d := d) S) * stack X) = ∑ i ∈ S, (X i)ᴴ * X i := by
  have hs : (∑ g : Fin m, if g ∈ S then (X g)ᴴ * X g else 0) = ∑ g ∈ S, (X g)ᴴ * X g := by simp
  rw [← hs]; ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  apply sum_congr rfl
  intro g _
  have he (a : Fin d) : finProdFinEquiv.symm (finProdFinEquiv (g, a)) = (g, a) :=
    finProdFinEquiv.symm_apply_apply _
  have h1 (a : Fin d) : (finProdFinEquiv (g, a)).divNat = g := congrArg Prod.fst (he a)
  have h2 (a : Fin d) : (finProdFinEquiv (g, a)).modNat = a := congrArg Prod.snd (he a)
  simp only [diagonal_mul]
  by_cases hg : g ∈ S <;> simp [stack, mask, conjTranspose_apply, Matrix.mul_apply, h1, h2, hg]

private lemma expansion (X : Fin m → M d) (S : Finset (Fin m)) :
    (∑ i ∈ S, (X i)ᴴ * X i).det.re = ∑ r : Rows m d, if blocks r ⊆ S then weight X r else 0 := by
  classical
  rw [← gram, det_mul_eq_sum_minors, Complex.re_sum]
  apply sum_congr rfl
  intro r _
  let B := (stack X).submatrix (select r) id
  have he : (diagonal (mask S) * stack X).submatrix (select r) id =
      diagonal (fun k ↦ mask S (select r k)) * B := by
    ext i j; simp [B, diagonal_mul, submatrix_apply]
  rw [he, det_mul, det_diagonal]
  change (Bᴴ.det * ((∏ i, mask S (select r i)) * B.det)).re = _
  simp only [mask, Fintype.prod_boole]
  have h : blocks r ⊆ S ↔ ∀ i, (select r i).divNat ∈ S := by simp [blocks, image_subset_iff]
  simp only [h]; split_ifs
  · rw [one_mul, det_conjTranspose, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    rfl
  · simp

-- Taking complements turns the supersets of T into the subsets of its complement.
private lemma coefficient (T : Finset (Fin m)) :
    (∑ S : Finset (Fin m), if T ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) =
      if T = univ then 1 else 0 := by
  classical
  let e : Finset (Fin m) ≃ Finset (Fin m) := compl_involutive.toPerm _
  rw [← Equiv.sum_comp e (fun S ↦ if T ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0)]
  change (∑ S : Finset (Fin m), if T ⊆ Sᶜ then (-1 : ℝ) ^ (m - Sᶜ.card) else 0) = _
  have hcard (S : Finset (Fin m)) : m - Sᶜ.card = S.card := by
    rw [card_compl, Fintype.card_fin]
    have h := S.card_le_univ
    rw [Fintype.card_fin] at h; omega
  have hsub (S : Finset (Fin m)) : T ⊆ Sᶜ ↔ S ⊆ Tᶜ := le_compl_iff_le_compl
  simp only [hcard, hsub]
  rw [← Finset.sum_filter]
  have heq : univ.filter (fun S : Finset (Fin m) ↦ S ⊆ Tᶜ) = Tᶜ.powerset := by ext; simp
  rw [heq]
  have h := sum_powerset_neg_one_pow_card (x := Tᶜ)
  by_cases ht : T = univ
  · subst T; simp
  · have hc : Tᶜ ≠ ∅ := by simpa using ht
    rw [ite_eq_right hc] at h
    rw [ite_eq_right ht]
    exact_mod_cast h

private lemma full_support_expansion (X : Fin m → M d) :
    (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (∑ i ∈ S, (X i)ᴴ * X i).det.re) =
      ∑ r : Rows m d, if blocks r = univ then weight X r else 0 := by
  classical
  simp only [expansion, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  have term (S : Finset (Fin m)) :
      (-1 : ℝ) ^ (m - S.card) * (if blocks r ⊆ S then weight X r else 0) =
        (if blocks r ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) * weight X r := by
    split_ifs <;> simp
  simp only [term, ← Finset.sum_mul, coefficient]; split_ifs <;> simp

end AlternatingDeterminant

open AlternatingDeterminant in
/-- **Multivariable Hlawka inequality for determinants.**
For $m$ complex Hermitian positive semidefinite matrices of order $d$, the alternating sum of
subset determinants, with sign $(-1)^{m-|S|}$ for subset $S$, is nonnegative. If $m>d$, the
sum is zero. The empty subset contributes the determinant of the zero matrix with its sign.

Source: W. Berndt and S. Sra, *Hlawka–Popoviciu inequalities on positive definite tensors*,
Linear Algebra and its Applications 486 (2015), 317–327 (https://doi.org/10.1016/j.laa.2015.08.028),
read in arXiv:1411.0065v2, (3.1)–(3.2), p. 4, and Corollary 3.4, p. 6
(https://arxiv.org/pdf/1411.0065v2#page=4). Equation (3.2) is posed as Berndt's conjecture
for positive definite summands and proved in Corollary 3.4. The singular case, the vanishing
when $m>d$, and the conventions for small or empty families and matrices are derived here. -/
theorem PosSemidef.alternating_det_sum {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).PosSemidef) :
    let D := ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (∑ i ∈ S, A i).det.re
    0 ≤ D ∧ (d < m → D = 0) := by
  classical
  let X := fun i ↦ CFC.sqrt (A i)
  have gram (i : Fin m) : (X i)ᴴ * X i = A i := by
    dsimp only [X]
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg]
  have h := full_support_expansion X
  simp only [gram] at h
  dsimp only; rw [h]; constructor
  · apply sum_nonneg
    intro r _
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · intro hdm
    apply sum_eq_zero
    intro r _
    have hc : (blocks r).card ≤ d := by
      simpa [blocks] using card_image_le (s := (univ : Finset (Fin d)))
        (f := fun i ↦ (select r i).divNat)
    have hn : blocks r ≠ univ := by intro hu; rw [hu, card_univ, Fintype.card_fin] at hc; omega
    simp [hn]

end Matrix
