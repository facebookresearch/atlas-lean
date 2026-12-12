/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Characteristic polynomials of nonunitary partial isometries

The construction starts with the zero matrix of size one. At every step a unit column orthogonal
to the current columns is available for adjoining the next characteristic root. Keeping track of
the next spare column explicitly also works at roots on the unit circle.
-/

namespace Matrix
namespace PartialCharpoly

open Polynomial
open scoped ComplexConjugate

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev Col (ι : Type*) := Matrix ι Unit ℂ
private abbrev scalar₁ (z : ℂ) : M Unit := z • (1 : M Unit)

private lemma border {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι) (u : Col ι)
    (pi : A * Aᴴ * A = A) (ortho : Aᴴ * u = 0) (unit : uᴴ * u = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ (B : M (ι ⊕ Unit)) (v : Col (ι ⊕ Unit)), B * Bᴴ * B = B ∧ Bᴴ * v = 0 ∧ vᴴ * v = 1 ∧
      B.charpoly = A.charpoly * (X - C z) := by
  let r : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have normsq : (r : ℂ) * r + conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    exact_mod_cast (show r * r + ‖z‖ ^ 2 = 1 by
      have h := Real.sq_sqrt (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])
      dsimp [r]; nlinarith [h])
  let b := (r : ℂ) • u
  let c := (conj z) • u
  let d := scalar₁ z
  let t := scalar₁ (-(r : ℂ))
  let B := fromBlocks A b 0 d
  let v := fromRows c t
  have orthb : Aᴴ * b = 0 := by simp [b, Matrix.mul_smul, ortho]
  have orthb' : bᴴ * A = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose orthb
  have bb : bᴴ * b + dᴴ * d = 1 := by
    simp only [b, d, scalar₁, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, unit, smul_smul,
      ← add_smul, mul_comm z (conj z), normsq, one_smul]
  have gram : Bᴴ * B = fromBlocks (Aᴴ * A) 0 0 (1 : M Unit) := by
    simp [B, fromBlocks_conjTranspose, fromBlocks_multiply, orthb, orthb', bb]
  refine ⟨B, v, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, gram]; simp only [B, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, ← Matrix.mul_assoc, pi]
  · have e : bᴴ * c + dᴴ * t = 0 := by
      simp only [b, c, d, t, scalar₁, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, unit, smul_smul,
        ← add_smul]
      rw [show conj z * (r : ℂ) + -(r : ℂ) * conj z = 0 by ring, zero_smul]
    have left : Aᴴ * c = 0 := by simp [c, Matrix.mul_smul, ortho]
    simp [B, v, fromBlocks_conjTranspose, fromBlocks_mul_fromRows, left, e, fromRows_zero]
  · have e : conj z * z + (r : ℂ) * r = 1 := (add_comm ..).trans normsq
    simp only [v, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      c, t, scalar₁, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, map_neg,
      starRingEnd_self_apply, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      unit, smul_smul, neg_mul_neg, ← add_smul, e, one_smul]
  · have hd : d = diagonal (fun _ : Unit ↦ z) := by ext i j; cases i; cases j; simp [d, scalar₁]
    simp [B, hd, charpoly_fromBlocks_zero₂₁, charpoly_diagonal]

private lemma realize (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : M ι) (u : Col ι),
      Fintype.card ι = s.card + 1 ∧ A * Aᴴ * A = A ∧ Aᴴ * u = 0 ∧ uᴴ * u = 1 ∧
        A.charpoly = X * (s.map (fun z ↦ X - C z)).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 0, 1, by simp, by simp, by simp,
        by simp, by simp⟩
  | cons z s ih =>
    obtain ⟨ι, fi, de, A, u, size, pi, orth, unit, eq⟩ := ih (fun w hw ↦ h w (by simp [hw]))
    obtain ⟨B, v, pb, ob, ub, eb⟩ := border A u pi orth unit z (h z (by simp))
    exact ⟨ι ⊕ Unit, inferInstance, inferInstance, B, v, by simp [size], pb, ob, ub,
      by rw [eb, eq]; simp [mul_comm, mul_left_comm]⟩

end PartialCharpoly

open Polynomial PartialCharpoly in
open scoped Matrix.Norms.L2Operator in
/-- **Characteristic polynomials of nonunitary partial isometries.** Let $p$ be a monic complex
polynomial of degree $n\ge1$. It is the characteristic polynomial of an $n$-by-$n$ complex
partial isometry that is not unitary if and only if $p(0)=0$ and every root of $p$ lies in the
closed unit disk. The matrix satisfies $AA^*A=A$, and roots may have arbitrary multiplicities.

Source: P. R. Halmos and J. E. McLaughlin, *Partial Isometries*, Pacific J. Math. 13 (1963),
no. 2, 585–596, [DOI](https://doi.org/10.2140/pjm.1963.13.585), §3, Theorem 3, p. 588 (proof
continues on p. 589). The theorem realizes the root list with its algebraic multiplicities;
§2, p. 587 gives the necessary spectral conditions. Here these are stated for a monic polynomial.
-/
public theorem exists_nonunitary_partialIsometry_charpoly_iff {n : ℕ} (hn : 0 < n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, A * Aᴴ * A = A ∧ A ∉ unitaryGroup (Fin n) ℂ ∧
      A.charpoly = p) ↔ p.eval 0 = 0 ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨A, pi, nonunit, rfl⟩
    have singular : ¬IsUnit A := by
      intro inv; apply nonunit; apply mem_unitaryGroup_iff.mpr
      apply inv.mul_right_cancel; simpa only [Matrix.one_mul, star_eq_conjTranspose] using pi
    have norm : ‖A‖ ≤ 1 := by
      have gram : IsStarProjection (star A * A) := ⟨by
        change Aᴴ * A * (Aᴴ * A) = Aᴴ * A
        simpa only [Matrix.mul_assoc] using congrArg (Aᴴ * ·) pi,
        by simp [IsSelfAdjoint, star_mul]⟩
      have b := gram.norm_le _; rw [CStarRing.norm_star_mul_self] at b
      nlinarith [sq_nonneg (‖A‖ - 1)]
    refine ⟨mem_spectrum_iff_isRoot_charpoly.mp ((spectrum.zero_mem_iff ℂ).mpr singular), ?_⟩
    intro z hz
    exact (spectrum.norm_le_norm_of_mem (mem_spectrum_iff_isRoot_charpoly.mpr hz)).trans norm
  · rintro ⟨zero, disk⟩
    have spl := IsAlgClosed.splits p
    have root : (0 : ℂ) ∈ p.roots := (mem_roots hp.ne_zero).mpr zero
    let s := p.roots.erase 0
    have eq : 0 ::ₘ s = p.roots := Multiset.cons_erase root
    obtain ⟨ι, fi, de, B, u, size, pi, _, _, char⟩ := realize s (fun z hz ↦
      disk z ((mem_roots hp.ne_zero).mp (Multiset.mem_of_mem_erase hz)))
    have card : Fintype.card ι = n := by
      have a := congrArg Multiset.card eq
      simp [size, ← hd, spl.natDegree_eq_card_roots, ← a]
    let e : ι ≃ Fin n := Fintype.equivFinOfCardEq card
    let A := reindex e e B
    have cp : A.charpoly = p := by
      rw [show A.charpoly = B.charpoly from charpoly_reindex e B, char]
      conv_rhs => rw [spl.eq_prod_roots_of_monic hp, ← eq]
      simp
    refine ⟨A, ?_, ?_, cp⟩
    · change (reindex e e B) * (reindex e e B)ᴴ * reindex e e B = _
      rw [conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
        submatrix_mul_equiv, pi]; rfl
    · intro h
      have mem : (0 : ℂ) ∈ spectrum ℂ A := mem_spectrum_iff_isRoot_charpoly.mpr (cp ▸ zero)
      exact ((spectrum.zero_mem_iff ℂ).mp mem) (Unitary.isUnit_coe (U := ⟨A, h⟩))

end Matrix
