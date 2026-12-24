/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Positive metrics for simultaneous Hermitian congruence diagonalization

The metric equations are linear in the unknown matrix, even when no linear combination of
the given forms is invertible. Every positive definite feasible metric is realized by a
common congruence diagonalizer.
-/

open Module.End Submodule
open scoped ComplexOrder MatrixOrder

namespace Matrix.CongruenceMetrics

variable {m n : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev rd (d : Fin n → ℝ) : M n := diagonal (fun j ↦ (d j : ℂ))

private lemma common_basis (T : Fin m → E n →ₗ[ℂ] E n) (ht : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (E n)) (d : Fin m → Fin n → ℂ),
      ∀ i j, T i (b j) = d i j • b j := by
  classical
  let W := fun χ : Fin m → ℂ ↦ ⨅ i, eigenspace (T i) (χ i)
  -- Only tuples of actual eigenvalues can contribute a nonzero joint eigenspace.
  let J := (i : Fin m) → Eigenvalues (T i)
  let val := fun a : J ↦ fun i ↦ (a i).val
  have vin : Function.Injective val := by intro a b h; funext i; exact Subtype.ext (congrFun h i)
  have orth := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp vin
  have sp : (⨆ a : J, W (val a)) = ⊤ := by
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht (fun i j _ ↦ hc i j)]
    apply iSup_le; intro χ; change W χ ≤ _
    by_cases hz : W χ = ⊥
    · rw [hz]; exact bot_le
    · let a : J := fun i ↦ ⟨χ i, hasEigenvalue_iff.mpr (ne_bot_of_le_ne_bot hz (iInf_le _ i))⟩
      exact le_iSup (fun a : J ↦ W (val a)) a
  have internal : DirectSum.IsInternal (fun a : J ↦ W (val a)) :=
    orth.isInternal_iff.mpr (by rw [sp, top_orthogonal_eq_bot])
  have card : Module.finrank ℂ (E n) = n := finrank_euclideanSpace_fin
  let b := internal.subordinateOrthonormalBasis card orth
  let e := fun j ↦ internal.subordinateOrthonormalBasisIndex card j orth
  refine ⟨b, fun i j ↦ (e j i).val, ?_⟩; intro i j
  have h : (b j : E n) ∈ W (val (e j)) :=
    internal.subordinateOrthonormalBasis_subordinate card j orth
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp h i)

private lemma joint (A : Fin m → M n) (hh : ∀ i, (A i).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (d : Fin m → Fin n → ℝ),
      ∀ i, U.valᴴ * A i * U.val = rd (d i) := by
  let T := fun i ↦ toEuclideanLin (A i)
  have ht (i) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hh i)
  have comm (i j) : Commute (T i) (T j) := by
    change (toEuclideanLin (A i)).comp (toEuclideanLin (A j)) = _
    rw [← toLpLin_mul, (hc i j).eq, toLpLin_mul]; rfl
  obtain ⟨b, d, e⟩ := common_basis T ht comm
  let Q := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis
  let U : unitaryGroup (Fin n) ℂ :=
    ⟨Q, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have ap (i) : A i * Q = Q * diagonal (d i) := by
    ext r j; rw [mul_diagonal]; have v := congrFun (congrArg (fun y : E n ↦ y.ofLp) (e i j)) r
    change (A i *ᵥ (b j).ofLp) r = (b j).ofLp r * d i j
    simpa only [T, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm] using v
  have diag (i) : U.valᴴ * A i * U.val = diagonal (d i) := by
    change Qᴴ * A i * Q = _
    rw [Matrix.mul_assoc, ap, ← Matrix.mul_assoc, show Qᴴ * Q = 1 from U.property.1, Matrix.one_mul]
  refine ⟨U, fun i j ↦ (d i j).re, ?_⟩; intro i; rw [diag]; apply congrArg diagonal; funext j
  have hd : (diagonal (d i)).IsHermitian := diag i ▸ isHermitian_conjTranspose_mul_mul U.val (hh i)
  exact (Complex.conj_eq_iff_re.mp
    (by simpa only [diagonal_apply_eq, RCLike.star_def] using hd.apply j j)).symm

private abbrev solves (C : Fin m → M n) (X : M n) :=
  X.PosDef ∧ ∀ i j, C i * X * C j = C j * X * C i

private abbrev diagBy (C : Fin m → M n) (S : M n) :=
  IsUnit S ∧ ∃ d : Fin m → Fin n → ℝ, ∀ i, Sᴴ * C i * S = rd (d i)

private lemma factors (C : Fin m → M n) (hh : ∀ i, (C i).IsHermitian) (X : M n) :
    solves C X ↔ ∃ S : M n, diagBy C S ∧ X = S * Sᴴ := by
  constructor
  · rintro ⟨hp, eq⟩
    let R := CFC.sqrt X
    have rr : R * Rᴴ = X := by
      have herm : R.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
      rw [herm.eq, ← sq]; exact CFC.sq_sqrt X hp.posSemidef.nonneg
    have ru : IsUnit R := by
      have u := (isUnit_iff_isUnit_det X).mp hp.isUnit
      rw [← rr, det_mul, IsUnit.mul_iff] at u
      exact (isUnit_iff_isUnit_det _).mpr u.1
    let A := fun i ↦ Rᴴ * C i * R
    have ha (i) : (A i).IsHermitian := isHermitian_conjTranspose_mul_mul R (hh i)
    have mul (i j) : A i * A j = Rᴴ * (C i * X * C j) * R := by
      dsimp only [A]; rw [← rr]; simp only [Matrix.mul_assoc]
    have comm (i j) : Commute (A i) (A j) := by rw [Commute, SemiconjBy, mul i j, mul j i, eq i j]
    obtain ⟨U, d, hU⟩ := joint A ha comm
    refine ⟨R * U.val, ⟨ru.mul (Unitary.isUnit_coe (U := U)), d, ?_⟩, ?_⟩
    · intro i; rw [← hU]; dsimp only [A]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val U.valᴴ,
        show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul, rr]
  · rintro ⟨S, ⟨hu, d, ds⟩, rfl⟩
    have hstar : IsUnit Sᴴ := (isUnit_conjTranspose S).mpr hu
    refine ⟨(posSemidef_self_mul_conjTranspose S).posDef_iff_isUnit.mpr (hu.mul hstar), ?_⟩
    intro i j
    have comm : rd (d i) * rd (d j) = rd (d j) * rd (d i) := by
      simp only [rd, diagonal_mul_diagonal]; congr 1; funext k; exact mul_comm ..
    have e : Sᴴ * (C i * (S * Sᴴ) * C j) * S = Sᴴ * (C j * (S * Sᴴ) * C i) * S := by
      rw [← ds i, ← ds j] at comm; simpa only [Matrix.mul_assoc] using comm
    exact hstar.mul_right_inj.mp (hu.mul_left_inj.mp e)

/-- **Positive definite solutions of the metric equations characterize common congruence bases.**

Let $C_1,\ldots,C_m$ be complex Hermitian matrices of the same size. One invertible $S$
makes every $S^*C_iS$ real diagonal if and only if there is a positive definite $X$ satisfying

$$C_iXC_j=C_jXC_i\quad\text{for every }i,j.$$

More precisely, the set of feasible $X$ is exactly the set of products $SS^*$ of common
congruence diagonalizers. The equations are linear in $X$ and no linear combination of the
$C_i$ is assumed invertible. The matrices $C_i$ themselves need not commute.

Source: T. H. Le and T. N. Nguyen, *Simultaneous diagonalization via congruence of Hermitian
matrices: some equivalent conditions and a numerical solution*, SIAM Journal on Matrix Analysis
and Applications 43 (2022), no. 2, 882–911, [DOI](https://doi.org/10.1137/21M1390657), read in
[arXiv:2007.14034v2](https://arxiv.org/pdf/2007.14034v2#page=16), Theorem 7 (i), (iii)–(iv),
(15) and proof, p. 16, using Theorem 3, p. 5. For the simultaneous unitary diagonalization of
commuting Hermitian matrices, Le and Nguyen cite Horn and Johnson [13, Theorem 4.1.6] before
their Theorem 3, p. 5. Indices in (15) here range over the family, as in the proof.
The equality of the two sets of witnesses is made explicit here. -/
public theorem simultaneous_iff_positive_metric (C : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i, (C i).IsHermitian) :
    let diagonalizes := fun S : Matrix (Fin n) (Fin n) ℂ ↦ IsUnit S ∧
      ∃ d : Fin m → Fin n → ℝ, ∀ i, Sᴴ * C i * S = diagonal (fun j ↦ (d i j : ℂ))
    let feasible := fun X : Matrix (Fin n) (Fin n) ℂ ↦ X.PosDef ∧
      ∀ i j, C i * X * C j = C j * X * C i
    ((∃ S, diagonalizes S) ↔ ∃ X, feasible X) ∧
      ∀ X, feasible X ↔ ∃ S, diagonalizes S ∧ X = S * Sᴴ := by
  refine ⟨⟨?_, ?_⟩, factors C hC⟩
  · rintro ⟨S, hs⟩; exact ⟨_, (factors C hC _).mpr ⟨S, hs, rfl⟩⟩
  · rintro ⟨X, hX⟩; obtain ⟨S, hs, _⟩ := (factors C hC X).mp hX; exact ⟨S, hs⟩

end Matrix.CongruenceMetrics
