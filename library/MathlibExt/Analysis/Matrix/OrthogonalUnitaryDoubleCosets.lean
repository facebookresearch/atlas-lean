/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex unitaries under left and right real orthogonal transformations

The ordinary transpose, rather than the adjoint, retains the diagonal phases up to signs
and permutation. Those signs can be absorbed into a real orthogonal factor.

The adjoint product $U^*U$ of a unitary is always the identity, which is why the invariant
uses $U^\top U$. Its characteristic polynomial records multiplicities. In a phase
factorization $U=LDR^\top$ its roots are the squares of the diagonal entries of $D$, so the
choices of signs for square roots do not affect the double coset; this consequence is not
stated as a separate declaration here.
-/

open Module.End Submodule Finset Polynomial
open scoped ComplexConjugate

namespace Matrix.OrthogonalDoubleCoset

variable {n m : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev ZM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma common_basis (T : Fin m → E n →ₗ[ℝ] E n) (ht : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (E n)) (d : Fin m → Fin n → ℝ),
      ∀ i j, T i (b j) = d i j • b j := by
  classical
  let W := fun χ : Fin m → ℝ ↦ ⨅ i, eigenspace (T i) (χ i)
  -- Restrict the joint eigenspace indices to the finite product of individual spectra.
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
  have card : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let b := internal.subordinateOrthonormalBasis card orth
  let e := fun j ↦ internal.subordinateOrthonormalBasisIndex card j orth
  refine ⟨b, fun i j ↦ (e j i).val, ?_⟩; intro i j
  have h : (b j : E n) ∈ W (val (e j)) :=
    internal.subordinateOrthonormalBasis_subordinate card j orth
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp h i)

private lemma joint (A : Fin m → M n) (hh : ∀ i, (A i).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (U : unitaryGroup (Fin n) ℝ) (d : Fin m → Fin n → ℝ),
      ∀ i, U.valᴴ * A i * U.val = diagonal (d i) := by
  let T := fun i ↦ toEuclideanLin (A i)
  have ht (i) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hh i)
  have comm (i j) : Commute (T i) (T j) := by
    change (toEuclideanLin (A i)).comp (toEuclideanLin (A j)) = _
    rw [← toLpLin_mul, (hc i j).eq, toLpLin_mul]; rfl
  obtain ⟨b, d, e⟩ := common_basis T ht comm
  let Q := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  let U : unitaryGroup (Fin n) ℝ :=
    ⟨Q, (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have ap (i) : A i * Q = Q * diagonal (d i) := by
    ext r j; rw [mul_diagonal]; have v := congrFun (congrArg (fun y : E n ↦ y.ofLp) (e i j)) r
    change (A i *ᵥ (b j).ofLp) r = (b j).ofLp r * d i j
    simpa only [T, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm] using v
  have diag (i) : U.valᴴ * A i * U.val = diagonal (d i) := by
    change Qᴴ * A i * Q = _
    rw [Matrix.mul_assoc, ap, ← Matrix.mul_assoc, show Qᴴ * Q = 1 from U.property.1, Matrix.one_mul]
  exact ⟨U, d, diag⟩

private abbrev O (n : ℕ) := orthogonalGroup (Fin n) ℝ

private abbrev C : M n →+* ZM n := Complex.ofRealHom.mapMatrix

private lemma ct (A : M n) : (C A)ᵀ = C Aᵀ := rfl

private lemma cs (A : M n) : (C A)ᴴ = C Aᵀ := by ext i j; exact Complex.conj_ofReal _

private lemma cmem (Q : O n) : C Q.val ∈ unitaryGroup (Fin n) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; change (C Q.val)ᴴ * C Q.val = 1
  rw [cs, ← map_mul, show Q.valᵀ * Q.val = 1 from Q.2.1, map_one]

private def cu (Q : O n) : unitaryGroup (Fin n) ℂ := ⟨C Q.val, cmem Q⟩

private lemma comm_parts (W : ZM n) (hs : Wᵀ = W) (hu : W ∈ unitaryGroup (Fin n) ℂ) :
    Commute (W.map Complex.re) (W.map Complex.im) := by
  have sym (i j) : W j i = W i j := congrArg (fun T : ZM n ↦ T i j) hs
  have e : Wᴴ * W = W * Wᴴ := hu.1.trans hu.2.symm
  ext i j; have v := congrArg (fun T : ZM n ↦ (T i j).im) e
  simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, neg_mul, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at v
  change (∑ t, (W i t).re * (W t j).im) = (∑ t, (W i t).im * (W t j).re)
  simp only [sym i, ← sym j] at v
  linarith

private lemma sym_factor (W : ZM n) (hs : Wᵀ = W) (hu : W ∈ unitaryGroup (Fin n) ℂ) :
    ∃ (Q : O n) (w : Fin n → ℂ), (C Q.val)ᵀ * W * C Q.val = diagonal w := by
  let A := W.map Complex.re; let B := W.map Complex.im
  have hA : A.IsHermitian :=
    isHermitian_iff_isSymm.mpr (congrArg (fun T : ZM n ↦ T.map Complex.re) hs)
  have hB : B.IsHermitian :=
    isHermitian_iff_isSymm.mpr (congrArg (fun T : ZM n ↦ T.map Complex.im) hs)
  let T : Fin 2 → M n := ![A, B]
  have ht (i) : (T i).IsHermitian := by fin_cases i <;> assumption
  have comm (i j) : Commute (T i) (T j) := by
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact comm_parts W hs hu
    · exact (comm_parts W hs hu).symm
    · exact Commute.refl _
  obtain ⟨Q, d, eq⟩ := joint T ht comm
  have ca : (C Q.val)ᵀ * C A * C Q.val = C (diagonal (d 0)) := by
    rw [ct, ← map_mul, ← map_mul]; exact congrArg C (eq 0)
  have cb : (C Q.val)ᵀ * C B * C Q.val = C (diagonal (d 1)) := by
    rw [ct, ← map_mul, ← map_mul]; exact congrArg C (eq 1)
  have de : W = C A + Complex.I • C B := by
    ext i j
    exact (Complex.re_add_im (W i j)).symm.trans (by
      simp [mul_comm, Matrix.add_apply, Matrix.smul_apply, A, B, C])
  refine ⟨Q, fun j ↦ (d 0 j : ℂ) + Complex.I * (d 1 j : ℂ), ?_⟩
  rw [de, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ca, cb]
  ext i j; by_cases e : i = j
  · subst j; simp [C, Matrix.smul_apply]
  · simp [C, e]

private abbrev gram (U : ZM n) := Uᵀ * U

private lemma gramU (U : unitaryGroup (Fin n) ℂ) : gram U.val ∈ unitaryGroup (Fin n) ℂ :=
  mul_mem (transpose_mem_unitaryGroup_iff.mpr U.property) U.property

private lemma left_real (U V : unitaryGroup (Fin n) ℂ) (eq : gram U.val = gram V.val) :
    ∃ L : O n, U.val = C L.val * V.val := by
  let H := U * (star V); let P := H.val
  have uv : P * V.val = U.val := by
    change U.val * V.valᴴ * V.val = _
    rw [Matrix.mul_assoc, show V.valᴴ * V.val = 1 from V.property.1, Matrix.mul_one]
  have pp : Pᵀ * P = 1 := by
    dsimp only [gram] at eq
    rw [← uv, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P V.val] at eq
    have vtu := Unitary.isUnit_coe
      (U := (⟨V.valᵀ, transpose_mem_unitaryGroup_iff.mpr V.property⟩ : unitaryGroup (Fin n) ℂ))
    have e := vtu.mul_right_inj.mp eq
    exact (Unitary.isUnit_coe (U := V)).mul_left_inj.mp (e.trans (Matrix.one_mul V.val).symm)
  -- P is both complex orthogonal and unitary, so its transpose agrees with its adjoint.
  have realP : Pᴴ = Pᵀ :=
    (Unitary.isUnit_coe (U := H)).mul_left_inj.mp (H.property.1.trans pp.symm)
  let L := P.map Complex.re
  have lift : C L = P := by
    ext i j; exact Complex.conj_eq_iff_re.mp (congrArg (fun X : ZM n ↦ X j i) realP)
  have uL : L ∈ orthogonalGroup (Fin n) ℝ := by
    apply (mem_orthogonalGroup_iff' _ _).mpr
    have z : C (Lᵀ * L) = C 1 := by rw [map_mul, ← ct, lift, pp, map_one]
    ext i j; exact Complex.ofReal_injective (congrArg (fun X : ZM n ↦ X i j) z)
  exact ⟨⟨L, uL⟩, by change U.val = C L * V.val; rw [lift, uv]⟩

private lemma gram_mul (U V : ZM n) : gram (U * V) = Vᵀ * (gram U) * V := by
  simp only [gram, transpose_mul, Matrix.mul_assoc]

private lemma gram_diag (U : unitaryGroup (Fin n) ℂ) : ∃ (Q : O n) (w : Fin n → ℂ),
    gram (U.val * C Q.val) = diagonal w := by
  have s : (gram U.val)ᵀ = gram U.val := by
    dsimp only [gram]; simp only [transpose_mul, transpose_transpose]
  obtain ⟨Q, w, eq⟩ := sym_factor _ s (gramU U)
  exact ⟨Q, w, (gram_mul ..).trans eq⟩

private lemma norm_diag {w : Fin n → ℂ} (h : diagonal w ∈ unitaryGroup (Fin n) ℂ) :
    ∀ j, ‖w j‖ = 1 := by
  have e : (diagonal w)ᴴ * diagonal w = 1 := h.1
  intro j; have v := congrArg (fun X : ZM n ↦ X j j) e
  simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, Pi.star_apply,
    one_apply_eq] at v
  have z := congrArg norm v; rw [norm_mul, norm_star, norm_one] at z; nlinarith [norm_nonneg (w j)]

private lemma unit_diag {d : Fin n → ℂ} (h : ∀ j, ‖d j‖ = 1) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; change (diagonal d)ᴴ * diagonal d = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]; funext i
  change conj (d i) * d i = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]; norm_num

private lemma factor (U : unitaryGroup (Fin n) ℂ) : ∃ (L R : O n) (d : Fin n → ℂ),
    (∀ i, ‖d i‖ = 1) ∧ U.val = C L.val * diagonal d * (C R.val)ᵀ := by
  obtain ⟨Q, w, e⟩ := gram_diag U
  let H := U * cu Q
  have wd : diagonal w ∈ unitaryGroup (Fin n) ℂ := e ▸ gramU H
  choose d sqd using fun i ↦ IsAlgClosed.exists_pow_nat_eq (w i) (by norm_num : 0 < 2)
  have norms (i) : ‖d i‖ = 1 := by
    have z := congrArg norm (sqd i); rw [norm_pow, norm_diag wd] at z
    nlinarith [norm_nonneg (d i)]
  let D : unitaryGroup (Fin n) ℂ := ⟨diagonal d, unit_diag norms⟩
  have ge : gram H.val = gram D.val := by
    change gram (U.val * C Q.val) = (diagonal d)ᵀ * diagonal d
    rw [e, diagonal_transpose, diagonal_mul_diagonal]
    apply congrArg diagonal; funext i; exact (sqd i).symm.trans (pow_two _)
  obtain ⟨L, leq⟩ := left_real H D ge
  have qt : C Q.val * (C Q.val)ᵀ = 1 := by
    rw [ct, ← map_mul, show Q.val * Q.valᵀ = 1 from Q.property.2, map_one]
  refine ⟨L, Q, d, norms, ?_⟩; change U.val * C Q.val = C L.val * diagonal d at leq
  rw [← leq, Matrix.mul_assoc, qt, Matrix.mul_one]

private lemma match_values {u v : Fin n → ℂ} (h : (diagonal u).charpoly = (diagonal v).charpoly) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, v (σ i) = u i := by
  classical
  have roots (w : Fin n → ℂ) : (diagonal w).charpoly.roots = univ.val.map w := by
    rw [charpoly_diagonal, ← roots_multiset_prod_X_sub_C (univ.val.map w), Multiset.map_map]; rfl
  -- Equal root multisets give equally large fibers even for repeated eigenvalues.
  have counts (z : ℂ) : Fintype.card {i // u i = z} = Fintype.card {i // v i = z} := by
    have v := congrArg (Multiset.count z)
      ((roots u).symm.trans ((congrArg Polynomial.roots h).trans (roots v)))
    simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Fintype.card_subtype, eq_comm (a := z)] using v
  let e := fun z ↦ Fintype.equivOfCardEq (counts z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma perm_diag (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ) :
    ∃ Q : O n, (C Q.val)ᵀ * diagonal v * C Q.val = diagonal (fun i ↦ v (σ i)) := by
  let B := σ.permMatrix ℝ
  have b : Bᵀ * B = 1 := by
    dsimp only [B]
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  let Q : O n := star (⟨B, (mem_orthogonalGroup_iff' _ _).mpr b⟩ : O n)
  refine ⟨Q, ?_⟩
  have lift : C B = σ.permMatrix ℂ := by
    ext i j; change (((σ.toPEquiv.toMatrix i j : ℝ) : ℂ)) = _
    simp [PEquiv.toMatrix_apply]; split_ifs <;> norm_num
  change (C Bᵀ)ᵀ * diagonal v * C Bᵀ = _; rw [← ct, transpose_transpose, lift, transpose_permMatrix]
  change _ * _ * σ.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; ext i j; by_cases eq : i = j
  · subst j; simp
  · simp [eq, submatrix_apply]

private lemma char_right (U : ZM n) (Q : O n) :
    (gram (U * C Q.val)).charpoly = (gram U).charpoly := by
  have one : C Q.val * (C Q.val)ᵀ = 1 := by
    rw [ct, ← map_mul, show Q.val * Q.valᵀ = 1 from Q.property.2, map_one]
  rw [gram_mul, charpoly_mul_comm, ← Matrix.mul_assoc, one, Matrix.one_mul]

private abbrev related (U V : ZM n) := ∃ L R : O n, U = C L.val * V * C R.val

private lemma invariant (U V : unitaryGroup (Fin n) ℂ) :
    related U.val V.val ↔ (gram U.val).charpoly = (gram V.val).charpoly := by
  constructor
  · rintro ⟨L, R, e⟩
    have one : (C L.val)ᵀ * C L.val = 1 := by
      rw [ct, ← map_mul, show L.valᵀ * L.val = 1 from L.property.1, map_one]
    have le : gram (C L.val * V.val) = gram V.val := by
      rw [gram_mul]
      change V.valᵀ * ((C L.val)ᵀ * C L.val) * V.val = _
      rw [one, Matrix.mul_one]
    rw [e, char_right, le]
  · intro h
    obtain ⟨Q, u, eu⟩ := gram_diag U; obtain ⟨R, v, ev⟩ := gram_diag V
    have cp : (diagonal u).charpoly = (diagonal v).charpoly := by
      rw [← eu, ← ev, char_right, char_right, h]
    obtain ⟨σ, σeq⟩ := match_values cp
    obtain ⟨P, hp⟩ := perm_diag σ v
    let G := U * cu Q; let H := V * cu R * cu P
    have e : gram G.val = gram H.val := by
      change gram (U.val * C Q.val) = gram ((V.val * C R.val) * C P.val)
      rw [gram_mul (V.val * C R.val), ev, hp, eu, show (fun i ↦ v (σ i)) = u from funext σeq]
    obtain ⟨L, eq⟩ := left_real G H e
    let B : O n := R * P * star Q
    refine ⟨L, B, ?_⟩
    change U.val * C Q.val = C L.val * (V.val * C R.val * C P.val) at eq
    change U.val = C L.val * V.val * C (R.val * P.val * Q.valᵀ)
    rw [map_mul, map_mul, ← ct]; apply (Unitary.isUnit_coe (U := cu Q)).mul_left_inj.mp
    change U.val * C Q.val = (_ * _) * C Q.val
    have inv : (C Q.val)ᵀ * C Q.val = 1 := by
      rw [ct, ← map_mul, show Q.valᵀ * Q.val = 1 from Q.property.1, map_one]
    rw [eq]; simp only [Matrix.mul_assoc, inv, Matrix.mul_one]

/-- **The characteristic polynomial of $U^\top U$ classifies real orthogonal double cosets.**

Every complex unitary $U$ can be written as $LDR^\top$ with $L,R$ real orthogonal and
$D$ diagonal with entries of modulus one. For two unitaries $U,V$ of the same size,

$$U=LVR\text{ for real orthogonal }L,R
  \quad\Longleftrightarrow\quad \chi_{U^\top U}=\chi_{V^\top V}.$$

Here $\top$ means ordinary transpose, and $\chi_A$ is the characteristic polynomial of $A$.

Source: R. R. Tucci, *An Introduction to Cartan's KAK Decomposition for QC Programmers*,
[arXiv:quant-ph/0507171v1](https://arxiv.org/pdf/quant-ph/0507171v1#page=7), Corollary 5,
(27)–(29), p. 7. Tucci obtains the factorization from Lemma 3 and Theorem 4, p. 5, the
latter credited to Eckart and Young [10] (not read; unverified). The complete invariant
and the proof via the symmetric unitary $U^\top U$ are derived here. -/
public theorem factorization_and_charpoly_iff {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) :
    (∃ (L R : orthogonalGroup (Fin n) ℝ) (d : Fin n → ℂ), (∀ i, ‖d i‖ = 1) ∧
      U.val = L.val.map Complex.ofReal * diagonal d * (R.val.map Complex.ofReal)ᵀ) ∧
    ((∃ L R : orthogonalGroup (Fin n) ℝ,
      U.val = L.val.map Complex.ofReal * V.val * R.val.map Complex.ofReal) ↔
        (U.valᵀ * U.val).charpoly = (V.valᵀ * V.val).charpoly) := by
  exact ⟨factor U, invariant U V⟩

end Matrix.OrthogonalDoubleCoset
