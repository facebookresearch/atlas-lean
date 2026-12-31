/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.Fidelity
public import QuantumInfo.States.Pure.Qubit
import MathlibExt.LinearAlgebra.Matrix.AutonneTakagi
import MathlibExt.LinearAlgebra.Matrix.GramContraction

/-!
# Two-qubit concurrence of assistance

## i. Pure concurrence and spin flip

The concurrence of a normalized two-qubit vector is twice the absolute determinant of its
coefficient matrix. It is also the modulus of its bilinear spin form.

## ii. Maximization over ensembles

A Takagi basis for the spin form of the square-root columns gives four subnormalized kets
attaining the fidelity with the spin flip. Any other finite ensemble is obtained from those
columns through a rectangular contraction: after padding with zero columns, the adjoints have
equal Gram matrices. No positive eigenvalue is inverted, so the construction also covers
singular states. This is the maximum of average concurrence, not the minimum convex roof.
-/

noncomputable section
open Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace PhyslibExt.QuantumInfo.AssistedConcurrence

/-- The two-qubit computational basis. -/
private abbrev B := Qubit × Qubit
/-- Square matrices on the two qubits. -/
private abbrev M := Matrix B B ℂ
/-- Linear factor of the spin flip. -/
private abbrev S : M := Qubit.Y.val ⊗ₖ Qubit.Y.val

private lemma sym : Sᵀ = S := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [S, Qubit.Y, Matrix.kroneckerMap_apply, Complex.I_sq]
private lemma herm : Sᴴ = S := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [S, Qubit.Y, Matrix.kroneckerMap_apply, Complex.I_sq]
private lemma invol : S * S = 1 := by
  have h := mem_unitaryGroup_iff'.mp (kronecker_mem_unitary Qubit.Y.2 Qubit.Y.2)
  change Sᴴ * S = 1 at h; rwa [herm] at h

/-- **Two-qubit spin flip.** Conjugate the density matrix entrywise in the computational basis,
then multiply on both sides by $S=\sigma_y\otimes\sigma_y$.

Source: T. Laustsen, F. Verstraete and S. J. van Enk, *Local vs. joint measurements for the
entanglement of assistance*, Quantum Inf. Comput. 3 (2003), no. 1, 64–83,
[DOI](https://doi.org/10.26421/QIC3.1-6), read in arXiv:quant-ph/0206192v2,
[Eq. (7), p. 4](https://arxiv.org/pdf/quant-ph/0206192v2#page=4),
as attributed there to Hill and Wootters [5] and Wootters [6] (not read). -/
public def spinFlip (ρ : MState (Qubit × Qubit)) : MState (Qubit × Qubit) := by
  let A := S * ρ.mᵀ * Sᴴ
  have h : A.PosSemidef := ρ.psd.transpose.mul_mul_conjTranspose_same S
  refine ⟨⟨A, h.1⟩, HermitianMat.zero_le_iff.mpr h, ?_⟩
  change A.trace.re = 1; dsimp only [A]
  rw [trace_mul_cycle, herm, invol, one_mul, trace_transpose, ρ.tr']; rfl

private lemma flip_mat (ρ : MState B) : (spinFlip ρ).m = S * ρ.mᵀ * S := by
  change S * ρ.mᵀ * Sᴴ = _; rw [herm]

/-- **Spin-flipped density matrix.** In the computational basis, the density matrix of the spin
flip is $S\overline{\rho}S$, with $S=\sigma_y\otimes\sigma_y$ and entrywise complex conjugation.

Source: T. Laustsen, F. Verstraete and S. J. van Enk, *Local vs. joint measurements for the
entanglement of assistance*, Quantum Inf. Comput. 3 (2003), no. 1, 64–83,
[DOI](https://doi.org/10.26421/QIC3.1-6), read in arXiv:quant-ph/0206192v2,
[Eq. (7), p. 4](https://arxiv.org/pdf/quant-ph/0206192v2#page=4),
as attributed there to Hill and Wootters [5] and Wootters [6] (not read). -/
public lemma spinFlip_matrix (ρ : MState (Qubit × Qubit)) :
    let S := Qubit.Y.val ⊗ₖ Qubit.Y.val
    (spinFlip ρ).m = S * ρ.m.map (starRingEnd ℂ) * S := by
  dsimp only; rw [flip_mat]; have e : ρ.mᵀ = ρ.m.map (starRingEnd ℂ) := by
    ext i j; exact (congrFun₂ ρ.M.H.eq j i).symm
  rw [e]

/-- **Concurrence of a pure two-qubit state.** For coefficients $a,b,c,d$ in computational
order, the concurrence is $2|ad-bc|$.

Source: T. Laustsen, F. Verstraete and S. J. van Enk, *Local vs. joint measurements for the
entanglement of assistance*, Quantum Inf. Comput. 3 (2003), no. 1, 64–83,
[DOI](https://doi.org/10.26421/QIC3.1-6), read in arXiv:quant-ph/0206192v2,
[Eq. (8), p. 4](https://arxiv.org/pdf/quant-ph/0206192v2#page=4),
as attributed there to Hill and Wootters [5] and Wootters [6] (not read). -/
@[expose] public def pureConcurrence (u : Ket (Qubit × Qubit)) : ℝ :=
  2 * ‖u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0)‖

/-- Bilinear spin form on an unnormalized amplitude vector. -/
private def form (x : B → ℂ) := x ⬝ᵥ (S *ᵥ x)
private lemma form_det (x : B → ℂ) : form x = -2 * (x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)) := by
  norm_num [form, dotProduct, mulVec, S, Qubit.Y, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.I_sq]; ring
private lemma form_pure (u : Ket B) : ‖form u.vec‖ = pureConcurrence u := by
  rw [form_det, norm_mul]; norm_num [pureConcurrence, Ket.apply]
private lemma form_smul (c : ℂ) (x : B → ℂ) : form (c • x) = c ^ 2 * form x := by
  simp [form_det, Pi.smul_apply, smul_eq_mul]; ring

/-- The symmetric spin form on the columns of a matrix. -/
private abbrev spinGram {κ : Type*} (X : Matrix B κ ℂ) := Xᵀ * S * X
private lemma spinGram_diag {κ : Type*} (X : Matrix B κ ℂ) (i : κ) :
    spinGram X i i = form (X.col i) := mul_mul_apply ..

-- Transport the finite-dimensional Takagi factorization to the two-qubit indices. The columns
-- of U diagonalize by congruence, not by similarity.
private lemma takagi (A : M) (hs : A.IsSymm) : ∃ (U : unitaryGroup B ℂ) (s : B → ℝ),
    (∀ i, 0 ≤ s i) ∧ U.valᵀ * A * U.val = diagonal (fun i ↦ (s i : ℂ)) := by
  let e := Fintype.equivFin B
  let C := A.submatrix e.symm e.symm
  obtain ⟨V, hV⟩ := Matrix.exists_autonne_takagi C (hs.submatrix _)
  let W := V.val.submatrix e e
  let s (i : B) := C.toEuclideanLin.singularValues (e i)
  have de : A = W * diagonal (fun i ↦ (s i : ℂ)) * Wᵀ := by
    have h := congrArg (fun N ↦ N.submatrix e e) hV
    have diag : diagonal (fun i ↦ (s i : ℂ)) = (diagonal (fun i : Fin (Fintype.card B) ↦
        (C.toEuclideanLin.singularValues i : ℂ))).submatrix e e := by
      rw [submatrix_diagonal_equiv]; rfl
    rw [diag]; change _ = W * _ * (V.valᵀ.submatrix e e)
    unfold W; rw [submatrix_mul_equiv _ _ e e e, submatrix_mul_equiv _ _ e e e]
    simpa only [C, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using h
  have wu : W ∈ unitaryGroup B ℂ := submatrix_equiv_mem_unitary.mpr V.2
  let U := UnitaryGroup.map_star (⟨W, wu⟩ : unitaryGroup B ℂ)
  have l : U.valᵀ * W = 1 := mem_unitaryGroup_iff'.mp wu
  have r : Wᵀ * U.val = 1 := by
    have e : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
    have tr : U.valᴴ = Wᵀ := by ext i j; simp [U, conjTranspose_apply]
    rwa [tr] at e
  refine ⟨U, s, fun i ↦ C.toEuclideanLin.singularValues_nonneg _, ?_⟩
  rw [de]; calc _ = (U.valᵀ * W) * diagonal (fun i ↦ (s i : ℂ)) * (Wᵀ * U.val) := by
                      simp only [Matrix.mul_assoc]
                 _ = _ := by rw [l, r, one_mul, mul_one]

private lemma gram_square {κ : Type*} [Fintype κ] (ρ : MState B) (X : Matrix B κ ℂ)
    (hx : X * Xᴴ = ρ.m) : (spinGram X)ᴴ * spinGram X = Xᴴ * (spinFlip ρ).m * X := by
  rw [flip_mat, ← hx]; simp only [spinGram, conjTranspose_mul, herm, transpose_mul]
  change (Xᴴ * (S * (Xᴴ)ᵀ)) * (Xᵀ * S * X) = Xᴴ * (S * ((Xᴴ)ᵀ * Xᵀ) * S) * X
  simp only [Matrix.mul_assoc]

private lemma canonical (ρ : MState B) : ∃ (Z : M) (s : B → ℝ), Z * Zᴴ = ρ.m ∧
    spinGram Z = diagonal (fun i ↦ (s i : ℂ)) ∧ (∀ i, 0 ≤ s i) ∧
    ∑ i, s i = ρ.fidelity (spinFlip ρ) := by
  let R := ρ.M.sqrt.mat
  have hR : Rᴴ = R := ρ.M.sqrt.H
  have rr : R * R = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  have symR : (spinGram R).IsSymm := by
    change (Rᵀ * S * R)ᵀ = _
    rw [transpose_mul, transpose_mul, sym, transpose_transpose, ← Matrix.mul_assoc]
  obtain ⟨U, s, hs, hU⟩ := takagi _ symR
  let Z := R * U.val
  have uu : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
  have fact : Z * Zᴴ = ρ.m := by simp only [Z, conjTranspose_mul, hR, Matrix.mul_assoc,
    ← Matrix.mul_assoc U.val U.valᴴ R, uu, one_mul, rr]
  let D := diagonal (fun i ↦ (s i : ℂ))
  have diag : spinGram Z = D := by
    change (R * U.val)ᵀ * S * (R * U.val) = _
    rw [transpose_mul]; simpa only [Matrix.mul_assoc] using hU
  refine ⟨Z, s, fact, diag, hs, ?_⟩
  have dp : D.PosSemidef := PosSemidef.diagonal (fun i ↦ by
    change (0 : ℂ) ≤ (s i : ℂ); exact_mod_cast hs i)
  let A : M := (spinFlip ρ).M.sqrt.mat
  have gram : Dᴴ * D = (A * Z)ᴴ * (A * Z) := by
    have sq : A * A = (spinFlip ρ).m := HermitianMat.sqrt_sq (spinFlip ρ).nonneg
    rw [← diag, gram_square ρ Z fact, conjTranspose_mul A Z,
      show Aᴴ = A from (spinFlip ρ).M.sqrt.H, ← Matrix.mul_assoc (Zᴴ * A),
      Matrix.mul_assoc Zᴴ A A, sq]
  have eq : D.traceNorm = (A * Z).traceNorm := by unfold traceNorm; rw [gram]
  have tr := congrArg Complex.re dp.traceNorm_eq_trace
  change D.traceNorm = D.trace.re at tr
  rw [MState.fidelity_eq_traceNorm_sqrt_mul_sqrt, ← traceNorm_isometry_right (u := U.valᴴ),
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← eq, tr]
  · simp [D, Matrix.trace]
  · unfold Matrix.Isometry
    rw [conjTranspose_conjTranspose, uu]
    congr!

private lemma compare {κ : Type*} [Fintype κ] (Z : M) (X : Matrix B κ ℂ)
    (h : Z * Zᴴ = X * Xᴴ) : ∃ C : Matrix B κ ℂ, X = Z * C ∧ ∀ i, ∑ j, ‖C i j‖ ^ 2 ≤ 1 := by
  let u i := toLp 2 (Z i)
  let v i := toLp 2 (X i)
  have hg : gram ℂ u = gram ℂ v := by
    ext i j
    simp only [gram_apply, u, v, inner_matrix_row_row, h]
  obtain ⟨T, hT, act⟩ := (posSemidef_gram_sub_gram_iff_exists_contraction (K := ℂ) u v).mp
    (by rw [hg, sub_self]; exact PosSemidef.zero)
  let e := EuclideanSpace.basisFun B ℂ
  refine ⟨of fun i j ↦ T (e i) j, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · have row := congrArg (fun z ↦ EuclideanSpace.projₗ j (T z)) (e.sum_repr (u i))
    simp only [map_sum, map_smul, act, smul_eq_mul] at row
    exact row.symm
  · have hTi := T.le_of_opNorm_le hT (e i)
    rw [one_mul, e.norm_eq_one] at hTi
    simpa only [of_apply, PiLp.norm_sq_eq_of_L2, one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hTi 2

private lemma upper {κ : Type*} [Fintype κ] (Z : M) (X : Matrix B κ ℂ)
    (h : Z * Zᴴ = X * Xᴴ) (s : B → ℝ) (hs : ∀ i, 0 ≤ s i)
    (diag : spinGram Z = diagonal (fun i ↦ (s i : ℂ))) : ∑ i, ‖form (X.col i)‖ ≤ ∑ i, s i := by
  obtain ⟨C, rfl, rows⟩ := compare Z X h
  have d : spinGram (Z * C) = Cᵀ * diagonal (fun i ↦ (s i : ℂ)) * C := by
    rw [← diag]; simp only [spinGram, transpose_mul, Matrix.mul_assoc]
  calc _ = ∑ j, ‖∑ i, C i j * (s i : ℂ) * C i j‖ := by
             apply Finset.sum_congr rfl; intro j _; rw [← spinGram_diag, d, Matrix.mul_apply]
             simp [Matrix.mul_diagonal]
       _ ≤ ∑ j, ∑ i, s i * ‖C i j‖ ^ 2 := by
             apply Finset.sum_le_sum; intro j _
             refine (norm_sum_le ..).trans_eq ?_; apply Finset.sum_congr rfl; intro i _
             rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i)]
             ring
       _ = ∑ i, s i * ∑ j, ‖C i j‖ ^ 2 := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
       _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hs i) (rows i)

/-- **Attainable mean concurrence.** A number is attainable when it is the average pure
concurrence of a finite ensemble of normalized kets whose density matrices average to $\rho$.
The probabilities are nonnegative and sum to one.

Source: T. Laustsen, F. Verstraete and S. J. van Enk, *Local vs. joint measurements for the
entanglement of assistance*, Quantum Inf. Comput. 3 (2003), no. 1, 64–83,
[DOI](https://doi.org/10.26421/QIC3.1-6), read in arXiv:quant-ph/0206192v2,
[Eq. (9), p. 4](https://arxiv.org/pdf/quant-ph/0206192v2#page=4). -/
@[expose] public def attainable (ρ : MState (Qubit × Qubit)) : Set ℝ :=
  {c | ∃ (n : ℕ) (p : Fin n → ℝ) (u : Fin n → Ket (Qubit × Qubit)), (∀ i, 0 ≤ p i) ∧
    ∑ i, p i = 1 ∧ ρ.m = ∑ i, p i • (MState.pure (u i)).m ∧ c = ∑ i, p i * pureConcurrence (u i)}

private lemma columns {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (u : κ → Ket B) :
    let X : Matrix B κ ℂ := of fun a i ↦ (Real.sqrt (p i) : ℂ) * u i a
    X * Xᴴ = ∑ i, p i • (MState.pure (u i)).m ∧
    ∀ i, ‖form (X.col i)‖ = p i * pureConcurrence (u i) := by
  dsimp only; constructor
  · ext a b; simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply,
      conjTranspose_apply, of_apply, star_mul', Complex.real_smul]
    apply Finset.sum_congr rfl; intro i _
    have sq : (↑(Real.sqrt (p i)) : ℂ) ^ 2 = p i := by exact_mod_cast Real.sq_sqrt (hp i)
    rw [← sq, show star (↑(Real.sqrt (p i)) : ℂ) = ↑(Real.sqrt (p i)) from Complex.conj_ofReal _]
    change _ = _ * ((u i) a * star ((u i) b)); ring
  · intro i; change ‖form ((Real.sqrt (p i) : ℂ) • (u i).vec)‖ = _
    rw [form_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i), form_pure]

private lemma normalized (x : B → ℂ) :
    ∃ (p : ℝ) (u : Ket B), 0 ≤ p ∧ x = (Real.sqrt p : ℂ) • u.vec := by
  classical
  by_cases z : x = 0
  · exact ⟨0, Ket.MES Qubit, le_rfl, by simp [z]⟩
  · have ne : ∃ i, x i ≠ 0 := by by_contra! h; exact z (funext h)
    let p := ∑ i, ‖x i‖ ^ 2
    have hp : 0 < p := Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      (by obtain ⟨i, hi⟩ := ne; exact ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩)
    refine ⟨p, Ket.normalize x ne, hp.le, ?_⟩
    funext i; change x i = (Real.sqrt p : ℂ) * (x i / (Real.sqrt p : ℂ))
    field_simp [show (Real.sqrt p : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hp).ne']

/-- **Two-qubit concurrence of assistance.** The largest average pure concurrence over all
finite ensembles of a two-qubit density state is the unsquared fidelity of the state with its
spin flip: $\operatorname{tr}\sqrt{\sqrt{\rho}\,\widetilde{\rho}\,\sqrt{\rho}}$. The maximum is
attained, including for singular density matrices.

Source: T. Laustsen, F. Verstraete and S. J. van Enk, *Local vs. joint measurements for the
entanglement of assistance*, Quantum Inf. Comput. 3 (2003), no. 1, 64–83,
[DOI](https://doi.org/10.26421/QIC3.1-6), read in arXiv:quant-ph/0206192v2,
[Eq. (12), p. 5](https://arxiv.org/pdf/quant-ph/0206192v2#page=5).
They attribute this equality to C. A. Fuchs [13] (unpublished notes, not read). Equations
(6)–(10), p. 4, define the quantities and give the attaining ensemble attributed to Wootters [6];
Eqs. (20)–(24), p. 6, give the Takagi construction. -/
public theorem isGreatest_average (ρ : MState (Qubit × Qubit)) :
    IsGreatest (attainable ρ) (ρ.fidelity (spinFlip ρ)) := by
  obtain ⟨Z, s, fact, diag, hs, value⟩ := canonical ρ
  constructor
  · choose p u hp he using fun i ↦ normalized (Z.col i)
    let W : M := of fun a i ↦ (Real.sqrt (p i) : ℂ) * u i a
    have w : Z = W := Matrix.ext fun a i ↦ congrFun (he i) a
    obtain ⟨cm, cv⟩ := columns p hp u
    change W * Wᴴ = _ at cm; rw [← w] at cm; rw [fact] at cm
    have sum : ∑ i, p i = 1 := by
      have t := congrArg (fun X : M ↦ X.trace.re) cm
      simpa only [trace_sum, Complex.re_sum, trace_smul, MState.tr', Complex.real_smul, mul_one,
        Complex.ofReal_re, Complex.one_re] using t.symm
    have mean : ρ.fidelity (spinFlip ρ) = ∑ i, p i * pureConcurrence (u i) := by
      rw [← value]; apply Finset.sum_congr rfl; intro i _
      have e := cv i; change ‖form (W.col i)‖ = _ at e; rw [← w, ← spinGram_diag, diag] at e
      simpa [abs_of_nonneg (hs i)] using e
    let e := (Fintype.equivFin B).symm
    exact ⟨_, p ∘ e, u ∘ e, fun i ↦ hp _, (e.sum_comp p).trans sum,
      cm.trans (e.sum_comp (fun i ↦ p i • (MState.pure (u i)).m)).symm,
      mean.trans (e.sum_comp (fun i ↦ p i * pureConcurrence (u i))).symm⟩
  · rintro v ⟨n, p, u, hp, _, cm, rfl⟩
    let X : Matrix B (Fin n) ℂ := of fun a i ↦ (Real.sqrt (p i) : ℂ) * u i a
    have c := columns p hp u; change X * Xᴴ = _ ∧ _ at c
    have h := upper Z X (fact.trans (cm.trans c.1.symm)) s hs diag
    rw [← value]; exact (Finset.sum_congr rfl (fun i _ ↦ (c.2 i).symm)).trans_le h

end PhyslibExt.QuantumInfo.AssistedConcurrence
