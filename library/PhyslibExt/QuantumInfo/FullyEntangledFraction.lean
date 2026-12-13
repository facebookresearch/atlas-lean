/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import MathlibExt.Analysis.QuaternionRotationSurjective
import MathlibExt.LinearAlgebra.Matrix.RealSVD
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fully entangled fraction of a two-qubit state

## i. The maximization problem

We optimize the overlap with a maximally entangled pure ket. This does not allow a noisy
preprocessing channel on the given state.

## ii. Orientation

The normalized Bell ket $|\Phi^+\rangle$ has Pauli correlations $(1,-1,1)$. Hence its local-unitary
orbit has
improper orthogonal correlation matrices. The unit-quaternion rotation action realizes every
proper rotation. In the resulting trace maximization the orientation constraint subtracts twice
the smallest singular value when the correlation determinant is positive, and nothing when it
is zero.
-/

noncomputable section
open Matrix QuaternionRotation
open scoped Matrix Kronecker Quaternion ComplexOrder

namespace PhyslibExt.QuantumInfo.FullyEntangledFraction

/-- A qubit index. -/
private abbrev Q := Fin 2
/-- Pauli coordinate index. -/
private abbrev I3 := Fin 3
/-- The two-qubit computational basis. -/
private abbrev B := Q × Q
/-- Real correlation matrices. -/
private abbrev M := Matrix I3 I3 ℝ
/-- The three Pauli matrices, in $X,Y,Z$ order. -/
private abbrev σ : I3 → Matrix Q Q ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
/-- Signature of the normalized Bell ket. -/
private abbrev signs : I3 → ℝ := ![1, -1, 1]
/-- Bell correlation matrix. -/
private abbrev J : M := diagonal signs
/-- The unnormalized real trace pairing. -/
private def pairing (T O : M) : ℝ := (Tᵀ * O).trace

/-- **Two-qubit Pauli correlation matrix.** In $X,Y,Z$ order, the real matrix has entries
$T_{ij}=\operatorname{tr}(\rho(\sigma_i\otimes\sigma_j))$. The trace is real because both
factors are Hermitian.

Source: P. Badziąg, M. Horodecki, P. Horodecki and R. Horodecki, *Local environment can enhance
fidelity of quantum teleportation*, [DOI](https://doi.org/10.1103/PhysRevA.62.012311), read in
arXiv:quant-ph/9912098v1,
[Sec. IV.A, Eqs. (21)–(23), p. 5](https://arxiv.org/pdf/quant-ph/9912098v1#page=5). -/
@[expose] public def correlationMatrix (ρ : MState (Qubit × Qubit)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
  of fun i j ↦ (ρ.m * (s i ⊗ₖ s j)).trace.re

/-- A complex matrix model of quaternions, sending $i,j,k$ to $-iX,-iY,-iZ$. -/
private def rep (q : ℍ) : Matrix Q Q ℂ :=
  !![(q.re : ℂ) - q.imK * Complex.I, -(q.imJ : ℂ) - q.imI * Complex.I;
     (q.imJ : ℂ) - q.imI * Complex.I, (q.re : ℂ) + q.imK * Complex.I]

private lemma rep_mul (p q : ℍ) : rep (p * q) = rep p * rep q := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rep, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring
private lemma rep_star (q : ℍ) : rep (star q) = (rep q)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rep, conjTranspose_apply]
private lemma rep_one : rep 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [rep, Matrix.one_apply]
private lemma rep_inj : Function.Injective rep := by
  intro x y h
  have e := congrFun₂ h (0 : Q) (0 : Q); have f := congrFun₂ h (0 : Q) (1 : Q)
  have a := congrArg Complex.re e; have b := congrArg Complex.im e
  have c := congrArg Complex.re f; have d := congrArg Complex.im f
  apply Quaternion.ext x y
  · simpa [rep, Complex.mul_re, Complex.mul_im] using a
  · simpa [rep, Complex.mul_re, Complex.mul_im] using d
  · simpa [rep, Complex.mul_re, Complex.mul_im] using c
  · simpa [rep, Complex.mul_re, Complex.mul_im] using b
private lemma rep_unit (q : unitary ℍ) : rep q ∈ unitaryGroup Q ℂ := by
  rw [mem_unitaryGroup_iff]; change rep q * (rep q)ᴴ = 1
  rw [← rep_star, ← rep_mul, q.2.2, rep_one]

-- Absorb the global phase of an arbitrary unitary. A determinant-one qubit unitary has
-- the form [[a,b],[-conj b,conj a]] and is precisely a unit quaternion in this model.
private lemma lift_unit (U : unitaryGroup Q ℂ) : ∃ (q : unitary ℍ) (z : ℂ),
    z * star z = 1 ∧ U.val = z • rep q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det zero_lt_two
  have zn : ‖z‖ = 1 := by
    have e := congrArg norm hz
    have d := CStarRing.norm_coe_unitary (⟨U.val.det, det_of_mem_unitary U.2⟩ : unitary ℂ)
    change ‖U.val.det‖ = 1 at d; rw [norm_pow, d] at e; nlinarith [norm_nonneg z]
  have zc : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zn]; norm_num
  have nz : z ≠ 0 := fun e ↦ by simp [e] at zn
  let W := z⁻¹ • U.val
  have det : W.det = 1 := by simp [W, ← hz, nz]
  have unit : W * Wᴴ = 1 := by
    dsimp only [W]; rw [conjTranspose_smul, star_inv₀, Matrix.smul_mul, Matrix.mul_smul,
      show U.val * U.valᴴ = 1 from mem_unitaryGroup_iff.mp U.2, smul_smul,
      ← mul_inv, zc, inv_one, one_smul]
  have adj : Wᴴ = W.adjugate := by
    have h : W * W.adjugate = 1 := by rw [Matrix.mul_adjugate, det, one_smul]
    calc Wᴴ = Wᴴ * (W * W.adjugate) := by rw [h, mul_one]
         _ = W.adjugate := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp unit, one_mul]
  have e : (starRingEnd ℂ) (W 0 0) = W 1 1 := by
    simpa [Matrix.adjugate_fin_two, conjTranspose_apply] using congrFun₂ adj (0 : Q) (0 : Q)
  have f : (starRingEnd ℂ) (W 0 1) = -W 1 0 := by
    simpa [Matrix.adjugate_fin_two, conjTranspose_apply] using congrFun₂ adj (1 : Q) (0 : Q)
  let q : ℍ := ⟨(W 0 0).re, -(W 0 1).im, -(W 0 1).re, -(W 0 0).im⟩
  have eq : rep q = W := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [rep, q, ← e, ← neg_eq_iff_eq_neg.mpr f, Complex.mul_re, Complex.mul_im]
  have qu : q ∈ unitary ℍ := by
    constructor <;> apply rep_inj <;> rw [rep_mul, rep_star, eq, rep_one]
    · exact mul_eq_one_comm.mp unit
    · exact unit
  exact ⟨⟨q, qu⟩, z, zc, by
    change U.val = z • rep q; rw [eq, smul_smul, mul_inv_cancel₀ nz, one_smul]⟩

private lemma det_pm {K : M} (k : K ∈ orthogonalGroup I3 ℝ) : K.det = 1 ∨ K.det = -1 := by
  have e := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp k)
  rw [det_mul, det_transpose, det_one] at e; exact mul_self_eq_one_iff.mp e
private lemma J_orth : J ∈ orthogonalGroup I3 ℝ := by
  rw [mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [J, signs, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, Matrix.one_apply]
private lemma J_det : J.det = -1 := by simp [J, signs, det_diagonal, Fin.prod_univ_three]
private lemma row_bound {K : M} (k : K ∈ orthogonalGroup I3 ℝ) (i : I3) : K i i ≤ 1 := by
  have e := congrFun₂ ((mem_orthogonalGroup_iff _ _).mp k) i i
  change ∑ j, K i j * K i j = _ at e; rw [Matrix.one_apply_eq] at e
  have le := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ K i j * K i j)
    (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [le]

-- The trace of an improper orthogonal 3-by-3 matrix is at most one. Indeed its negative is
-- a rotation by a unit quaternion, and that rotation has trace four times its real part squared
-- minus one.
private lemma trace_bound {K : M} (k : K ∈ orthogonalGroup I3 ℝ)
    (neg : K.det = -1) : K.trace ≤ 1 := by
  have so : -K ∈ specialOrthogonalGroup I3 ℝ := by
    rw [mem_specialOrthogonalGroup_iff]
    exact ⟨by simpa [mem_orthogonalGroup_iff, transpose_neg] using k,
      by norm_num [det_neg, neg]⟩
  obtain ⟨q, hq⟩ := unitaryHomSpecialOrthogonalGroup_surjective ⟨-K, so⟩
  have e := congrArg (fun V : specialOrthogonalGroup I3 ℝ ↦ V.val.trace) hq
  change (rotMatrix q).trace = (-K).trace at e
  have n := congrArg (fun v : ℍ ↦ v.re) q.2.1
  change (star (q : ℍ) * (q : ℍ)).re = 1 at n
  simp [rotMatrix, imCoords, imBasis, Matrix.trace, Fin.sum_univ_three] at e
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at n
  change ∑ i, K i i ≤ 1; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (q : ℍ).re]

private lemma best {T L V : M} {s : I3 → ℝ} (hl : L ∈ orthogonalGroup I3 ℝ)
    (hv : V ∈ orthogonalGroup I3 ℝ) (hs : ∀ i, 0 ≤ s i) (ord : Antitone s)
    (svd : T = L * diagonal s * Vᵀ) : IsGreatest {v | ∃ O : M, O ∈ orthogonalGroup I3 ℝ ∧
      O.det = -1 ∧ v = pairing T O} (s 0 + s 1 + (if T.det ≤ 0 then s 2 else -(s 2))) := by
  let δ := -(L.det * V.det)
  let Z : M := diagonal ![1, 1, δ]
  have pm : δ = 1 ∨ δ = -1 := by
    rcases det_pm hl with l | l <;> rcases det_pm hv with v | v <;> simp [δ, l, v]
  have zz : Z ∈ orthogonalGroup I3 ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      rcases pm with p | p <;>
        norm_num [Z, p, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, Matrix.one_apply]
  have zd : Z.det = δ := by simp [Z, det_diagonal, Fin.prod_univ_three]
  have reduce (O : M) : pairing T O = ∑ i, s i * (Lᵀ * O * V) i i := by
    unfold pairing; rw [svd, transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose]
    calc _ = (V * (diagonal s * (Lᵀ * O))).trace := by simp only [Matrix.mul_assoc]
         _ = (diagonal s * (Lᵀ * O * V)).trace := by
           rw [trace_mul_comm V]; simp only [Matrix.mul_assoc]
         _ = _ := by simp [Matrix.trace, Matrix.diagonal_mul]
  have detT : T.det = L.det * V.det * (s 0 * s 1 * s 2) := by
    simp [svd, det_mul, det_diagonal, Fin.prod_univ_three]; ring
  have sign : δ * s 2 = (if T.det ≤ 0 then s 2 else -(s 2)) := by
    by_cases z : s 2 = 0; · simp [z]
    have p := lt_of_le_of_ne (hs 2) (Ne.symm z)
    have p1 := p.trans_le (ord (by decide : (1 : I3) ≤ 2))
    have p0 := p1.trans_le (ord (by decide : (0 : I3) ≤ 1)); have pp := mul_pos (mul_pos p0 p1) p
    rcases det_pm hl with l | l <;> rcases det_pm hv with v | v <;>
      simp [δ, detT, l, v, pp.le, not_le.mpr pp]
  rw [← sign]; constructor
  · refine ⟨L * Z * Vᵀ, mul_mem (mul_mem hl zz) (transpose_mem_unitaryGroup_iff.mpr hv), ?_, ?_⟩
    · rw [det_mul, det_mul, det_transpose, zd]
      rcases det_pm hl with l | l <;> rcases det_pm hv with v | v <;> norm_num [δ, l, v]
    · rw [reduce]; have a := (mem_orthogonalGroup_iff' _ _).mp hl
      have b := (mem_orthogonalGroup_iff' _ _).mp hv
      have id : Lᵀ * (L * Z * Vᵀ) * V = Z := by
        calc _ = (Lᵀ * L) * Z * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
             _ = _ := by rw [a, b, one_mul, mul_one]
      rw [id]; simp [Z, Fin.sum_univ_three, mul_comm]
  · rintro v ⟨O, ho, od, rfl⟩; rw [reduce, Fin.sum_univ_three]; let K := Lᵀ * O * V
    have hk : K ∈ orthogonalGroup I3 ℝ :=
      mul_mem (mul_mem (transpose_mem_unitaryGroup_iff.mpr hl) ho) hv
    have a := row_bound hk 0; have b := row_bound hk 1; have c := row_bound hk 2
    change s 0 * K 0 0 + s 1 * K 1 1 + s 2 * K 2 2 ≤ _; rcases pm with pos | neg
    · rw [pos, one_mul]; nlinarith [mul_nonneg (hs 0) (sub_nonneg.mpr a),
        mul_nonneg (hs 1) (sub_nonneg.mpr b), mul_nonneg (hs 2) (sub_nonneg.mpr c)]
    · have det : K.det = -1 := by simp [K, det_mul, od]; dsimp [δ] at neg; linarith
      have tr := trace_bound hk det; change ∑ i, K i i ≤ 1 at tr; rw [Fin.sum_univ_three] at tr
      rw [neg, neg_one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr (ord (by decide : (0 : I3) ≤ 2))) (sub_nonneg.mpr a),
        mul_nonneg (sub_nonneg.mpr (ord (by decide : (1 : I3) ≤ 2))) (sub_nonneg.mpr b),
        mul_nonneg (hs 2) (sub_nonneg.mpr tr)]

-- Identify the ordered SVD entries with the singular values of the Euclidean linear map.
private lemma singular_value_of_svd {T L V : M} {s : I3 → ℝ}
    (hl : L ∈ orthogonalGroup I3 ℝ) (hv : V ∈ orthogonalGroup I3 ℝ)
    (hs : ∀ i, 0 ≤ s i) (ord : Antitone s) (h : T = L * diagonal s * Vᵀ) (i : I3) :
    T.toEuclideanLin.singularValues i = s i := by
  let f := T.toEuclideanLin; let G := f.adjoint ∘ₗ f
  let t (j : I3) := s j ^ 2
  have u := (mem_orthogonalGroup_iff' _ _).mp hl
  have v := (mem_orthogonalGroup_iff' _ _).mp hv
  have gram : Tᵀ * T = V * diagonal t * Vᵀ := by
    rw [h, transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose]
    calc _ = V * diagonal s * (Lᵀ * L) * diagonal s * Vᵀ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [u, mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]; simp [t, pow_two]
  have cp : G.charpoly = (diagonal t).charpoly := by
    have e : G = (Tᵀ * T).toEuclideanLin := by
      change T.toEuclideanLin.adjoint ∘ₗ T.toEuclideanLin = _
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (Matrix.toLpLin_mul_same 2 Tᵀ T).symm
    rw [e, toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, gram, charpoly_mul_comm,
      ← Matrix.mul_assoc Vᵀ V, v, one_mul]
  have roots : G.charpoly.roots = Finset.univ.val.map t := by
    rw [cp, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]; simp
  have vals := f.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have eq := vals.symm.trans roots
  simp only [Fin.univ_val_map] at eq
  have sorted : Antitone t := fun _ _ le ↦ pow_le_pow_left₀ (hs _) (ord le) _
  have e := List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp eq).eq_of_sortedGE
    (f.isSymmetric_adjoint_comp_self.eigenvalues_antitone finrank_euclideanSpace_fin).sortedGE_ofFn
    sorted.sortedGE_ofFn)
  have sq := f.sq_singularValues_fin finrank_euclideanSpace_fin i; rw [congrFun e i] at sq
  exact (sq_eq_sq₀ (f.singularValues_nonneg _) (hs _)).mp sq

/-- Computational Bell normalization. -/
private abbrev c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
private lemma c_square : c * star c = (2 : ℂ)⁻¹ := by
  have sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change _ * (starRingEnd ℂ) _ = _; rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← pow_two, sq]

private lemma uniform_mat : (MState.uniform (d := Q)).m = (2 : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  ext i j; change (diagonal _ : Matrix Q Q ℂ) i j = _
  fin_cases i <;> fin_cases j <;> norm_num [ProbDistribution.uniform, Matrix.one_apply,
    Matrix.smul_apply, ProbDistribution.mk', ProbDistribution.funlike_apply, Q]

private lemma marginal (ψ : Ket B) :
    (MState.pure ψ).traceRight.m = (of fun a b ↦ ψ (a, b)) * (of fun a b ↦ ψ (a, b))ᴴ := by
  ext i j; change (∑ k : Q, (MState.pure ψ).m (i, k) (j, k)) = _
  simp [MState.pure_apply, Matrix.mul_apply]

private lemma tr_gram (A : Matrix Q Q ℂ) : (A * Aᴴ).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    -Complex.ofReal_pow]

private lemma amps_gram (U : unitaryGroup Q ℂ) :
    (c • U.valᵀ) * (c • U.valᵀ)ᴴ = (2 : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  have u : U.valᵀ * (U.valᵀ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr U.2)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, c_square, u]

/-- Bell ket after a unitary on its second qubit. -/
private def bell (U : unitaryGroup Q ℂ) : Ket B where
  vec p := c * U.val p.2 p.1
  normalized' := by
    have t := congrArg (fun A : Matrix Q Q ℂ ↦ A.trace.re) (amps_gram U)
    rw [tr_gram, trace_smul, trace_one] at t
    rw [Fintype.sum_prod_type]; simpa [Matrix.smul_apply, smul_eq_mul, transpose_apply] using t

private lemma bell_max (U : unitaryGroup Q ℂ) :
    (MState.pure (bell U)).traceRight = MState.uniform := by
  apply MState.ext_m; rw [marginal, uniform_mat]; exact amps_gram U

private lemma all_bell (ψ : Ket B) (h : (MState.pure ψ).traceRight = MState.uniform) :
    ∃ U : unitaryGroup Q ℂ, ψ = bell U := by
  let A := of (fun i j ↦ ψ (i, j))
  have g := congrArg MState.m h; rw [marginal, uniform_mat] at g
  let z : ℂ := (Real.sqrt 2 : ℂ)
  have zsq : z * star z = 2 := by
    change _ * (starRingEnd ℂ) _ = _; rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  have unit : z • A ∈ unitaryGroup Q ℂ := by
    rw [mem_unitaryGroup_iff]; change (z • A) * (z • A)ᴴ = 1
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zsq,
      show A * Aᴴ = _ from g,
      smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  refine ⟨⟨(z • A)ᵀ, transpose_mem_unitaryGroup_iff.mpr unit⟩, ?_⟩
  apply Ket.ext; rintro ⟨a, b⟩; change ψ (a, b) = z⁻¹ * (z * ψ (a, b))
  field_simp [show z ≠ 0 by dsimp [z]; positivity]

/-- A Bell ket's Pauli correlation matrix, for the quaternion representing its unitary. -/
private abbrev orientation (q : ℍ) : M := J * (rotMatrix q)ᵀ

-- Entrywise Pauli completeness for the locally rotated Bell projector. Keeping normSq q in
-- the identity term makes this a homogeneous polynomial identity for arbitrary quaternions.
set_option maxHeartbeats 1600000 in
-- The sixteen matrix entries have real and imaginary parts quadratic in four coordinates.
private lemma pauli_identity (q : ℍ) (p r : B) :
    2 * rep q p.2 p.1 * star (rep q r.2 r.1) =
      ((Quaternion.normSq q : ℝ) : ℂ) * (1 : Matrix B B ℂ) p r +
      ∑ i : I3, ∑ j : I3, ((orientation q i j : ℝ) : ℂ) * (σ i ⊗ₖ σ j) p r := by
  obtain ⟨a, b⟩ := p; obtain ⟨d, e⟩ := r
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    norm_num [rep, orientation, J, signs, rotMatrix, imCoords, imBasis, Quaternion.normSq_def',
      Matrix.diagonal_mul, σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.kroneckerMap_apply,
      Matrix.one_apply,
      Fin.sum_univ_three, Function.swap, Complex.I_sq] <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private lemma rep_overlap (U : unitaryGroup Q ℂ) (q : unitary ℍ) (z : ℂ)
    (hz : z * star z = 1) (hu : U.val = z • rep q) (ρ : MState B) :
    4 * (ρ.m * (MState.pure (bell U)).m).trace.re =
      1 + pairing (correlationMatrix ρ) (orientation q) := by
  let O := orientation q
  have hN : Quaternion.normSq (q : ℍ) = 1 := by
    have h := q.2.1; rw [Quaternion.star_mul_self] at h; exact congrArg (fun v : ℍ ↦ v.re) h
  have expand : (4 : ℂ) • (MState.pure (bell U)).m = 1 + ∑ i, ∑ j, (O i j : ℂ) • (σ i ⊗ₖ σ j) := by
    ext p r; rw [Matrix.smul_apply, MState.pure_apply]
    change 4 * (c * U.val p.2 p.1 * star (c * U.val r.2 r.1)) = _
    rw [hu]; simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
    calc _ = (4 * (c * star c) * (z * star z)) * (rep q p.2 p.1 * star (rep q r.2 r.1)) := by ring
         _ = _ := by
           rw [c_square, hz]; norm_num
           simpa [hN, O, Matrix.sum_apply, mul_assoc] using pauli_identity (q : ℍ) p r
  have t := congrArg (fun X : Matrix B B ℂ ↦ (ρ.m * X).trace.re) expand
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_sum, trace_sum, trace_add, Complex.re_sum, Complex.add_re,
    MState.tr', Complex.one_re] at t
  have pair (T K : M) : pairing T K = ∑ i, ∑ j, T i j * K i j := by
    unfold pairing; simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_comm
  rw [pair]; change 4 * _ = 1 + ∑ i, ∑ j, (ρ.m * (σ i ⊗ₖ σ j)).trace.re * O i j
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    show (4 : ℂ).re = 4 from rfl, show (4 : ℂ).im = 0 from rfl, mul_comm] using t

/-- **Overlaps with maximally entangled pure states.** These are the values of
$\langle\psi|\rho|\psi\rangle$ for normalized two-qubit kets whose first marginal is maximally
mixed. The largest such overlap, without preprocessing the state, is its fully entangled fraction.

Source: P. Badziąg, M. Horodecki, P. Horodecki and R. Horodecki, *Local environment can enhance
fidelity of quantum teleportation*, [DOI](https://doi.org/10.1103/PhysRevA.62.012311), read in
arXiv:quant-ph/9912098v1,
[Eqs. (2)–(3), p. 1](https://arxiv.org/pdf/quant-ph/9912098v1#page=1), as attributed there to
Bennett et al. [5] (not read). -/
@[expose] public def overlaps (ρ : MState (Qubit × Qubit)) : Set ℝ :=
  {x | ∃ ψ : Ket (Qubit × Qubit), (MState.pure ψ).traceRight = MState.uniform ∧
    x = (ρ.m * (MState.pure ψ).m).trace.re}

private lemma orbit (ρ : MState B) (x : ℝ) : x ∈ overlaps ρ ↔
    ∃ O : M, O ∈ orthogonalGroup I3 ℝ ∧ O.det = -1 ∧
      4 * x = 1 + pairing (correlationMatrix ρ) O := by
  constructor
  · rintro ⟨ψ, h, rfl⟩; obtain ⟨U, rfl⟩ := all_bell ψ h
    obtain ⟨q, z, hz, hu⟩ := lift_unit U
    have hR := (unitaryHomSpecialOrthogonalGroup q).2
    change rotMatrix q ∈ specialOrthogonalGroup I3 ℝ at hR
    obtain ⟨ro, rd⟩ := mem_specialOrthogonalGroup_iff.mp hR
    refine ⟨_, mul_mem J_orth (transpose_mem_unitaryGroup_iff.mpr ro), ?_,
      rep_overlap U q z hz hu ρ⟩
    change (J * (rotMatrix q)ᵀ).det = -1; rw [det_mul, det_transpose, J_det, rd, mul_one]
  · rintro ⟨O, ho, od, eq⟩
    let R := Oᵀ * J
    have so : R ∈ specialOrthogonalGroup I3 ℝ := mem_specialOrthogonalGroup_iff.mpr
      ⟨mul_mem (transpose_mem_unitaryGroup_iff.mpr ho) J_orth, by
        change (Oᵀ * J).det = 1; rw [det_mul, det_transpose, J_det, od]; norm_num⟩
    obtain ⟨q, hq⟩ := unitaryHomSpecialOrthogonalGroup_surjective ⟨R, so⟩
    have qq : rotMatrix q = R := congrArg Subtype.val hq
    have o : orientation q = O := by
      rw [orientation, qq]; change J * (Oᵀ * J)ᵀ = O
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
        (mem_orthogonalGroup_iff _ _).mp J_orth, one_mul]
    let U : unitaryGroup Q ℂ := ⟨rep q, rep_unit q⟩
    refine ⟨bell U, bell_max U, ?_⟩
    have v := rep_overlap U q 1 (by simp) (by simp [U]) ρ
    rw [o] at v; linarith

/-- **Fully entangled fraction from Pauli singular values.** Write $s_1\ge s_2\ge s_3\ge0$
for the singular values of the real Pauli correlation matrix $T$. The maximum overlap with a
maximally entangled ket is $(1+s_1+s_2+s_3)/4$ if $\det T\le0$, and $(1+s_1+s_2-s_3)/4$
otherwise. At determinant zero $s_3=0$, so the formulas agree.

Source: P. Badziąg, M. Horodecki, P. Horodecki and R. Horodecki, *Local environment can enhance
fidelity of quantum teleportation*, [DOI](https://doi.org/10.1103/PhysRevA.62.012311), read in
arXiv:quant-ph/9912098v1,
[Sec. IV.A, Eqs. (21)–(26), p. 5](https://arxiv.org/pdf/quant-ph/9912098v1#page=5).
Equation (25) permits diagonalization by local rotations. For diagonal $T$, (26) gives the sum of
the absolute diagonal entries when $\det T\le0$, and subtracts twice the smallest absolute entry
when $\det T>0$. The formula here expresses those entries as ordered singular values and proves
attainment for every two-qubit state. -/
public theorem isGreatest_overlap (ρ : MState (Qubit × Qubit)) :
    let T := correlationMatrix ρ; let s := T.toEuclideanLin.singularValues
    IsGreatest (overlaps ρ) ((1 + s 0 + s 1 + (if T.det ≤ 0 then s 2 else -(s 2))) / 4) := by
  let T := correlationMatrix ρ
  obtain ⟨L, V, s, hs, ord, _, e⟩ := exists_orthogonalGroup_rectangularDiagonal_antitone 3 3 T
  have D : of (fun i j : I3 ↦ if i.val = j.val then s j else 0) = diagonal s := by
    ext i j; by_cases h : i = j <;> simp [h, Fin.val_ne_of_ne]
  rw [D] at e
  have h := best L.2 V.2 hs ord e
  have v := singular_value_of_svd L.2 V.2 hs ord e
  dsimp only; change IsGreatest _ ((1 + T.toEuclideanLin.singularValues 0 +
    T.toEuclideanLin.singularValues 1 +
    (if T.det ≤ 0 then T.toEuclideanLin.singularValues 2 else
      -T.toEuclideanLin.singularValues 2)) / 4)
  rw [show T.toEuclideanLin.singularValues 0 = s 0 from v 0,
    show T.toEuclideanLin.singularValues 1 = s 1 from v 1,
    show T.toEuclideanLin.singularValues 2 = s 2 from v 2]
  obtain ⟨⟨O, ho, od, hO⟩, bound⟩ := h
  refine ⟨(orbit ρ _).mpr ⟨O, ho, od, ?_⟩, ?_⟩
  · change _ = 1 + pairing T O; rw [← hO]; ring
  · intro x hx; obtain ⟨K, hk, kd, eK⟩ := (orbit ρ x).mp hx
    have b := bound (show pairing T K ∈ _ from ⟨K, hk, kd, rfl⟩)
    change 4 * x = 1 + pairing T K at eK; linarith

end PhyslibExt.QuantumInfo.FullyEntangledFraction
