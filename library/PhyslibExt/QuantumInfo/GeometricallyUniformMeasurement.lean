/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
import Mathlib.Analysis.Matrix.Order

/-!
# Square-root measurement of an equiprobable unitary orbit

## i. The measurement

The inverse square root of the frame operator acts on its support and vanishes on its kernel.
Splitting the unused projector equally among the effects completes a POVM on the ambient space.

## ii. Optimality

Writing $X$ for the matrix of signal columns and $D$ for the support inverse square root of
$XX^*$, the positive matrix $X^*DX$ squares to $X^*X$. Its diagonal is constant by translation
symmetry. This gives both the success probability and an upper bound for every competing POVM.
If $c$ is the diagonal value, $c\sqrt{XX^*}$ dominates each signal projector; taking the trace
against the competing effects and summing gives the bound.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.UniformDetection

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- Columns of unweighted signal amplitudes. -/
private abbrev X (x : ι → Ket d) : Matrix d ι ℂ := of fun a i ↦ x i a
/-- Positive outer product of an amplitude column. -/
private abbrev proj (v : d → ℂ) := vecMulVec v (star v)
/-- Frame operator, the sum of the unweighted signal projectors. -/
private def frame (x : ι → Ket d) : HermitianMat d ℂ :=
  ⟨X x * (X x)ᴴ, (posSemidef_self_mul_conjTranspose _).1⟩
/-- Inverse square root, set to zero on the zero eigenspace. -/
private def inverseRoot (x : ι → Ket d) := (frame x).cfc (fun a ↦ (Real.sqrt a)⁻¹)
/-- Projector onto the span of the signal columns. -/
private def support (x : ι → Ket d) := (frame x).cfc (fun a ↦ if a = 0 then 0 else 1)

/-- **Unweighted signal Gram matrix.** Its $(i,j)$ entry is the inner product of signal $i$
with signal $j$, conjugate-linear in the first signal; the prior is not included.

Source: Y. C. Eldar and G. D. Forney, Jr., *On quantum detection and the square-root
measurement*, IEEE Trans. Inform. Theory 47, no. 3 (2001), 858–872,
[DOI](https://doi.org/10.1109/18.915636), read in arXiv:quant-ph/0005132v2,
[Theorem 3, p. 25](https://arxiv.org/pdf/quant-ph/0005132v2#page=25), defines $S=\Phi^*\Phi$;
(57), p. 27, specializes its entries to a unitary orbit. -/
private def signalGram (x : ι → Ket d) : HermitianMat ι ℂ :=
  ⟨(X x)ᴴ * X x, (posSemidef_conjTranspose_mul_self _).1⟩

omit [DecidableEq d] in
private lemma frame_pos (x : ι → Ket d) : 0 ≤ frame x :=
  HermitianMat.zero_le_iff.mpr (posSemidef_self_mul_conjTranspose _)
private lemma inv_pos (x : ι → Ket d) : 0 ≤ inverseRoot x :=
  HermitianMat.cfc_nonneg_of_nonneg (frame_pos x) (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
private lemma root_inv (x : ι → Ket d) :
    (frame x).sqrt.mat * (inverseRoot x).mat = (support x).mat := by
  unfold HermitianMat.sqrt inverseRoot support; rw [← HermitianMat.mat_cfc_mul_apply]
  apply congrArg HermitianMat.mat; apply HermitianMat.cfc_congr_of_nonneg (frame_pos x)
  intro a ha; change 0 ≤ a at ha; by_cases e : a = 0
  · simp [e]
  · simp [e, Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ha (Ne.symm e))]
private lemma frame_inv (x : ι → Ket d) :
    (frame x).mat * (inverseRoot x).mat = (frame x).sqrt.mat := by
  unfold inverseRoot HermitianMat.sqrt; nth_rw 1 [← HermitianMat.cfc_id (frame x)]
  rw [← HermitianMat.mat_cfc_mul_apply]; apply congrArg HermitianMat.mat
  apply HermitianMat.cfc_congr_of_nonneg (frame_pos x); intro a ha; change 0 ≤ a at ha
  change a * (Real.sqrt a)⁻¹ = Real.sqrt a; rw [← Real.mul_self_sqrt ha]; simp
private lemma supp_frame (x : ι → Ket d) : (support x).mat * (frame x).mat = (frame x).mat := by
  unfold support; nth_rw 2 [← HermitianMat.cfc_id (frame x)]
  rw [← HermitianMat.mat_cfc_mul_apply]; apply congrArg HermitianMat.mat
  refine Eq.trans ?_ (HermitianMat.cfc_id (frame x))
  apply HermitianMat.cfc_congr_of_nonneg (frame_pos x); intro a _; by_cases h : a = 0 <;> simp [h]
private lemma complement_pos (x : ι → Ket d) : 0 ≤ 1 - support x := by
  change 0 ≤ 1 - (frame x).cfc (fun a ↦ if a = 0 then 0 else 1)
  have one : (1 : HermitianMat d ℂ) = (frame x).cfc (fun _ ↦ 1) := by
    rw [HermitianMat.cfc_const]; simp
  rw [one, ← HermitianMat.cfc_sub_apply]; apply HermitianMat.cfc_nonneg_of_nonneg (frame_pos x)
  intro a _; split_ifs <;> norm_num
private lemma unused (x : ι → Ket d) : (1 - (support x).mat) * X x = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X x)]
  have z : (1 - (support x).mat) * (frame x).mat = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, supp_frame, sub_self]
  change (1 - (support x).mat) * ((frame x).mat * _) = _
  rw [← Matrix.mul_assoc, z, Matrix.zero_mul]
private lemma extract (x : ι → Ket d) : (support x).mat * X x = X x := by
  have e := unused x; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at e; exact e.symm

/-- The unnormalized square-root measurement vectors, as columns. -/
private abbrev Y (x : ι → Ket d) := (inverseRoot x).mat * X x
private lemma yy (x : ι → Ket d) : Y x * (Y x)ᴴ = (support x).mat := by
  rw [Y, conjTranspose_mul, (inverseRoot x).H.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (X x)]
  change (inverseRoot x).mat * ((frame x).mat * (inverseRoot x).mat) = _
  rw [frame_inv]; have e := congrArg Matrix.conjTranspose (root_inv x)
  simpa only [conjTranspose_mul, HermitianMat.conjTranspose_mat] using e
omit [DecidableEq d] [Fintype d] in
private lemma sum_proj (Z : Matrix d ι ℂ) : ∑ i, proj (Z.col i) = Z * Zᴴ := by
  ext a b; simp [proj, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
/-- **Square-root measurement on the whole space.** Write $A=\sum_i|\psi_i\rangle\langle\psi_i|$,
$D=(\sqrt A)^+$ for its support inverse square root, and $P$ for the support projector. For
$N$ labels the effect for $i$ is
$|D\psi_i\rangle\langle D\psi_i|+(I-P)/N$. The second term never occurs on an input signal.

Source: Y. C. Eldar and G. D. Forney, Jr., *On quantum detection and the square-root
measurement*, IEEE Trans. Inform. Theory 47, no. 3 (2001), 858–872,
[DOI](https://doi.org/10.1109/18.915636), read in arXiv:quant-ph/0005132v2,
[Theorem 3, p. 25](https://arxiv.org/pdf/quant-ph/0005132v2#page=25). They give the measurement
on the signal span, including for dependent signals, and attribute the SRM to Hausladen et al.
[10] (not read). The uniform completion is defined here. -/
private def squareRootMeasurement [Nonempty ι] (x : ι → Ket d) : POVM ι d := by
  let a := (Fintype.card ι : ℝ)⁻¹
  let E (i : ι) : Matrix d d ℂ := proj ((Y x).col i) + a • (1 - (support x).mat)
  have pos (i) : (E i).PosSemidef := PosSemidef.add (.outer_self_conj _)
    ((HermitianMat.zero_le_iff.mp (complement_pos x)).smul (show 0 ≤ a by dsimp [a]; positivity))
  refine ⟨fun i ↦ ⟨E i, (pos i).1⟩, fun i ↦ HermitianMat.zero_le_iff.mpr (pos i), ?_⟩
  apply HermitianMat.ext; refine (HermitianMat.mat_finset_sum (fun i ↦ ⟨E i, (pos i).1⟩) _).trans ?_
  change ∑ i, E i = 1
  simp only [E, Finset.sum_add_distrib, sum_proj, yy, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; simp [a, Fintype.card_ne_zero]

private lemma effect [Nonempty ι] (x : ι → Ket d) (i) : ((squareRootMeasurement x).mats i).mat =
    proj ((Y x).col i) + (Fintype.card ι : ℝ)⁻¹ • (1 - (support x).mat) := rfl

/-- **Effects of the completed square-root measurement.** For the unweighted frame operator
$A$, apply its inverse square root on the support to each signal to get a vector $m_i$. The
$i$th effect is the outer product of $m_i$ plus $1/N$ times the projector onto the kernel of $A$.

Source: Y. C. Eldar and G. D. Forney, Jr., *On quantum detection and the square-root
measurement*, IEEE Trans. Inform. Theory 47, no. 3 (2001), 858–872,
[DOI](https://doi.org/10.1109/18.915636), read in arXiv:quant-ph/0005132v2,
[Theorem 3(1a,2ci), p. 25](https://arxiv.org/pdf/quant-ph/0005132v2#page=25). The additional
effect on the kernel is defined here. -/
private lemma squareRootMeasurement_effect [Nonempty ι] (x : ι → Ket d) (i : ι) :
    let A := ∑ j, (MState.pure (x j)).M
    let m := (A.cfc (fun a ↦ (Real.sqrt a)⁻¹)).mat *ᵥ (x i).vec
    let P := (A.cfc (fun a ↦ if a = 0 then 0 else 1)).mat
    ((squareRootMeasurement x).mats i).mat = vecMulVec m (star m) +
      (Fintype.card ι : ℝ)⁻¹ • (1 - P) := by
  have eq : (∑ j, (MState.pure (x j)).M) = frame x := by
    apply HermitianMat.ext
    refine (HermitianMat.mat_finset_sum (fun j ↦ (MState.pure (x j)).M) Finset.univ).trans ?_
    exact sum_proj (X x)
  dsimp only; rw [eq]; exact effect x i

/-- **Equiprobable discrimination success.** Each label is prepared with probability $1/N$, and
outcome $i$ is the guess that the signal had label $i$.

Source: Y. C. Eldar and G. D. Forney, Jr., *On quantum detection and the square-root
measurement*, IEEE Trans. Inform. Theory 47, no. 3 (2001), 858–872,
[DOI](https://doi.org/10.1109/18.915636), read in arXiv:quant-ph/0005132v2,
[Sec. 8.1, p. 27](https://arxiv.org/pdf/quant-ph/0005132v2#page=27). -/
private def uniformSuccess (x : ι → Ket d) (F : POVM ι d) : ℝ :=
  (∑ i, ((F.measure (MState.pure (x i)) i) : ℝ)) / Fintype.card ι

private lemma cross_gram [DecidableEq ι] (x : ι → Ket d) :
    (X x)ᴴ * Y x = (signalGram x).sqrt.mat := by
  let D := (inverseRoot x).mat; let Z := (X x)ᴴ * D * X x
  have pos : Z.PosSemidef := (HermitianMat.zero_le_iff.mp (inv_pos x)).conjTranspose_mul_mul_same _
  have eq : Z * Z = (signalGram x).mat := by
    calc _ = (X x)ᴴ * D * ((frame x).mat * D) * X x := by
               change _ = (X x)ᴴ * D * ((X x * (X x)ᴴ) * D) * X x
               dsimp only [Z]; simp only [Matrix.mul_assoc]
         _ = (X x)ᴴ * ((support x).mat * X x) := by
               rw [frame_inv]; have h := congrArg Matrix.conjTranspose (root_inv x)
               simp only [conjTranspose_mul, HermitianMat.conjTranspose_mat] at h
               simp only [D, Matrix.mul_assoc, ← h]
         _ = _ := by rw [extract]; rfl
  have hG : 0 ≤ signalGram x := HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self _)
  have rot := CFC.sqrt_unique eq pos.nonneg
  have root := CFC.sqrt_unique (HermitianMat.sqrt_sq hG)
    (HermitianMat.zero_le_iff.mp (signalGram x).sqrt_nonneg).nonneg
  exact (show (X x)ᴴ * Y x = Z by simp only [Y, Z, D, Matrix.mul_assoc]).trans (rot.symm.trans root)

private lemma col_action (x : ι → Ket d) (i) : (frame x).sqrt.mat *ᵥ (Y x).col i = (x i).vec := by
  have e : (frame x).sqrt.mat * Y x = X x := by rw [Y, ← Matrix.mul_assoc, root_inv, extract]
  exact congrArg (fun A : Matrix d ι ℂ ↦ A.col i) e

private lemma gram_diag [DecidableEq ι] (x : ι → Ket d) (i) :
    star (x i).vec ⬝ᵥ (Y x).col i = (signalGram x).sqrt.mat i i := congrFun₂ (cross_gram x) i i

private lemma trace_root [DecidableEq ι] (x : ι → Ket d) :
    (frame x).sqrt.trace = (signalGram x).sqrt.trace := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace,
    ← cross_gram, trace_mul_comm, Y,
    Matrix.mul_assoc, show X x * (X x)ᴴ = (frame x).mat from rfl, trace_mul_comm, frame_inv]

private lemma cov_diag [Group ι] [DecidableEq ι] (x : ι → Ket d) (U : ι →* unitaryGroup d ℂ)
    (cov : ∀ g i, (x (g * i)).vec = (U g).val *ᵥ (x i).vec) (i : ι) :
    (signalGram x).sqrt.mat i i = (((signalGram x).sqrt.trace / Fintype.card ι : ℝ) : ℂ) := by
  classical
  let G := signalGram x; let B := G.sqrt.mat
  have gpos : 0 ≤ G := HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self _)
  have sq : B * B = G.mat := HermitianMat.sqrt_sq gpos
  have pos : B.PosSemidef := HermitianMat.zero_le_iff.mp G.sqrt_nonneg
  have perm (g : ι) : B.submatrix (Equiv.mulLeft g) (Equiv.mulLeft g) = B := by
    let e := Equiv.mulLeft g
    have inv : G.mat.submatrix e e = G.mat := by
      ext j k; change star (x (g * j)).vec ⬝ᵥ (x (g * k)).vec = star (x j).vec ⬝ᵥ (x k).vec
      rw [cov, cov, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
        show (U g).valᴴ * (U g).val = 1 from mem_unitaryGroup_iff'.mp (U g).2, vecMul_one]
    have sq' : B.submatrix e e * B.submatrix e e = G.mat := by rw [submatrix_mul_equiv, sq, inv]
    exact (CFC.sqrt_unique sq' (pos.submatrix e).nonneg).symm.trans (CFC.sqrt_unique sq pos.nonneg)
  have same (j) : B j j = B i i := by
    have e := congrFun₂ (perm (j * i⁻¹)) i i; simpa [submatrix_apply, mul_assoc] using e
  have tr : B.trace = (Fintype.card ι : ℂ) * B i i := by simp [Matrix.trace, same]
  have re : ((G.sqrt.trace : ℝ) : ℂ) = B.trace := G.sqrt.H.re_trace_eq_trace
  change B i i = _; push_cast; rw [re, tr]; field_simp [Fintype.card_ne_zero]

private lemma orth_trace (x : ι → Ket d) (i : ι) :
    ((1 - (support x).mat) *ᵥ (x i).vec) = 0 := by
  exact congrArg (fun A : Matrix d ι ℂ ↦ A.col i) (unused x)

private lemma pure_eval (F : POVM ι d) (x : ι → Ket d) (i) :
    ((F.measure (MState.pure (x i)) i) : ℝ) =
      (star (x i).vec ⬝ᵥ ((F.mats i).mat *ᵥ (x i).vec)).re := by
  change inner ℝ (F.mats i) (MState.pure (x i)).M = _
  rw [HermitianMat.inner_eq_re_trace]; change ((F.mats i).mat * proj (x i).vec).trace.re = _
  rw [proj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private lemma optimal_value [DecidableEq ι] [Nonempty ι] (x : ι → Ket d) (c : ℝ)
    (diag : ∀ i, (signalGram x).sqrt.mat i i = (c : ℂ)) :
    uniformSuccess x (squareRootMeasurement x) = c ^ 2 := by
  have each (i) : (((squareRootMeasurement x).measure (MState.pure (x i)) i) : ℝ) = c ^ 2 := by
    let v := (x i).vec; let m := (Y x).col i
    have ip : star v ⬝ᵥ m = (c : ℂ) := (gram_diag x i).trans (diag i)
    have ip' : star m ⬝ᵥ v = (c : ℂ) := by rw [star_dotProduct, ip]; exact Complex.conj_ofReal _
    rw [pure_eval, effect, Matrix.add_mulVec, Matrix.smul_mulVec, orth_trace, smul_zero, add_zero]
    change (star v ⬝ᵥ (proj m *ᵥ v)).re = _
    rw [proj, vecMulVec_mulVec, ip']
    have sm : MulOpposite.op (c : ℂ) • m = (c : ℂ) • m := by funext a; exact mul_comm ..
    rw [sm]
    rw [dotProduct_smul, ip]; simp [pow_two]
  simp [uniformSuccess, each, Fintype.card_ne_zero]

-- The norm bound for a positive rank-one matrix gives the weighted Cauchy–Schwarz bound
-- after conjugation by the positive square root of R.
private lemma dominates [DecidableEq ι] (x : ι → Ket d) (i : ι) (c : ℝ)
    (hc : (signalGram x).sqrt.mat i i = (c : ℂ)) :
    (c • (frame x).sqrt.mat - proj (x i).vec).PosSemidef := by
  let R := (frame x).sqrt; let B := R.sqrt.mat; let m := (Y x).col i; let y := B *ᵥ m
  have b : Bᴴ = B := R.sqrt.H
  have sq : B * B = R.mat := HermitianMat.sqrt_sq (frame x).sqrt_nonneg
  have act : B *ᵥ y = (x i).vec := by
    rw [show B *ᵥ y = (B * B) *ᵥ m from mulVec_mulVec .., sq]; exact col_action x i
  have ip : star (x i).vec ⬝ᵥ m = c := (gram_diag x i).trans hc
  have tr : (proj y).trace = (c : ℂ) := by
    rw [proj, trace_vecMulVec]; change (B *ᵥ m) ⬝ᵥ star (B *ᵥ m) = _
    rw [dotProduct_comm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, b, sq,
      ← dotProduct_mulVec, col_action]
    rw [star_dotProduct, ip]; exact Complex.conj_ofReal _
  let H : HermitianMat d ℂ := ⟨proj y, (PosSemidef.outer_self_conj y).1⟩
  have hp : 0 ≤ H := HermitianMat.zero_le_iff.mpr (PosSemidef.outer_self_conj y)
  have ht : H.trace = c := by rw [HermitianMat.trace_eq_re_trace]; exact congrArg Complex.re tr
  have hh := HermitianMat.le_trace_smul_one hp; rw [ht] at hh
  have ps : (c • (1 : Matrix d d ℂ) - proj y).PosSemidef :=
    HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hh)
  have conj := ps.mul_mul_conjTranspose_same B
  have po : B * proj y * Bᴴ = proj (x i).vec := by
    rw [proj, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, act]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, po, b, sq] at conj
  exact conj

/-- **Minimum-error detection of a geometrically uniform pure-state ensemble.** Let a finite
group of $N$ labels act unitarily, carrying signal $i$ to signal $gi$, with prior $1/N$ for each
label. The square-root measurement maximizes success over all POVMs on these labels. Its success is
$(\operatorname{tr}\sqrt G/N)^2$ for the unweighted signal Gram matrix $G$, including when $G$
is singular. Repeated signals are allowed as separate labels.

Source: Y. C. Eldar and G. D. Forney, Jr., *On quantum detection and the square-root
measurement*, IEEE Trans. Inform. Theory 47, no. 3 (2001), 858–872,
[DOI](https://doi.org/10.1109/18.915636), read in arXiv:quant-ph/0005132v2,
[Theorem 4(3), p. 35](https://arxiv.org/pdf/quant-ph/0005132v2#page=35), with §8.1 p. 27
and (83)–(92), pp. 33–34. They treat finite abelian groups without a linear-independence
assumption: (84) and (86) give the common diagonal amplitude, and they credit Ban et al. [7]
with the cyclic case (not read). Theorem 3, p. 25, uses $G=\Phi^*\Phi$; (57), p. 27,
specializes its entries to the orbit. The uniform completion, its trace formula, and the
extension to noncommutative groups are proved here. -/
public theorem optimal_on_orbit [Group ι] [DecidableEq ι] (x : ι → Ket d)
    (U : ι →* unitaryGroup d ℂ)
    (cov : ∀ g i, (x (g * i)).vec = (U g).val *ᵥ (x i).vec) :
    let X : Matrix d ι ℂ := of fun a i ↦ x i a
    let G : HermitianMat ι ℂ := ⟨Xᴴ * X, (posSemidef_conjTranspose_mul_self _).1⟩
    let A := ∑ i, (MState.pure (x i)).M
    let D := (A.cfc fun a ↦ (Real.sqrt a)⁻¹).mat
    let P := (A.cfc fun a ↦ if a = 0 then 0 else 1).mat
    let score := fun F : POVM ι d ↦ (∑ i, (F.measure (MState.pure (x i)) i : ℝ)) / Fintype.card ι
    ∃ E : POVM ι d, (∀ i, let m := D *ᵥ (x i).vec
      (E.mats i).mat = vecMulVec m (star m) + (Fintype.card ι : ℝ)⁻¹ • (1 - P)) ∧
      score E = (G.sqrt.trace / Fintype.card ι) ^ 2 ∧ ∀ F : POVM ι d, score F ≤ score E := by
  let c := (signalGram x).sqrt.trace / Fintype.card ι
  have diag := cov_diag x U cov
  have val := optimal_value x c diag
  refine ⟨squareRootMeasurement x, squareRootMeasurement_effect x, val, fun F ↦ ?_⟩
  change uniformSuccess x F ≤ uniformSuccess x (squareRootMeasurement x)
  let R := (frame x).sqrt
  have dom (i) : (MState.pure (x i)).M ≤ c • R := by
    apply sub_nonneg.mp; apply HermitianMat.zero_le_iff.mpr; exact dominates x i c (diag i)
  have point (i) : ((F.measure (MState.pure (x i)) i) : ℝ) ≤ inner ℝ (F.mats i) (c • R) :=
    HermitianMat.inner_mono (F.nonneg i) (dom i)
  have sum : ∑ i, inner ℝ (F.mats i) (c • R) = c * R.trace := by
    rw [← sum_inner, F.normalized, HermitianMat.inner_eq_re_trace]
    simp [HermitianMat.mat_smul, HermitianMat.trace_eq_re_trace, Complex.real_smul]
  rw [val]; change (∑ i, _) / (Fintype.card ι : ℝ) ≤ c ^ 2
  calc _ ≤ (c * R.trace) / Fintype.card ι :=
           div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ ↦ point i).trans_eq sum)
             (Nat.cast_nonneg _)
       _ = _ := by dsimp [c, R]; rw [trace_root]; ring

end PhyslibExt.QuantumInfo.UniformDetection
