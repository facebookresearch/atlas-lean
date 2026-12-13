/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
public import QuantumInfo.Measurements.POVM
import QuantumInfo.ForMathlib.HermitianMat.Proj

/-!
# Maximum-confidence quantum discrimination

## i. Confidence of a declared label

Given a finite ensemble, Bayes' rule conditions on an effect with strictly positive total
probability. The best posterior is a spectral quantity for the ensemble average and the
prior-weighted signal state, not the quantity optimized in minimum-error discrimination.

## ii. A single measurement attaining every bound

The inverse square root is taken only on the support of the average state. For strictly
positive label priors, pull a highest eigenvector back through that inverse root. The relative
scale of each effect does not change its posterior, so one common positive scale leaves a
positive inconclusive effect.
-/

noncomputable section
open Matrix Ensemble HermitianMat
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.MaximumConfidence

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
/-- Prior-weighted mixed state for one preparation label. -/
private abbrev weighted (e : MEnsemble d ι) (j : ι) := (e.distr j : ℝ) • (e.states j).M
/-- Positive inverse square root on nonzero spectral values; zero on the kernel. -/
private abbrev invRoot (ρ : MState d) := ρ.M.cfc (fun x ↦ (Real.sqrt x)⁻¹)
/-- Prior-weighted signal conjugated by the support inverse square root. -/
private abbrev whiten (ρ : MState d) (A : HermitianMat d ℂ) := A.conj (invRoot ρ).mat

/-- **Maximum-confidence spectral value.** For average state $\rho$, take the greatest
eigenvalue of $Q(p_j\rho_j)Q$, where $Q$ is $\rho^{-1/2}$ on its support and zero on its
kernel.

Source: S. Croke, E. Andersson, S. M. Barnett, C. R. Gilson and J. Jeffers, *Maximum
Confidence Quantum Measurements*, Phys. Rev. Lett. 96 (2006), 070401,
[DOI](https://doi.org/10.1103/PhysRevLett.96.070401), read in
[arXiv:quant-ph/0604026v1, (3)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0604026v1#page=2).
The support-pseudoinverse extension is proved here. -/
@[expose] public def spectralValue [Nonempty d] (e : MEnsemble d ι) (j : ι) : ℝ :=
  let Q := (mix e).M.cfc (fun x ↦ (Real.sqrt x)⁻¹)
  let M := ((e.distr j : ℝ) • (e.states j).M).conj Q.mat
  Finset.univ.sup' Finset.univ_nonempty M.H.eigenvalues

/-- **Attainable confidences.** For label $j$, the posterior is $p_j\operatorname{tr}(E\rho_j)$
divided by $\operatorname{tr}(E\rho)$. Only effects $0\le E\le I$ for which the outcome has
strictly positive probability are included.

Source: Croke et al., *Maximum Confidence Quantum Measurements*, Phys. Rev. Lett. 96 (2006),
070401, [DOI](https://doi.org/10.1103/PhysRevLett.96.070401), read in
[arXiv:quant-ph/0604026v1, (1)–(2), p. 1](https://arxiv.org/pdf/quant-ph/0604026v1#page=1). -/
@[expose] public def confidences (e : MEnsemble d ι) (j : ι) : Set ℝ :=
  {t | ∃ E : HermitianMat d ℂ, 0 ≤ E ∧ E ≤ 1 ∧ 0 < inner ℝ E (mix e).M ∧
    t = (e.distr j : ℝ) * inner ℝ E (e.states j).M / inner ℝ E (mix e).M}

private lemma dominated (e : MEnsemble d ι) (j : ι) : weighted e j ≤ (mix e).M := by
  have h : (mix e).M = ∑ k, weighted e k := by
    apply HermitianMat.ext; rw [MState.mat_M, mix_of, HermitianMat.mat_finset_sum]; rfl
  rw [h]
  exact Finset.single_le_sum (fun k _ ↦ smul_nonneg (e.distr k).2.1 (e.states k).nonneg)
    (Finset.mem_univ j)

/-- Multiplication by the pseudo-inverse root gives the support projection. -/
private lemma root_inv (ρ : MState d) : ρ.M.sqrt.mat * (invRoot ρ).mat = ρ.M.supportProj.mat := by
  rw [supportProj_eq_cfc]; change (ρ.M.cfc Real.sqrt).mat * (ρ.M.cfc _).mat = _
  rw [← HermitianMat.mat_cfc_mul_apply]; apply congrArg HermitianMat.mat
  apply HermitianMat.cfc_congr_of_nonneg ρ.nonneg; intro x hx
  change Real.sqrt x * (Real.sqrt x)⁻¹ = (if x = 0 then 0 else 1)
  by_cases z : x = 0
  · simp [z]
  · simp [z, (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm z))).ne']
private lemma inv_root (ρ : MState d) : (invRoot ρ).mat * ρ.M.sqrt.mat = ρ.M.supportProj.mat := by
  simpa only [conjTranspose_mul, ρ.M.sqrt.H.eq, (invRoot ρ).H.eq, ρ.M.supportProj.H.eq]
    using congrArg Matrix.conjTranspose (root_inv ρ)
private lemma proj_inv (ρ : MState d) :
    ρ.M.supportProj.mat * (invRoot ρ).mat = (invRoot ρ).mat := by
  rw [supportProj_eq_cfc]; change (ρ.M.cfc _).mat * (ρ.M.cfc _).mat = (ρ.M.cfc _).mat
  rw [← HermitianMat.mat_cfc_mul_apply]; apply congrArg HermitianMat.mat
  apply HermitianMat.cfc_congr_of_nonneg ρ.nonneg; intro x hx; by_cases z : x = 0 <;> simp [z]
private lemma proj_root (ρ : MState d) : ρ.M.supportProj.mat * ρ.M.sqrt.mat = ρ.M.sqrt.mat := by
  rw [supportProj_eq_cfc]
  change (ρ.M.cfc _).mat * (ρ.M.cfc Real.sqrt).mat = (ρ.M.cfc Real.sqrt).mat
  rw [← HermitianMat.mat_cfc_mul_apply]; apply congrArg HermitianMat.mat
  apply HermitianMat.cfc_congr_of_nonneg ρ.nonneg; intro x hx; by_cases z : x = 0 <;> simp [z]
private lemma supported (ρ : MState d) (A : HermitianMat d ℂ) (ha : 0 ≤ A) (hle : A ≤ ρ.M) :
    A.conj ρ.M.supportProj.mat = A := by
  -- An operator dominated by the average has no component on the complementary subspace.
  let P := ρ.M.supportProj.mat; let N := 1 - P
  have nr : N * ρ.M.sqrt.mat = 0 := by simp [N, P, Matrix.sub_mul, proj_root]
  have z : ρ.M.conj N = 0 := by
    ext1; change N * ρ.m * Nᴴ = 0
    rw [← show ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m from HermitianMat.sqrt_sq ρ.nonneg,
      ← Matrix.mul_assoc, nr, Matrix.zero_mul, Matrix.zero_mul]
  have za : A.conj N = 0 :=
    le_antisymm ((HermitianMat.conj_mono (M := N) hle).trans_eq z)
      (HermitianMat.conj_nonneg N ha)
  have ss : A.sqrt.mat * A.sqrt.mat = A.mat := HermitianMat.sqrt_sq ha
  have gram : (N * A.sqrt.mat) * (N * A.sqrt.mat)ᴴ = 0 := by
    change _ = (0:HermitianMat d ℂ).mat; rw [← za]; change _ = N * A.mat * Nᴴ
    rw [conjTranspose_mul, A.sqrt.H.eq, ← ss]; simp only [Matrix.mul_assoc]
  have kill := Matrix.self_mul_conjTranspose_eq_zero.mp gram
  change (1 - P) * A.sqrt.mat = 0 at kill; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at kill
  have eq : P * A.sqrt.mat = A.sqrt.mat := kill.symm
  have rev : A.sqrt.mat * P = A.sqrt.mat := by
    simpa only [conjTranspose_mul, A.sqrt.H.eq, show Pᴴ = P from ρ.M.supportProj.H]
      using congrArg Matrix.conjTranspose eq
  ext1; change P * A.mat * Pᴴ = A.mat
  rw [show Pᴴ = P from ρ.M.supportProj.H, ← ss, ← Matrix.mul_assoc,
    eq, Matrix.mul_assoc, rev]
private lemma recovered (ρ : MState d) (A : HermitianMat d ℂ) (ha : 0 ≤ A) (hle : A ≤ ρ.M) :
    (whiten ρ A).conj ρ.M.sqrt.mat = A := by
  rw [whiten, HermitianMat.conj_conj, root_inv, supported ρ A ha hle]
private lemma conj_one_root (ρ : MState d) (t : ℝ) :
    (t • (1 : HermitianMat d ℂ)).conj ρ.M.sqrt.mat = t • ρ.M := by
  ext1; change ρ.M.sqrt.mat * (t • 1) * ρ.M.sqrt.matᴴ = t • ρ.m
  rw [ρ.M.sqrt.H.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    HermitianMat.sqrt_sq ρ.nonneg]; rfl
private lemma upper_op [Nonempty d] (e : MEnsemble d ι) (j : ι) :
    weighted e j ≤ spectralValue e j • (mix e).M := by
  let ρ := mix e; let A := weighted e j; let M := whiten ρ A; let t := spectralValue e j
  have h : M ≤ t • 1 := M.eigenvalues_le_imp_le_smul_one t
    (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i))
  have q := HermitianMat.conj_mono (M := ρ.M.sqrt.mat) h
  rwa [recovered ρ A (smul_nonneg (e.distr j).2.1 (e.states j).nonneg) (dominated e j),
    conj_one_root] at q


omit [DecidableEq d] in
private lemma dual_conj (A B T : HermitianMat d ℂ) :
    inner ℝ (A.conj T.mat) B = inner ℝ A (B.conj T.mat) := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [HermitianMat.conj_apply_mat, T.H.eq]
  congr 1; rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
private lemma white_average (ρ : MState d) : ρ.M.conj (invRoot ρ).mat = ρ.M.supportProj := by
  let R := ρ.M.sqrt.mat; let Q := (invRoot ρ).mat; let P := ρ.M.supportProj.mat
  have qr : Q * R = P := inv_root ρ; have rq : R * Q = P := root_inv ρ
  have pr : P * R = R := proj_root ρ
  ext1; change Q * ρ.m * Qᴴ = P
  rw [show Qᴴ = Q from (invRoot ρ).H, ← show R * R = ρ.m from HermitianMat.sqrt_sq ρ.nonneg,
    ← Matrix.mul_assoc Q R R, qr, pr, rq]
private lemma vector_mean (v : Ket d) (A : HermitianMat d ℂ) (s : ℝ)
    (hv : A.mat *ᵥ v.vec = (s : ℂ) • v.vec) : inner ℝ (MState.pure v).M A = s := by
  rw [HermitianMat.inner_eq_re_trace]; change ((MState.pure v).m * A.mat).trace.re = s
  have outer : (MState.pure v).m = vecMulVec v.vec (star v.vec) := by ext i j; rfl
  rw [Matrix.trace_mul_comm, outer, Matrix.mul_vecMulVec, hv, Matrix.smul_vecMulVec, ← outer,
    Matrix.trace_smul, MState.tr', smul_eq_mul, mul_one, Complex.ofReal_re]
private lemma top_vector [Nonempty d] (M : HermitianMat d ℂ) :
    ∃ v : Ket d, M.mat *ᵥ v.vec =
      ((Finset.univ.sup' Finset.univ_nonempty M.H.eigenvalues : ℝ) : ℂ) • v.vec := by
  let h := M.H
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
  let v : Ket d := ⟨h.eigenvectorUnitary.val.col i,
    Matrix.unitaryGroup_row_norm h.eigenvectorUnitary i⟩
  have eg : M.mat *ᵥ v.vec = h.eigenvalues i • v.vec := h.mulVec_eigenvectorBasis i
  refine ⟨v, ?_⟩; change M.mat *ᵥ v.vec = ((Finset.univ.sup' _ h.eigenvalues : ℝ) : ℂ) • v.vec
  rw [hi, eg]; funext j; rfl
private lemma single [Nonempty d] (e : MEnsemble d ι) (j : ι) (pos : 0 < (e.distr j : ℝ)) :
    ∃ B : HermitianMat d ℂ, 0 ≤ B ∧ inner ℝ B (mix e).M = 1 ∧
      inner ℝ B (weighted e j) = spectralValue e j := by
  let ρ := mix e; let A := weighted e j; let Q := invRoot ρ; let P := ρ.M.supportProj
  let M := whiten ρ A; let t := spectralValue e j
  -- Taking traces of the upper operator bound gives t ≥ pⱼ > 0.
  have upper := HermitianMat.inner_mono (show 0 ≤ (1 : HermitianMat d ℂ) by positivity)
    (upper_op e j)
  change inner ℝ 1 ((e.distr j : ℝ) • (e.states j).M) ≤ inner ℝ 1 (t • ρ.M) at upper
  simp only [HermitianMat.inner_smul_right, HermitianMat.one_inner, (e.states j).tr,
    ρ.tr, mul_one] at upper
  have tp : 0 < t := pos.trans_le upper
  -- Since the corresponding eigenvalue is nonzero, this vector lies on the support.
  obtain ⟨v, mv⟩ := top_vector M
  change M.mat *ᵥ v.vec = (t : ℂ) • v.vec at mv
  have pm : P.mat * M.mat = M.mat := by
    change P.mat * (Q.mat * A.mat * Q.matᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_inv]; rfl
  have ev : P.mat *ᵥ v.vec = (1 : ℂ) • v.vec := by
    have same := congrArg (fun T : Matrix d d ℂ ↦ T *ᵥ v.vec) pm
    change (P.mat * M.mat) *ᵥ v.vec = M.mat *ᵥ v.vec at same
    rw [← mulVec_mulVec, mv, Matrix.mulVec_smul] at same
    rw [one_smul]; exact smul_right_injective _ (show (t : ℂ) ≠ 0 by exact_mod_cast tp.ne') same
  let B := (MState.pure v).M.conj Q.mat
  refine ⟨B, HermitianMat.conj_nonneg Q.mat (MState.pure v).nonneg, ?_, ?_⟩
  · change inner ℝ ((MState.pure v).M.conj Q.mat) ρ.M = 1
    rw [dual_conj, white_average]; exact vector_mean v P 1 ev
  · change inner ℝ ((MState.pure v).M.conj Q.mat) A = t; rw [dual_conj]; exact vector_mean v M t mv

private lemma simultaneous [Nonempty d] (e : MEnsemble d ι) (hp : ∀ j, 0 < (e.distr j : ℝ)) :
    ∃ (Λ : POVM (Option ι) d) (c : ℝ), 0 < c ∧ ∀ j,
      inner ℝ (Λ.mats (some j)) (mix e).M = c ∧
      inner ℝ (Λ.mats (some j)) (weighted e j) = c * spectralValue e j := by
  classical
  choose B hb hρ ha using fun j ↦ single e j (hp j)
  let S := ∑ j, B j; have sp : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hb j
  -- A single positive scale fits every conclusive effect under the identity.
  let c := (1 + S.trace)⁻¹
  have pos : 0 < c := inv_pos.mpr (by linarith [HermitianMat.trace_nonneg sp])
  have le : (∑ j, c • B j) ≤ 1 := by
    rw [← Finset.smul_sum]; change c • S ≤ 1
    have h := smul_le_smul_of_nonneg_left (HermitianMat.le_trace_smul_one sp) pos.le
    rw [smul_smul] at h
    have cs : c * S.trace ≤ 1 := by
      change (1 + S.trace)⁻¹ * S.trace ≤ 1; rw [← div_eq_inv_mul]
      apply (div_le_one (by linarith [HermitianMat.trace_nonneg sp])).mpr; linarith
    exact h.trans ((smul_le_smul_of_nonneg_right cs
      (show 0 ≤ (1 : HermitianMat d ℂ) by positivity)).trans_eq (one_smul ℝ _))
  let mats : Option ι → HermitianMat d ℂ := fun x ↦ x.elim (1-∑ j, c • B j) (fun j ↦ c • B j)
  let Λ : POVM (Option ι) d := ⟨mats, fun x ↦ by cases x with
    | none => exact sub_nonneg.mpr le
    | some j => exact smul_nonneg pos.le (hb j), by simp [mats, Fintype.sum_option]⟩
  refine ⟨Λ, c, pos, fun j ↦ ?_⟩
  change inner ℝ (c • B j) (mix e).M = c ∧ inner ℝ (c • B j) (weighted e j) = _
  rw [HermitianMat.inner_smul_left, HermitianMat.inner_smul_left, hρ, ha, mul_one]; exact ⟨rfl, rfl⟩

/-- **Maximum confidence with simultaneous attainment.** Assume all label priors are strictly
positive. For each label $j$, the greatest probability that $j$ was prepared, conditional on
the detector declaring $j$, is
$\lambda_{\max}(Qp_j\rho_jQ)$. One POVM with an additional inconclusive outcome attains
every bound, with positive probability for every conclusive outcome.

Source: S. Croke, E. Andersson, S. M. Barnett, C. R. Gilson and J. Jeffers, *Maximum
Confidence Quantum Measurements*, Phys. Rev. Lett. 96 (2006), 070401,
[DOI](https://doi.org/10.1103/PhysRevLett.96.070401), read in
[arXiv:quant-ph/0604026v1, (1)–(2), p. 1](https://arxiv.org/pdf/quant-ph/0604026v1#page=1)
and [(3)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0604026v1#page=2).
The support-pseudoinverse extension is proved here. -/
public theorem maximum_confidence [Nonempty d] (e : MEnsemble d ι) (hp : ∀ j, 0 < (e.distr j : ℝ)) :
    (∀ j, IsGreatest (confidences e j) (spectralValue e j)) ∧
      ∃ Λ : POVM (Option ι) d, ∀ j, 0 < (Λ.measure (mix e) (some j) : ℝ) ∧
        (e.distr j : ℝ) * (Λ.measure (e.states j) (some j) : ℝ) /
          (Λ.measure (mix e) (some j) : ℝ) = spectralValue e j := by
  classical
  obtain ⟨Λ, c, hc, hit⟩ := simultaneous e hp
  have score (j) : 0 < inner ℝ (Λ.mats (some j)) (mix e).M ∧
      (e.distr j : ℝ) * inner ℝ (Λ.mats (some j)) (e.states j).M /
        inner ℝ (Λ.mats (some j)) (mix e).M = spectralValue e j := by
    obtain ⟨den, num⟩ := hit j; rw [den, ← HermitianMat.inner_smul_right]; refine ⟨hc, ?_⟩
    rw [num, div_eq_iff hc.ne']; ring
  refine ⟨fun j ↦ ⟨?_, ?_⟩, Λ, fun j ↦ score j⟩
  · have one : Λ.mats (some j) ≤ 1 :=
      Λ.normalized ▸ Finset.single_le_sum (fun i _ ↦ Λ.nonneg i)
        (Finset.mem_univ (some j))
    exact ⟨Λ.mats (some j), Λ.nonneg _, one, (score j).1, (score j).2.symm⟩
  · rintro _ ⟨E, hn, _, hp, rfl⟩; apply (div_le_iff₀ hp).mpr
    have h := HermitianMat.inner_mono hn (upper_op e j)
    simpa only [weighted, HermitianMat.inner_smul_right] using h

end PhyslibExt.QuantumInfo.MaximumConfidence
