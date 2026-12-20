/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

/-!
# Traceless Hermitian matrices as commutators of small Hermitian matrices

For every $d \ge 0$, a traceless Hermitian $d \times d$ matrix $H$ equals $-i$ times the
commutator $FG - GF$ of two traceless Hermitian matrices $F$ and $G$ whose operator norms are at
most $d^{1/4} \sqrt{(d - 1)/2} \sqrt{\|H\|}$, where $\sqrt{x}$ is taken to be $0$ for $x < 0$.

## References

* [C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm* (§5.2, Lemma 2 and its
  proof, eqs. (24)–(31), pp. 11–12) (not read; unverified)][dawson2005solovaykitaev], whose
  Lemma 2 asks only for Hermitian $F$ and $G$.
* The ATLAS roadmap page *A traceless Hermitian matrix is a commutator of small Hermitian
  matrices*, which states the result with traceless $F$ and $G$ for $d \ge 2$.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.Finite

open QuantumFourierTransform

section NormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared operator norm of a matrix is at most the sum of the squared moduli of its
entries, that is, its squared Frobenius norm. -/
private lemma norm_sq_le_sum_norm_sq (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  set s := ∑ i, ∑ j, ‖A i j‖ ^ 2 with hs_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  suffices h : ‖A‖ ≤ Real.sqrt s by
    calc ‖A‖ ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = s := Real.sq_sqrt hs
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [← Real.sqrt_sq (norm_nonneg (toEuclideanCLM (n := ι) (𝕜 := ℂ) A x)),
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hs]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hs_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ofLp_toEuclideanCLM]
  calc ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sum_le _ _).trans_eq ?_
        simp only [norm_mul]
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x.ofLp j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The squared moduli of the entries of one column of a matrix add up to at most the square of
its operator norm. -/
private lemma sum_norm_sq_le (A : Matrix ι ι ℂ) (j : ι) :
    ∑ i, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (EuclideanSpace.single j 1)
  rw [l2_opNorm_toEuclideanCLM, EuclideanSpace.single, PiLp.norm_single, norm_one,
    mul_one] at h
  have hcol : ∀ i,
      (toEuclideanCLM (n := ι) (𝕜 := ℂ) A (EuclideanSpace.single j 1)).ofLp i = A i j := by
    intro i
    rw [ofLp_toEuclideanCLM]
    simp [EuclideanSpace.single, mulVec, dotProduct, PiLp.single_apply]
  calc ∑ i, ‖A i j‖ ^ 2
      = ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A (EuclideanSpace.single j 1)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [hcol]
    _ ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2

end NormBounds

/-- Every entry of the `d × d` Fourier matrix has squared modulus `1 / d`. -/
private lemma norm_qftMatrix_sq (d : ℕ) (j k : Fin d) :
    ‖qftMatrix d j k‖ ^ 2 = (d : ℝ)⁻¹ := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) * ((k : ℕ) : ℂ) / d).re = 0 := by
    simp [Complex.div_re]
  rw [qftMatrix_apply, norm_mul, mul_pow, Complex.norm_exp, hre, Real.exp_zero, one_pow, mul_one,
    norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- A traceless Hermitian matrix is unitarily similar to a matrix with zero diagonal. -/
private lemma exists_unitary_diag_eq_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ S ∈ unitaryGroup (Fin d) ℂ, ∀ j, (star S * H * S) j j = 0 := by
  -- `P` diagonalizes `H`. Composing it with the Fourier matrix, whose entries all have squared
  -- modulus `1 / d`, makes every diagonal entry the average `tr H / d` of the eigenvalues.
  obtain ⟨P, hP, e, he⟩ :=
    exists_unitary_diagonal_of_isStarNormal hH.isSelfAdjoint.isStarNormal
  refine ⟨P * qftMatrix d, (unitaryGroup (Fin d) ℂ).mul_mem hP (qftMatrix_mem_unitaryGroup d),
    fun j => ?_⟩
  have hsum : ∑ k, e k = 0 := by
    rw [← trace_diagonal, ← he, trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff.mp hP, one_mul,
      htr]
  have hK : star (P * qftMatrix d) * H * (P * qftMatrix d) =
      star (qftMatrix d) * diagonal e * qftMatrix d := by
    rw [star_mul, ← he]
    simp only [mul_assoc]
  rw [hK, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.star_apply]
  calc ∑ k, star (qftMatrix d k j) * e k * qftMatrix d k j = ∑ k, ((d : ℝ)⁻¹ : ℂ) * e k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          norm_qftMatrix_sq, Complex.ofReal_inv]
    _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]

/-- For `d ≥ 1` and a Hermitian `d × d` matrix `K` with zero diagonal, there are traceless
Hermitian `F` and `G` with `F * G - G * F = i • K`, `‖F‖ ≤ √d * ‖K‖` and `‖G‖ ≤ (d - 1) / 2`. -/
private lemma exists_commutator_of_diag_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.IsHermitian) (hdiag : ∀ j, K j j = 0) :
    ∃ F G : Matrix (Fin d) (Fin d) ℂ, F.IsHermitian ∧ G.IsHermitian ∧ F.trace = 0 ∧
      G.trace = 0 ∧ F * G - G * F = Complex.I • K ∧ ‖F‖ ≤ Real.sqrt d * ‖K‖ ∧
      ‖G‖ ≤ ((d : ℝ) - 1) / 2 := by
  -- `G` is diagonal with the centred entries `j - (d - 1) / 2`, and `F j k = i K j k / (k - j)`,
  -- which Lean's division by zero makes zero on the diagonal. Each entry of `F` is at most the
  -- matching entry of `K` in modulus, which bounds `‖F‖` through the sum of squared entries.
  let g : Fin d → ℝ := fun j => ((j : ℕ) : ℝ) - ((d : ℝ) - 1) / 2
  let G : Matrix (Fin d) (Fin d) ℂ := diagonal fun j => (g j : ℂ)
  let F : Matrix (Fin d) (Fin d) ℂ := of fun j k => Complex.I * K j k / ((k : ℂ) - j)
  have hF : ∀ j k, F j k = Complex.I * K j k / ((k : ℂ) - j) := fun _ _ => rfl
  have hgsub : ∀ j k, (g k : ℂ) - g j = (k : ℂ) - j := by
    intro j k
    simp only [g]
    push_cast
    ring
  have hdist : ∀ j k : Fin d, j ≠ k → 1 ≤ ‖(k : ℂ) - j‖ := by
    intro j k hjk
    have hz : ((k : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      intro h
      exact hjk (Fin.ext (by omega))
    have hcast : (k : ℂ) - j = ((((k : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  have hsum_id : (∑ i : Fin d, ((i : ℕ) : ℝ)) * 2 = d * ((d : ℝ) - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) d]
    have h := Finset.sum_range_id_mul_two d
    have h' : ((∑ i ∈ Finset.range d, i : ℕ) : ℝ) * 2 = (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rwa [Nat.cast_sum, Nat.cast_sub hd, Nat.cast_one] at h'
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsHermitian.ext fun j k => ?_
    rw [hF, hF, star_div₀, star_mul', hK.apply j k, star_sub, star_natCast, star_natCast,
      Complex.star_def, Complex.conj_I, ← neg_sub (k : ℂ) (j : ℂ), div_neg]
    ring
  · exact isHermitian_diagonal_iff.mpr fun j => isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  · simp [trace, hF, hdiag]
  · have hg : ∑ j, g j = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linear_combination hsum_id / 2
    simp only [G, trace_diagonal]
    exact_mod_cast hg
  · ext j k
    simp only [G, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp [hF, hdiag]
    · have hne : (k : ℂ) - j ≠ 0 := by
        intro h
        have := hdist j k hjk
        rw [h, norm_zero] at this
        exact absurd this (by norm_num)
      rw [show F j k * (g k : ℂ) - (g j : ℂ) * F j k = F j k * ((g k : ℂ) - g j) by ring,
        hgsub, hF, div_mul_cancel₀ _ hne]
  · have hentry : ∀ j k, ‖F j k‖ ≤ ‖K j k‖ := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp [hF]
      · rw [hF, norm_div, norm_mul, Complex.norm_I, one_mul]
        exact div_le_self (norm_nonneg _) (hdist j k hjk)
    have hsq : ‖F‖ ^ 2 ≤ d * ‖K‖ ^ 2 := by
      calc ‖F‖ ^ 2 ≤ ∑ j, ∑ k, ‖F j k‖ ^ 2 := norm_sq_le_sum_norm_sq F
        _ ≤ ∑ j, ∑ k, ‖K j k‖ ^ 2 := by
          gcongr with j _ k _
          exact hentry j k
        _ = ∑ k, ∑ j, ‖K j k‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ _k : Fin d, ‖K‖ ^ 2 := Finset.sum_le_sum fun k _ => sum_norm_sq_le K k
        _ = d * ‖K‖ ^ 2 := by simp
    calc ‖F‖ = Real.sqrt (‖F‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (d * ‖K‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * ‖K‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · have h0 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hj1 : ((j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast j.isLt
    simp only [g]
    rw [abs_le]
    constructor <;> linarith

/-- **A traceless Hermitian matrix is a commutator of small Hermitian matrices.** Let $d \ge 0$
be an integer and let $H$ be a $d \times d$ complex matrix that is Hermitian, $H^* = H$ where
$H^*$ is the conjugate transpose, and traceless, $\operatorname{tr} H = 0$. Then there are
$d \times d$ complex matrices $F$ and $G$, both Hermitian and traceless, whose commutator
$[F, G] = FG - GF$ equals $iH$, where $i$ is the imaginary unit, and whose norms satisfy
$$\|F\| \le d^{1/4} \sqrt{(d - 1)/2} \, \sqrt{\|H\|} \quad\text{and}\quad
\|G\| \le d^{1/4} \sqrt{(d - 1)/2} \, \sqrt{\|H\|}.$$
Here $\|A\|$ is the operator norm of a $d \times d$ matrix $A$ for the Euclidean norm on
$\mathbb{C}^d$, the least $C \ge 0$ with $\|Av\| \le C \|v\|$ for every $v \in \mathbb{C}^d$, and
$\sqrt{x}$ is the nonnegative square root of $x \ge 0$, taken to be $0$ for $x < 0$. No lower
bound on $d$ is assumed. The bound is $0$ when $d \le 1$ or $H = 0$; for $d = 0$ all matrices are
empty and $0^{1/4} = 0$.

Source: Dawson and Nielsen state the existence of Hermitian $F$ and $G$ with $[F, G] = iH$ and
these norm bounds, for a traceless Hermitian matrix $H$ of dimension $d$, without asking $F$ and
$G$ to be traceless: [C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm* (§2, p. 3,
for the operator norm; §5.2, Lemma 2, eqs. (24)–(25), p. 11; proof of Lemma 2, eqs. (26)–(31),
p. 12) (not read; unverified)][dawson2005solovaykitaev]. The statement above is the result proved
in Lean: that $F$ and $G$ can moreover be taken traceless is stated, for $d \ge 2$, on the ATLAS
roadmap page *A traceless Hermitian matrix is a commutator of small Hermitian matrices*;
tracelessness for $d = 1$, and the case $d = 0$, are derived here. -/
public theorem exists_isHermitian_commutator_eq_I_smul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ F G : Matrix (Fin d) (Fin d) ℂ, F.IsHermitian ∧ G.IsHermitian ∧ F.trace = 0 ∧
      G.trace = 0 ∧ F * G - G * F = Complex.I • H ∧
      ‖F‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ ∧
      ‖G‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ := by
  -- For `H ≠ 0`: change basis so that `H` has zero diagonal (then `d ≥ 2`), take the pair from
  -- `exists_commutator_of_diag_eq_zero` there, rescale `F` by `t = c / a` and `G` by `1 / t`, which
  -- turns the bounds `a = √d ‖H‖` and `b = (d - 1) / 2` into `c` since `c ^ 2 = a * b`, and change
  -- back, which keeps Hermitian, trace, commutator and operator norm.
  set c := (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ with hc_def
  have hc0 : 0 ≤ c := by positivity
  by_cases hH0 : H = 0
  · refine ⟨0, 0, isHermitian_zero, isHermitian_zero, by simp, by simp, by simp [hH0], ?_, ?_⟩
    · simpa using hc0
    · simpa using hc0
  obtain ⟨S, hS, hdiag⟩ := exists_unitary_diag_eq_zero hH htr
  set K := star S * H * S with hK_def
  have hSS : star S * S = 1 := mem_unitaryGroup_iff'.mp hS
  have hSS' : S * star S = 1 := mem_unitaryGroup_iff.mp hS
  have hSstar : star S ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := Unitary.star_mem hS
  have hHK : H = S * K * star S := by
    rw [hK_def, ← mul_assoc, ← mul_assoc, hSS', one_mul, mul_assoc, hSS', mul_one]
  have hK : K.IsHermitian := by
    simpa only [hK_def, star_eq_conjTranspose] using isHermitian_conjTranspose_mul_mul S hH
  have hnormK : ‖K‖ = ‖H‖ := by
    rw [hK_def, CStarRing.norm_mul_mem_unitary _ hS, CStarRing.norm_mem_unitary_mul _ hSstar]
  have hd : 2 ≤ d := by
    by_contra hlt
    have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hK0 : K = 0 := by
      ext j k
      rw [Subsingleton.elim k j]
      exact hdiag j
    exact hH0 (by rw [hHK, hK0, mul_zero, zero_mul])
  obtain ⟨F, G, hF, hG, htF, htG, hcomm, hnF, hnG⟩ :=
    exists_commutator_of_diag_eq_zero (by omega) hK hdiag
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set a := Real.sqrt d * ‖H‖ with ha_def
  set b := ((d : ℝ) - 1) / 2 with hb_def
  have hHpos : 0 < ‖H‖ := norm_pos_iff.mpr hH0
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr (by linarith)) hHpos
  have hb : 0 < b := by linarith
  have hcpos : 0 < c := by
    have h1 : 0 < (d : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
    exact mul_pos (mul_pos h1 (Real.sqrt_pos.mpr hb)) (Real.sqrt_pos.mpr hHpos)
  have h4 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  have hc2 : c ^ 2 = a * b := by
    rw [hc_def, mul_pow, mul_pow, h4, Real.sq_sqrt hb.le, Real.sq_sqrt (norm_nonneg _), ha_def]
    ring
  have hFa : ‖F‖ ≤ a := hnF.trans_eq (by rw [hnormK])
  set t := c / a with ht_def
  have ht : 0 < t := div_pos hcpos ha
  have hcancel : ∀ Z : Matrix (Fin d) (Fin d) ℂ, star S * (S * Z) = Z := fun Z => by
    rw [← mul_assoc, hSS, one_mul]
  refine ⟨S * ((t : ℂ) • F) * star S, S * (((t⁻¹ : ℝ) : ℂ) • G) * star S, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [star_eq_conjTranspose]
    exact isHermitian_mul_mul_conjTranspose S
      (hF.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal t)))
  · rw [star_eq_conjTranspose]
    exact isHermitian_mul_mul_conjTranspose S
      (hG.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal t⁻¹)))
  · rw [trace_mul_comm, ← mul_assoc, hSS, one_mul, trace_smul, htF, smul_zero]
  · rw [trace_mul_comm, ← mul_assoc, hSS, one_mul, trace_smul, htG, smul_zero]
  · have hscaled : ((t : ℂ) • F) * (((t⁻¹ : ℝ) : ℂ) • G) - (((t⁻¹ : ℝ) : ℂ) • G) * ((t : ℂ) • F) =
        Complex.I • K := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((t⁻¹ : ℝ) : ℂ), ← smul_sub,
        ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul, hcomm]
    calc S * ((t : ℂ) • F) * star S * (S * (((t⁻¹ : ℝ) : ℂ) • G) * star S) -
          S * (((t⁻¹ : ℝ) : ℂ) • G) * star S * (S * ((t : ℂ) • F) * star S)
        = S * (((t : ℂ) • F) * (((t⁻¹ : ℝ) : ℂ) • G) -
            (((t⁻¹ : ℝ) : ℂ) • G) * ((t : ℂ) • F)) * star S := by
          simp only [mul_sub, sub_mul, mul_assoc, hcancel]
      _ = Complex.I • H := by rw [hscaled, mul_smul_comm, smul_mul_assoc, ← hHK]
  · rw [CStarRing.norm_mul_mem_unitary _ hSstar, CStarRing.norm_mem_unitary_mul _ hS, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t * ‖F‖ ≤ t * a := by gcongr
      _ = c := by rw [ht_def, div_mul_cancel₀ _ ha.ne']
  · rw [CStarRing.norm_mul_mem_unitary _ hSstar, CStarRing.norm_mem_unitary_mul _ hS, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr ht).le]
    calc t⁻¹ * ‖G‖ ≤ t⁻¹ * b := by gcongr
      _ = c := by
        rw [ht_def, inv_div]
        field_simp
        linear_combination -hc2

end MathlibExt.QuantumInformation.Finite
