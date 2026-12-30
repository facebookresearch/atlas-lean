/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Accessible information of the qubit trine

## i. Overview

Choose a letter uniformly from three real qubit states spaced equally around a great circle of
the Bloch sphere. A single measurement can reveal at most $\log_2(3)-1$ bits about the letter.
An optimal measurement rules out one letter with certainty, leaving the other two equally likely.

## ii. Key results

* `QubitTrine.jointLaw` is the joint law of the input letter and an arbitrary finite POVM outcome.
* `QubitTrine.accessible_information` gives the maximum of Shannon mutual information in bits,
  the value attained by `QubitTrine.antiTrine`, and its full table of conditional probabilities.

## iii. Table of contents

* A. Trine kets and the exclusion measurement
* B. A collision bound for each measurement outcome
* C. Joint law and mutual information
* D. The optimum and its attainment

## iv. References

M. Sasaki, S. M. Barnett, R. Jozsa, M. Osaki and O. Hirota, *Accessible information and optimal
strategies for real symmetrical quantum sources*, Physical Review A 59 (1999), no. 5, 3325–3335,
[DOI](https://doi.org/10.1103/PhysRevA.59.3325), read in arXiv:quant-ph/9812062v3, (3), (5)–(6),
p. 2, the trine discussion on p. 3, and (16)–(17) and Lemma 3 on pp. 6–7. Their optimal
orthogonal-direction measurement is specialized here to three letters; the collision bound
and the deduction from it are proved here.
-/

@[expose] public section

noncomputable section

open Matrix HermitianMat Real Complex InformationTheory
open scoped Matrix ComplexOrder RealInnerProductSpace

namespace QubitTrine

/-! ## A. Trine kets and the exclusion measurement -/

/-- **Kets of the real qubit trine.** These are the three real unit vectors at angles
$0,\pi/3,2\pi/3$ in the computational basis. Their pure-state projectors are spaced by
$2\pi/3$ on a great circle of the Bloch sphere.

Source: M. Sasaki et al., *Accessible information and optimal strategies for real symmetrical
quantum sources*, Physical Review A 59 (1999), no. 5, 3325–3335,
[DOI](https://doi.org/10.1103/PhysRevA.59.3325), read in
[arXiv:quant-ph/9812062v3, (5)–(6), p. 2](https://arxiv.org/pdf/quant-ph/9812062v3#page=2),
at $M=3$. -/
def ket (i : Fin 3) : Ket (Fin 2) := ⟨
  fun a ↦ ((![![1, 0], ![1 / 2, √3 / 2], ![-1 / 2, √3 / 2]] i a : ℝ) : ℂ), by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.ext_iff] <;> nlinarith⟩

private abbrev Q := Fin 2
private abbrev J := Fin 3
private abbrev H := HermitianMat Q ℂ
private def state (i : J) := MState.pure (ket i)

private lemma complete : ∑ i, (state i).M = (3 / 2 : ℝ) • (1 : H) := by
  apply Subtype.ext
  change (∑ i, (state i).M).mat = (3 / 2 : ℝ) • (1 : Matrix Q Q ℂ)
  rw [mat_finset_sum]
  change ∑ i, (state i).m = _
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [state, ket, Ket.apply, MState.pure_apply, Fin.sum_univ_three, Matrix.smul_apply,
      Matrix.one_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, map_ofNat]
  nlinarith

private lemma gram (i j : J) : inner ℝ (state i).M (state j).M = if i = j then 1 else 1 / 4 := by
  rw [HermitianMat.inner_eq_re_trace]
  change ((state i).m * (state j).m).trace.re = _
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;>
    norm_num [state, ket, Ket.apply, MState.pure_apply, Fin.sum_univ_two, Matrix.trace,
      Matrix.mul_apply, Complex.mul_re, Complex.mul_im, map_ofNat] <;> ring_nf <;> nlinarith

/-- **Anti-trine measurement.** Its three effects are $\tfrac23(I-|\psi_j\rangle\langle\psi_j|)$,
where $\psi_j$ is the trine ket with label $j$. Thus outcome $j$ excludes the input with that label.

Source: M. Sasaki et al., *Accessible information and optimal strategies for real symmetrical
quantum sources*, Physical Review A 59 (1999), no. 5, 3325–3335,
[DOI](https://doi.org/10.1103/PhysRevA.59.3325), read in
[arXiv:quant-ph/9812062v3, (16), Lemma 3, pp. 6–7](https://arxiv.org/pdf/quant-ph/9812062v3#page=6)
for the covariant measurement orthogonal to the input directions, here at $M=3$. -/
def antiTrine : POVM (Fin 3) (Fin 2) where
  mats i := (2 / 3 : ℝ) • (1 - (MState.pure (ket i)).M)
  nonneg i := smul_nonneg (by norm_num) (sub_nonneg.mpr (MState.pure (ket i)).le_one)
  normalized := by
    change ∑ i, (2 / 3 : ℝ) • (1 - (state i).M) = 1
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, complete]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module

variable {Y : Type*} [Fintype Y]

private def likelihood (E : POVM Y Q) (i : J) (y : Y) : ℝ := E.measure (state i) y

private lemma read_anti (i j : J) : likelihood antiTrine i j = if i = j then 0 else 1 / 2 := by
  change inner ℝ ((2 / 3 : ℝ) • (1 - (state j).M)) (state i).M = _
  rw [real_inner_smul_left, inner_sub_left, HermitianMat.one_inner, (state i).tr, gram]
  by_cases h : i = j <;> simp [h, eq_comm]
  norm_num

/-! ## B. A collision bound for each measurement outcome -/

-- Use the two real coordinates of the effect seen by the real trine. Positivity of its full
-- complex determinant bounds the real off-diagonal even when the effect is not real or rank one.
private lemma collision (E : POVM Y Q) (y : Y) :
    ∑ i, (likelihood E i y) ^ 2 ≤ (∑ i, likelihood E i y) ^ 2 / 2 := by
  let A := E.mats y
  let x := (A 0 0).re
  let z := (A 0 1).re
  let w := (A 1 1).re
  have hc : A 1 0 = star (A 0 1) := (A.H.apply 1 0).symm
  have hd (j : Q) : (A j j).im = 0 := A.im_diag_eq_zero j
  have hdet := (Complex.nonneg_iff.mp ((HermitianMat.zero_le_iff.mp (E.nonneg y)).det_nonneg)).1
  change 0 ≤ A.mat.det.re at hdet
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0).re at hdet
  simp only [hc, Complex.sub_re, Complex.mul_re, hd, RCLike.star_def, Complex.conj_re,
    Complex.conj_im] at hdet
  have hminor : z ^ 2 ≤ x * w := by dsimp only [x, w, z]; nlinarith [sq_nonneg (A 0 1).im]
  let t := √3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have eval (i : J) : likelihood E i y = ![x, (x+3*w+2*t*z)/4, (x+3*w-2*t*z)/4] i := by
    change inner ℝ A (state i).M = _
    rw [HermitianMat.inner_eq_re_trace]
    change (A.mat * (state i).m).trace.re = _
    fin_cases i <;> norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, state, ket,
      Ket.apply, MState.pure_apply, Complex.mul_re, Complex.mul_im, map_ofNat, x, w, t, z, hc, hd]
      <;> ring_nf <;> simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring
  simp_rw [eval]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp
  have eq : (x + (x+3*w+2*t*z)/4 + (x+3*w-2*t*z)/4)^2/2 -
      (x^2 + ((x+3*w+2*t*z)/4)^2 + ((x+3*w-2*t*z)/4)^2) = 3/2 * (x*w-z^2) := by
    linear_combination -(z^2/2)*ht
  linarith

/-! ## C. Joint law and mutual information -/

private def jointWeight (E : POVM Y Q) (i : J) (y : Y) := likelihood E i y / 3

private lemma jw_nonneg (E : POVM Y Q) (i : J) (y : Y) : 0 ≤ jointWeight E i y :=
  div_nonneg Prob.zero_le_coe (by norm_num)

private lemma uniformPrior (E : POVM Y Q) (i : J) : ∑ y, jointWeight E i y = 1 / 3 := by
  simp only [jointWeight, likelihood, ← Finset.sum_div, ProbDistribution.normalized]

/-- **Joint law of a trine letter and a measurement outcome.** Each input label has probability
$1/3$. The joint probability of $(i,y)$ is one third of the Born probability of outcome $y$
on the pure state $|\psi_i\rangle\langle\psi_i|$. Any finite qubit POVM is allowed.

Source: M. Sasaki et al., *Accessible information and optimal strategies for real symmetrical
quantum sources*, Physical Review A 59 (1999), no. 5, 3325–3335,
[DOI](https://doi.org/10.1103/PhysRevA.59.3325), read in
[arXiv:quant-ph/9812062v3, (3), (5)–(6), p. 2](https://arxiv.org/pdf/quant-ph/9812062v3#page=2)
for the Born probabilities and equal priors. -/
def jointLaw (E : POVM Y (Fin 2)) : PMF (Fin 3 × Y) := PMF.ofFintype
  (fun z ↦ ENNReal.ofReal ((E.measure (MState.pure (ket z.1)) z.2 : ℝ) / 3)) (by
    change ∑ z : J × Y, ENNReal.ofReal (jointWeight E z.1 z.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ jw_nonneg ..), uniformPrior]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; norm_num)]
    norm_num)

private lemma atom (E : POVM Y Q) (i : J) (y : Y) :
    ((jointLaw E) (i, y)).toReal = jointWeight E i y := ENNReal.toReal_ofReal (jw_nonneg ..)

private def mass (E : POVM Y Q) (y : Y) := ∑ i, jointWeight E i y

private def post (E : POVM Y Q) (y : Y) (i : J) := jointWeight E i y / mass E y

private lemma mass_nonneg (E : POVM Y Q) (y : Y) : 0 ≤ mass E y :=
  Finset.sum_nonneg fun _ _ ↦ jw_nonneg ..

private lemma totalMass (E : POVM Y Q) : ∑ y, mass E y = 1 := by
  unfold mass; rw [Finset.sum_comm]; simp_rw [uniformPrior]; norm_num

private lemma post_sum (E : POVM Y Q) (y : Y) (h : 0 < mass E y) : ∑ i, post E y i = 1 := by
  simp only [post, ← Finset.sum_div]; exact div_self h.ne'

private lemma post_collision (E : POVM Y Q) (y : Y) (h : 0 < mass E y) :
    ∑ i, (post E y i) ^ 2 ≤ 1 / 2 := by
  simp only [post, div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos h)).mpr
  have hc := collision E y
  simp only [jointWeight, mass, div_pow, ← Finset.sum_div]
  nlinarith only [hc]

-- The supporting line for the logarithm at 1, applied to 2rᵢ, converts the collision bound
-- into a one-bit Shannon entropy bound. A zero posterior entry contributes zero.
private lemma entropy_bound (r : J → ℝ) (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1)
    (hc : ∑ i, (r i) ^ 2 ≤ 1 / 2) : ∑ i, r i * Real.log (r i) ≤ -Real.log 2 := by
  have line (i : J) : r i * Real.log (r i) + r i * Real.log 2 ≤ 2 * (r i)^2 - r i := by
    by_cases hi : r i = 0
    · simp [hi]
    · have hp : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hi)
      have hl := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
      rw [Real.log_mul (by norm_num) hi] at hl
      nlinarith only [mul_le_mul_of_nonneg_left hl (hr i)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ line i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ht, one_mul] at hs
  linarith

private def contrib (E : POVM Y Q) (y : Y) :=
  ∑ i, jointWeight E i y * Real.log (jointWeight E i y / ((1 / 3) * mass E y))

private lemma mi_eq (E : POVM Y Q) : mutualInfo (jointLaw E) = ∑ y, contrib E y := by
  rw [mutualInfo_eq_sum]; simp_rw [atom, uniformPrior]; exact Finset.sum_comm

private lemma contrib_le (E : POVM Y Q) (y : Y) :
    contrib E y ≤ mass E y * (Real.log 3 - Real.log 2) := by
  by_cases hz : mass E y = 0
  · simp [contrib, hz]
  have hp := lt_of_le_of_ne (mass_nonneg E y) (Ne.symm hz)
  let r := post E y
  have hr (i : J) : 0 ≤ r i := div_nonneg (jw_nonneg ..) hp.le
  have hs : ∑ i, r i = 1 := post_sum _ _ hp
  have he := entropy_bound r hr hs (post_collision E y hp)
  have term (i : J) : jointWeight E i y * Real.log (jointWeight E i y / ((1 / 3) * mass E y)) =
      mass E y * (r i * Real.log 3 + r i * Real.log (r i)) := by
    have hw : jointWeight E i y = mass E y * r i := by dsimp only [r, post]; field_simp
    rw [hw, show mass E y * r i / (1 / 3 * mass E y) = 3 * r i by field_simp]
    by_cases hi : r i = 0
    · simp [hi]
    · rw [Real.log_mul (by norm_num) hi]; ring
  unfold contrib; simp_rw [term]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le; linarith

private lemma upper (E : POVM Y Q) : finiteMutualInformation (jointLaw E) ≤ Real.logb 2 3 - 1 := by
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) ↦ contrib_le E y)
  rw [← mi_eq, ← Finset.sum_mul, totalMass, one_mul, mutualInfo_eq_finiteMutualInformation] at hs
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.logb, show Real.log 3 / Real.log 2 - 1 = (Real.log 3 - Real.log 2) / Real.log 2 by
    field_simp [h₂.ne']]
  exact (le_div_iff₀ h₂).mpr hs

/-! ## D. The optimum and its attainment -/

private lemma mass_anti (y : J) : mass antiTrine y = 1 / 3 := by
  unfold mass jointWeight; simp_rw [read_anti]; fin_cases y <;> norm_num [Fin.sum_univ_three]

private lemma attain : finiteMutualInformation (jointLaw antiTrine) = Real.logb 2 3 - 1 := by
  have h (y : J) : contrib antiTrine y = (1 / 3) * Real.log (3 / 2) := by
    simp only [contrib, jointWeight, read_anti, mass_anti]
    fin_cases y <;> norm_num [Fin.sum_univ_three] <;> ring
  have he := mi_eq antiTrine; simp_rw [h] at he; rw [mutualInfo_eq_finiteMutualInformation] at he
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at he
  rw [Real.log_div (by norm_num) (by norm_num)] at he
  rw [Real.logb]; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; linarith

/-- **Accessible information of the equiprobable qubit trine.** Over all finite POVMs, the maximum
mutual information between the input label and the measurement outcome is $\log_2(3)-1$ bits.
The anti-trine measurement attains this value. Conditional on input $i$, its outcome $j$ has
probability zero for $i=j$ and one half otherwise.

Source: M. Sasaki et al., *Accessible information and optimal strategies for real symmetrical
quantum sources*, Physical Review A 59 (1999), no. 5, 3325–3335,
[DOI](https://doi.org/10.1103/PhysRevA.59.3325), read in
[arXiv:quant-ph/9812062v3, (16)–(17), Lemma 3 and the conclusion following it,
pp. 6–7](https://arxiv.org/pdf/quant-ph/9812062v3#page=6).
Their optimum is specialized here to three letters and expressed in bits rather than nats. -/
theorem accessible_information :
    IsGreatest {v : ℝ | ∃ (Y : Type) (_ : Fintype Y) (E : POVM Y (Fin 2)),
      finiteMutualInformation (jointLaw E) = v} (Real.logb 2 3 - 1) ∧
    finiteMutualInformation (jointLaw antiTrine) = Real.logb 2 3 - 1 ∧
    ∀ i j, (antiTrine.measure (MState.pure (ket i)) j : ℝ) = if i = j then 0 else 1 / 2 := by
  refine ⟨⟨⟨Fin 3, inferInstance, antiTrine, attain⟩, ?_⟩, attain, read_anti⟩
  rintro _ ⟨Y, inst, E, rfl⟩; exact upper E

end QubitTrine
