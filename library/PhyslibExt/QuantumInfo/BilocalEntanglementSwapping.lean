/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Bilocality and entanglement swapping

Two independent classical sources obey a nonlinear inequality that two noisy singlet sources
can violate in an entanglement-swapping experiment.

## i. Overview

Alice and Charlie each choose one of two binary measurements. Bob has a single measurement
with a pair of output bits. The correlator $T_{xyz}$ uses Bob's first bit for $y=0$ and his
second for $y=1$; $y$ is not an external setting for Bob. In a bilocal model the sources have
the product law $\mu\otimes\nu$. Alice depends only on the first hidden variable, Charlie only
on the second, and Bob may use both. The spaces need not be finite and the response laws can
be stochastic. Independence is not imposed on Bob's two bits.

With $I$ the average of $T_{x0z}$ and $J$ the signed average of $T_{x1z}$, bilocality implies
$\sqrt{|I|}+\sqrt{|J|}\le1$. In the quantum example Bob measures in the Bell basis between
one qubit of each noisy singlet pair. For visibilities $v_1,v_2\in[0,1]$ the values are
$I=J=v_1v_2/2$. The result characterizes **violation of this witness**; it does not give a
bilocal decomposition at or below the threshold.

## ii. Key results

* `BilocalSwapping.bilocal_bound` proves the inequality for independent probability measures
  on arbitrary measurable spaces with measurable conditional outcome probabilities.
* `BilocalSwapping.measurement_data` verifies the observables, Bell projectors and source states.
* `BilocalSwapping.swapping_values` computes the correlators and witness values; the theorem
  `BilocalSwapping.violation_iff` gives the strict threshold $v_1v_2>1/2$.

## iii. Table of contents

* A. Conditional correlations and independent sources
* B. The explicit four-qubit experiment
* C. Bilocal bound and swapping values

## iv. References

C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations in
entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1](https://arxiv.org/pdf/1112.4502v1), (5)–(6), p. 3; (18)–(20) and the
proof on p. 6; (21)–(24), p. 7; Sec. III A and (29), p. 9; (30)–(33) and the visibility
threshold on p. 10. The four-output case uses the two bit marginals of the same Bell outcome.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Finset Complex
open scoped Matrix Kronecker ComplexOrder PauliMatrix

namespace BilocalSwapping

/-! ## A. Conditional correlations and independent sources -/

/-- A correlator indexed by two outside settings and the selected middle output bit. -/
private abbrev T :=
  Bool → Bool → Bool → ℝ

/-- Sign associated to an outcome bit. -/
private def sg (x : Bool) : ℝ :=
  if x then -1 else 1

/-- **First bilocal witness.** Average the four sign correlators using Bob's first output bit:
$I=\tfrac14\sum_{x,z}T_{x0z}$. Alice's and Charlie's settings both range over the two bits.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, (21)–(24), p. 7](https://arxiv.org/pdf/1112.4502v1#page=7). -/
def firstWitness (t : Bool → Bool → Bool → ℝ) : ℝ :=
  (t false false false + t false false true + t true false false + t true false true) / 4

/-- **Second bilocal witness.** Average the four sign correlators using Bob's second output bit
with the settings-dependent sign: $J=\tfrac14\sum_{x,z}(-1)^{x+z}T_{x1z}$.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, (21)–(24), p. 7](https://arxiv.org/pdf/1112.4502v1#page=7). -/
def secondWitness (t : Bool → Bool → Bool → ℝ) : ℝ :=
  (t false true false - t false true true - t true true false + t true true true) / 4

variable {L R : Type*} [MeasurableSpace L] [MeasurableSpace R]

/-- Product-source average of three conditional sign means. -/
private def tri (μ : Measure L) (ν : Measure R) (A : Bool → L → ℝ) (B : Bool → L × R → ℝ)
    (C : Bool → R → ℝ) : T := fun x y z ↦ ∫ ω, A x ω.1 * B y ω * C z ω.2 ∂μ.prod ν

/-- Half-sum or half-difference of the two response means of an outside party. -/
private def pm {X : Type*} (a : Bool → X → ℝ) (b : Bool) (x : X) :=
  (a false x + sg b * a true x) / 2

private lemma both (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(u + v) / 2| + |(u - v) / 2| ≤ 1 := by
  rw [abs_le] at hu hv; rw [abs_div, abs_div]; norm_num
  rcases le_total 0 (u + v) with hp | hp <;> rcases le_total 0 (u - v) with hm | hm
  · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith
  · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith
  · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith
  · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith

private lemma pm_both {X : Type*} (a : Bool → X → ℝ) (ha : ∀ i x, |a i x| ≤ 1) (x : X) :
    |pm a false x| + |pm a true x| ≤ 1 := by
  simpa [pm, sg, sub_eq_add_neg] using both _ _ (ha false x) (ha true x)

private lemma pm_le {X : Type*} (a : Bool → X → ℝ) (ha : ∀ i x, |a i x| ≤ 1) (i : Bool)
    (x : X) : |pm a i x| ≤ 1 := by
  have h := pm_both a ha x
  cases i <;> linarith [abs_nonneg (pm a false x), abs_nonneg (pm a true x)]

private lemma pm_meas {X : Type*} [MeasurableSpace X] (a : Bool → X → ℝ)
    (ha : ∀ i, Measurable (a i)) (b : Bool) : Measurable (pm a b) :=
  ((ha false).add ((measurable_const.mul (ha true)))).div_const 2

private lemma integ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)

-- The middle party can use both hidden variables. Only after dropping its bounded sign
-- does the absolute-value bound factor into two independent integrals.
private lemma tri_bound (μ : Measure L) (ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : L → ℝ) (b : L × R → ℝ) (c : R → ℝ) (ma : Measurable a)
    (mb : Measurable b) (mc : Measurable c) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hc : ∀ x, |c x| ≤ 1) :
    |∫ ω, a ω.1 * b ω * c ω.2 ∂μ.prod ν| ≤ (∫ x, |a x| ∂μ) * (∫ z, |c z| ∂ν) := by
  have dom (ω : L × R) : |a ω.1 * b ω * c ω.2| ≤ |a ω.1| * |c ω.2| := by
    simp only [abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (hb ω)
  have bd (ω : L × R) : |a ω.1| * |c ω.2| ≤ 1 :=
    (mul_le_of_le_one_right (abs_nonneg _) (hc _)).trans (ha _)
  have h1 :=
    integ (μ.prod ν) ((ma.comp measurable_fst).mul mb |>.mul (mc.comp measurable_snd))
      (fun ω ↦ (dom ω).trans (bd ω))
  have h2 :=
    integ (μ.prod ν)
      (((continuous_abs.measurable.comp ma).comp measurable_fst).mul
        ((continuous_abs.measurable.comp mc).comp measurable_snd))
      (fun ω ↦ by simpa [abs_mul] using bd ω)
  rw [← integral_prod_mul]
  refine
    (norm_integral_le_integral_norm (μ := μ.prod ν)
          (fun ω : L × R ↦ a ω.1 * b ω * c ω.2)).trans
      ?_
  exact integral_mono h1.norm h2 dom

/-- Source average of the absolute half-sum or half-difference. -/
private def av {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : Bool → X → ℝ)
    (b : Bool) :=
  ∫ x, |pm a b x| ∂μ

private lemma avsum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (a : Bool → X → ℝ) (ma : ∀ i, Measurable (a i))
    (ha : ∀ i x, |a i x| ≤ 1) : av μ a false + av μ a true ≤ 1 := by
  have h (i : Bool) := (integ μ (pm_meas a ma i) (pm_le a ha i)).abs; unfold av
  rw [← integral_add (h false) (h true)]
  convert
    integral_mono ((h false).add (h true)) (integrable_const (1 : ℝ))
      (fun x ↦ pm_both a ha x) using
    1
  simp

private lemma cs (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : u + v ≤ 1) (hc : w + z ≤ 1) : Real.sqrt (u * w) + Real.sqrt (v * z) ≤ 1 := by
  rw [Real.sqrt_mul hu, Real.sqrt_mul hv]
  have h := sq_nonneg (Real.sqrt u * Real.sqrt z - Real.sqrt v * Real.sqrt w)
  have hyp := (mul_le_of_le_one_right (add_nonneg hu hv) hc).trans ha
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt hw, Real.sq_sqrt hz,
    show
      (Real.sqrt u * Real.sqrt w + Real.sqrt v * Real.sqrt z) ^ 2 +
          (Real.sqrt u * Real.sqrt z - Real.sqrt v * Real.sqrt w) ^ 2 =
        (u + v) * (w + z)
      by
      ring_nf
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt hw, Real.sq_sqrt hz]]

private lemma lin {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g h k : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (b : Bool) :
    ((∫ x, f x ∂μ) + sg b * (∫ x, g x ∂μ) + sg b * (∫ x, h x ∂μ) + (∫ x, k x ∂μ)) / 4 =
      ∫ x, (f x + sg b * g x + sg b * h x + k x) / 4 ∂μ :=
  by
  rw [integral_div]
  erw [integral_add ((hf.add (hg.const_mul (sg b))).add (hh.const_mul (sg b))) hk,
    integral_add (hf.add (hg.const_mul (sg b))) (hh.const_mul (sg b)),
    integral_add hf (hg.const_mul (sg b)), integral_const_mul, integral_const_mul]

private lemma full (μ : Measure L) (ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : Bool → L → ℝ) (B : Bool → L × R → ℝ) (C : Bool → R → ℝ)
    (ma : ∀ i, Measurable (A i)) (mb : ∀ i, Measurable (B i)) (mc : ∀ i, Measurable (C i))
    (ha : ∀ i x, |A i x| ≤ 1) (hb : ∀ i x, |B i x| ≤ 1) (hc : ∀ i x, |C i x| ≤ 1) :
    Real.sqrt |firstWitness (tri μ ν A B C)| + Real.sqrt |secondWitness (tri μ ν A B C)| ≤ 1 := by
  let f := fun x y z (ω : L × R) ↦ A x ω.1 * B y ω * C z ω.2
  have it (x y z : Bool) : Integrable (f x y z) (μ.prod ν) := by
    refine integ _ ?_ ?_
    · exact ((ma x).comp measurable_fst |>.mul (mb y)).mul ((mc z).comp measurable_snd)
    intro ω; simp only [f, abs_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by
        gcongr <;>
          first
          | exact ha _ _
          | exact hb _ _
          | exact hc _ _
      _ = _ := by ring
  have eq (y : Bool) :
    (if y then secondWitness (tri μ ν A B C) else firstWitness (tri μ ν A B C)) =
      ∫ ω, pm A y ω.1 * B y ω * pm C y ω.2 ∂μ.prod ν := by
    have hh :=
      lin (μ.prod ν) _ _ _ _ (it false y false) (it false y true) (it true y false)
        (it true y true) y
    have he (ω : L × R) :
      (f false y false ω + sg y * f false y true ω + sg y * f true y false ω +
            f true y true ω) /
          4 =
        pm A y ω.1 * B y ω * pm C y ω.2 :=
      by cases y <;> simp [pm, f, sg] <;> ring
    simp_rw [he] at hh
    cases y <;> simpa [tri, firstWitness, secondWitness, f, sg, sub_eq_add_neg, add_assoc] using hh
  have bd (y : Bool) :
    |if y then secondWitness (tri μ ν A B C) else firstWitness (tri μ ν A B C)| ≤
      av μ A y * av ν C y :=
    by
    rw [eq]
    exact
      tri_bound μ ν _ _ _ (pm_meas A ma y) (mb y) (pm_meas C mc y) (pm_le A ha y) (hb y)
        (pm_le C hc y)
  refine
    (add_le_add (Real.sqrt_le_sqrt (bd false)) (Real.sqrt_le_sqrt (bd true))).trans ?_
  apply cs <;>
    first
    | exact integral_nonneg (fun x ↦ abs_nonneg _)
    | exact avsum μ A ma ha
    | exact avsum ν C mc hc

/-- **Conditional sign of a response bit.** For a finite outcome law depending on a hidden
state, select one bit of the outcome. Its sign has expectation $P(0)-P(1)$. Selecting one of
Bob's two bits uses its marginal, without assuming his two outputs are independent.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, (5)–(6), p. 3](https://arxiv.org/pdf/1112.4502v1#page=3), the proof after
(18)–(20), p. 6, and (21)–(24), p. 7. -/
def signMean {S K : Type*} [Fintype K] (q : S → PMF K) (bit : K → Bool) (s : S) : ℝ :=
  ∑ k, (if bit k then (-1 : ℝ) else 1) * ((q s) k).toReal

private lemma mean_le {S K : Type*} [Fintype K] (q : S → PMF K) (bit : K → Bool) (s : S) :
    |signMean q bit s| ≤ 1 := by
  rw [signMean]; refine (abs_sum_le_sum_abs ..).trans ?_
  have eq (k : K) : |(if bit k then (-1 : ℝ) else 1) * ((q s) k).toReal| = ((q s) k).toReal := by
    cases h : bit k <;> simp [abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [eq]
  exact
    le_of_eq
      (by
        rw [← ENNReal.toReal_sum (fun i _ ↦ (q s).apply_ne_top i), ←
          tsum_fintype (L := .unconditional K), (q s).tsum_coe, ENNReal.toReal_one])

private lemma mean_meas {S K : Type*} [MeasurableSpace S] [Fintype K] (q : S → PMF K)
    (bit : K → Bool) (h : ∀ k, Measurable fun s ↦ ((q s) k).toReal) :
    Measurable (signMean q bit) := by
  unfold signMean
  exact Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.mul (h i))

/-! ## B. The explicit four-qubit experiment -/

/-- Basis labels of one qubit. -/
private abbrev Q :=
  Fin 2

/-- Two-qubit computational basis. -/
private abbrev Pair :=
  Q × Q

/-- Square complex matrices in a finite basis. -/
private abbrev Mat (D : Type*) :=
  Matrix D D ℂ

/-- Bit-flip Pauli observable. -/
private def X : Mat Q :=
  σ1

/-- Computational sign Pauli observable. -/
private def Z : Mat Q :=
  σ3

/-- Normalization for an equal superposition or a tilted measurement axis. -/
private def c : ℝ :=
  (Real.sqrt 2)⁻¹

private lemma c2 : c * c = 1 / 2 := by
  unfold c
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Outer-party observable in the $XZ$ plane. -/
private def setting (i : Bool) : Mat Q :=
  c • (Z + sg i • X)

/-- Real amplitude of a Bell ket with its two output labels. -/
private def vec (u v : Bool) (i : Pair) : ℂ :=
  (c : ℂ) * (if decide (i.1 = i.2) = !u then (if i.1 = 0 then 1 else (sg v : ℂ)) else 0)

/-- Rank-one projector of one of the four Bell kets. -/
private def bell (u v : Bool) : Mat Pair :=
  Matrix.vecMulVec (vec u v) (star (vec u v))

/-- **Bell measurement with one pair of output bits.** For labels $(u,w)=00,01,10,11$ the
four effects are the projectors on $\Phi^+,\Phi^-,\Psi^+,\Psi^-$, respectively. In each ket
the first bit fixes whether the basis indices match, and the second fixes the relative sign.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, p. 9](https://arxiv.org/pdf/1112.4502v1#page=9). -/
def bellProjector (u w : Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let e := fun i : Fin 2 × Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (if decide (i.1 = i.2) = !u then
      (if i.1 = 0 then 1 else ((if w then (-1 : ℝ) else 1) : ℂ)) else 0)
  Matrix.vecMulVec e (star e)

private lemma bellForm (u w : Bool) : bellProjector u w = bell u w := by
  unfold bellProjector bell
  have e (i : Pair) : vec u w i = ((Real.sqrt 2)⁻¹ : ℝ) *
      (if decide (i.1 = i.2) = !u then
        (if i.1 = 0 then 1 else ((if w then (-1 : ℝ) else 1) : ℂ)) else 0) := by
    cases w <;> simp [vec, c, sg]
  rw [funext e]

/-- **Noisy singlet source in the swapping experiment.** With visibility $0\le v\le1$,
use $v|\Psi^-\rangle\langle\Psi^-|+(1-v)I_4/4$ on each source pair independently.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, (29), p. 9](https://arxiv.org/pdf/1112.4502v1#page=9), and
(30)–(33), p. 10. -/
def noisySinglet (v : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  v • bellProjector true true + ((1 - v) / 4 : ℝ) • 1

/-- Signed sum of the Bell effects for one selected bit. -/
private def parity (y : Bool) : Mat Pair :=
  ∑ u : Bool, ∑ v : Bool, (sg (if y then v else u)) • bell u v

/-- Single-qubit Pauli factor of the associated Bell parity. -/
private def axis (y : Bool) :=
  if y then X else Z

private lemma cC : (c : ℂ) * (c : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, c2]; norm_num

private lemma bell_sum : (∑ u : Bool, ∑ v : Bool, bell u v) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bell, vec, Matrix.vecMulVec, sg, Matrix.one_apply, Fintype.sum_bool,
      Complex.star_def, ← mul_assoc, cC]

private lemma parity_eq (y : Bool) : parity y = axis y ⊗ₖ axis y := by
  ext ⟨i, j⟩ ⟨k, l⟩
  cases y <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [parity, bell, vec, Matrix.vecMulVec, sg, axis, X, Z, PauliMatrix.pauliMatrix,
      Fintype.sum_bool, Complex.star_def, Complex.real_smul, ← mul_assoc, cC]

private lemma ortho (u v u' v' : Bool) :
    bell u v * bell u' v' = if (u, v) = (u', v') then bell u v else 0 := by
  unfold bell; rw [Matrix.vecMulVec_mul_vecMulVec]
  have h : star (vec u v) ⬝ᵥ vec u' v' = if (u, v) = (u', v') then 1 else 0 := by
    cases u <;> cases v <;> cases u' <;> cases v' <;>
      norm_num [vec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sg,
        Complex.star_def, cC]
  rw [h]; by_cases he : (u, v) = (u', v')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; simp
  · simp only [ite_eq_right he, zero_smul]; ext i j; simp

private lemma bell_pos (u v : Bool) : (bell u v).PosSemidef := by
  let M : Matrix Pair Unit ℂ := .of fun i _ ↦ vec u v i
  have he : bell u v = M * Mᴴ := by
    ext i j
    simp [bell, M, Matrix.mul_apply, Matrix.vecMulVec, Matrix.conjTranspose_apply]
  rw [he]; exact Matrix.posSemidef_self_mul_conjTranspose M

private lemma bell_tr (u v : Bool) : (bell u v).trace = 1 := by
  cases u <;> cases v <;>
    norm_num [bell, Matrix.trace, Matrix.vecMulVec, vec, Fintype.sum_prod_type,
      Fin.sum_univ_two, sg, Complex.star_def, cC]

private lemma snorm {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    (noisySinglet v).PosSemidef ∧ (noisySinglet v).trace = 1 := by
  refine
    ⟨?_, ?_⟩
  · rw [noisySinglet, bellForm]; exact ((bell_pos true true).smul hv.1).add
        (Matrix.PosSemidef.one.smul (div_nonneg (sub_nonneg.mpr hv.2) (by norm_num)))
  simp [noisySinglet, bellForm, Matrix.trace_add, Matrix.trace_smul, bell_tr, Complex.real_smul,
    Fintype.card_prod]

private lemma setting_ok (i : Bool) :
    (setting i).IsHermitian ∧ setting i * setting i = 1 := by
  constructor
  · ext j k
    cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [setting, Z, X, PauliMatrix.pauliMatrix, sg, Matrix.conjTranspose_apply,
        Complex.real_smul, Complex.star_def]
  · ext j k
    cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [setting, Z, X, PauliMatrix.pauliMatrix, sg, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul, cC]

/-- Four-qubit observable in source-pair order, with the middle matrix on the two inner qubits. -/
private def onFour (a : Mat Q) (b : Mat Pair) (c' : Mat Q) : Mat (Pair × Pair) :=
  .of fun i j ↦ a i.1.1 j.1.1 * b (i.1.2, i.2.1) (j.1.2, j.2.1) * c' i.2.2 j.2.2

/-- Real trace of the product source density against the complete network observable. -/
private def quantum (v₁ v₂ : ℝ) : T := fun x y z ↦
  ((noisySinglet v₁ ⊗ₖ noisySinglet v₂) * onFour (setting x) (parity y) (setting z)).trace.re

private lemma four_prod (a b c' d : Mat Q) :
    onFour a (b ⊗ₖ c') d = (a ⊗ₖ b) ⊗ₖ (c' ⊗ₖ d) := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨u, v⟩, w, t⟩
  simp [onFour, mul_assoc]

/-- Setting sign for an $X$ correlation and the constant one for a $Z$ correlation. -/
private def factor (i y : Bool) : ℂ :=
  (if y then (sg i : ℂ) else 1)

-- Compute the two possible orientations of a source pair. The first source connects
-- Alice to Bob, while the second connects Bob to Charlie.
private lemma sig (i y : Bool) (v : ℝ) :
    (noisySinglet v * (setting i ⊗ₖ axis y)).trace = -(v : ℂ) * (c : ℂ) * factor i y ∧
      (noisySinglet v * (axis y ⊗ₖ setting i)).trace = -(v : ℂ) * (c : ℂ) * factor i y := by
  have calc1 (A B : Mat Q) :
    (noisySinglet v * (A ⊗ₖ B)).trace =
      (v : ℂ) * ((bell true true) * (A ⊗ₖ B)).trace +
        (((1 - v) / 4 : ℝ) : ℂ) * (A ⊗ₖ B).trace := by
    simp [noisySinglet, bellForm, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul]
  cases i <;> cases y <;> rw [calc1, calc1] <;>
      norm_num [bell, vec, Matrix.vecMulVec, sg, axis, setting, X, Z, PauliMatrix.pauliMatrix,
        Matrix.trace,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul,
        Complex.star_def, factor, cC] <;>
    first
    | exact Or.inl (by ring)
    | ring

private lemma correlations (x y z : Bool) (v₁ v₂ : ℝ) :
    quantum v₁ v₂ x y z = v₁ * v₂ / 2 * (if y then sg x * sg z else 1) := by
  unfold quantum
  rw [parity_eq, four_prod, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    (sig x y v₁).1, (sig z y v₂).2]
  cases y <;> cases x <;> cases z <;> simp [factor, sg, Complex.mul_re, Complex.mul_im] <;>
    linear_combination (2 * v₁ * v₂) * c2 / 2

/-! ## C. Bilocal bound and swapping values -/

/-- **Correlators of a stochastic bilocal model.** When $\mu,\nu$ are probability measures on
arbitrary measurable spaces and the conditional outcome probabilities are measurable, the hidden
variables have joint law $\mu\otimes\nu$. Conditional on them, Alice's binary response law
depends only on her setting $x$ and $\lambda_1$, Charlie's only on $z$ and $\lambda_2$,
and Bob has a single four-outcome law depending on both. Integrating the product of the
three local sign means gives $T_{xyz}$. The index $y$ selects one of Bob's bits.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, (5)–(6), p. 3](https://arxiv.org/pdf/1112.4502v1#page=3), the proof after
(18)–(20), p. 6, and (21)–(24), p. 7. -/
def bilocalCorrelator (μ : Measure L) (ν : Measure R) (A : Bool → L → PMF Bool)
    (B : L × R → PMF (Bool × Bool)) (C : Bool → R → PMF Bool) : Bool → Bool → Bool → ℝ :=
  fun x y z ↦ ∫ ω, signMean (A x) id ω.1 * signMean B (fun b ↦ if y then b.2 else b.1) ω *
    signMean (C z) id ω.2 ∂μ.prod ν

/-- **Four-output bilocality inequality.** For any independent probability measures and any
stochastic local response laws whose individual outcome probabilities are measurable, the
four-output witness satisfies $\sqrt{|I|}+\sqrt{|J|}\le1$. The hidden spaces may be infinite.
The same pair-valued Bob response appears in both witness terms. The probability measures
are normalized and the source distribution does not depend on the chosen settings.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, (5)–(6), p. 3](https://arxiv.org/pdf/1112.4502v1#page=3), the proof after
(18)–(20), p. 6, and (21)–(24), p. 7. -/
theorem bilocal_bound (μ : Measure L) (ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : Bool → L → PMF Bool) (B : L × R → PMF (Bool × Bool))
    (C : Bool → R → PMF Bool) (hA : ∀ x a, Measurable fun l ↦ (A x l a).toReal)
    (hB : ∀ b, Measurable fun l ↦ (B l b).toReal)
    (hC : ∀ z c, Measurable fun l ↦ (C z l c).toReal) :
    let T := bilocalCorrelator μ ν A B C
    Real.sqrt |firstWitness T| + Real.sqrt |secondWitness T| ≤ 1 := by
  exact full μ ν (fun x ↦ signMean (A x) id) (fun y ↦ signMean B (fun b ↦ if y then b.2 else b.1))
    (fun z ↦ signMean (C z) id) (fun x ↦ mean_meas _ _ (hA x)) (fun y ↦ mean_meas _ _ hB)
    (fun z ↦ mean_meas _ _ (hC z)) (fun x ↦ mean_le _ _) (fun y ↦ mean_le _ _)
    (fun z ↦ mean_le _ _)

/-- **Outer qubit observables.** Alice and Charlie measure $(Z+X)/\sqrt2$ for setting zero
and $(Z-X)/\sqrt2$ for setting one, with outputs given by the two eigenvalue signs.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, p. 9](https://arxiv.org/pdf/1112.4502v1#page=9). -/
def outerObservable (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2)⁻¹ • (σ3 + (if x then (-1 : ℝ) else 1) • σ1)

/-- **Unconditioned four-qubit sign correlator.** Order the four qubits as $(A,B_1,B_2,C)$
and take the trace against the product source density. The middle operator is the signed sum
of all four Bell projectors, with sign given by bit $y$ of their two-bit outcome; no Bell
result is discarded. The outer operators act on Alice and Charlie only.
For $v_1,v_2\in[0,1]$, these are the unconditioned sign correlations of the two noisy singlets.
The trace formulas also hold algebraically for arbitrary real $v_1,v_2$.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, (29), p. 9](https://arxiv.org/pdf/1112.4502v1#page=9), and
(30)–(33), p. 10. -/
def swappingCorrelator (v₁ v₂ : ℝ) (x y z : Bool) : ℝ :=
  let M := ∑ u : Bool, ∑ w : Bool,
    (if (if y then w else u) then (-1 : ℝ) else 1) • bellProjector u w
  ((noisySinglet v₁ ⊗ₖ noisySinglet v₂) * Matrix.of (fun i j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
    outerObservable x i.1.1 j.1.1 * M (i.1.2, i.2.1) (j.1.2, j.2.1) *
      outerObservable z i.2.2 j.2.2)).trace.re

private lemma settingForm (i : Bool) : outerObservable i = setting i := rfl

private lemma quantumForm (v₁ v₂ : ℝ) : swappingCorrelator v₁ v₂ = quantum v₁ v₂ := by
  funext x y z; simp only [swappingCorrelator, settingForm, bellForm]; rfl

/-- **Measurement and normalization of the swapping experiment.** For physical visibility the
source density is positive and has trace one. Alice's and Charlie's two observables are
Hermitian involutions. Bob's four Bell projectors have trace one, are positive, are pairwise
orthogonal, and sum to the identity on his two qubits.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, (29), p. 9](https://arxiv.org/pdf/1112.4502v1#page=9), and
(30)–(33), p. 10. -/
lemma measurement_data {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    (noisySinglet v).PosSemidef ∧ (noisySinglet v).trace = 1 ∧
    (∀ x, (outerObservable x).IsHermitian ∧ outerObservable x * outerObservable x = 1) ∧
    (∀ u w, (bellProjector u w).PosSemidef ∧ (bellProjector u w).trace = 1) ∧
    (∀ u w a b, bellProjector u w * bellProjector a b =
      if (u, w) = (a, b) then bellProjector u w else 0) ∧
    (∑ u : Bool, ∑ w : Bool, bellProjector u w) = 1 :=
  by
  simp only [settingForm, bellForm]
  exact ⟨(snorm hv).1, (snorm hv).2, setting_ok, fun u w ↦ ⟨bell_pos u w, bell_tr u w⟩,
    ortho, bell_sum⟩

/-- **Werner-pair swapping correlators.** For the product of two noisy singlets, the specified
outer observables and the complete Bell measurement give $T_{x0z}=v_1v_2/2$ and
$T_{x1z}=(-1)^{x+z}v_1v_2/2$. The unsigned and signed witness averages therefore both equal
$v_1v_2/2$. For $v_1,v_2\in[0,1]$, these are the unconditioned sign correlations of the two
noisy singlets. The trace formulas also hold algebraically for arbitrary real $v_1,v_2$.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A, (29), p. 9](https://arxiv.org/pdf/1112.4502v1#page=9), and
(30)–(33), p. 10. -/
theorem swapping_values (v₁ v₂ : ℝ) :
    let T := swappingCorrelator v₁ v₂
    (∀ x y z, T x y z = v₁ * v₂ / 2 * (if y then
      (if x then (-1 : ℝ) else 1) * (if z then (-1 : ℝ) else 1) else 1)) ∧
    firstWitness T = v₁ * v₂ / 2 ∧ secondWitness T = v₁ * v₂ / 2 := by
  rw [quantumForm]; dsimp only
  refine ⟨fun x y z ↦ correlations x y z v₁ v₂, ?_, ?_⟩
  · simp [firstWitness, correlations]; ring
  · simp [secondWitness, correlations, sg]; ring

/-- **Visibility threshold for violation of the specified witness.** For physical source
visibilities $v_1,v_2\in[0,1]$, the complete Bell experiment has
$\sqrt{|I|}+\sqrt{|J|}>1$ exactly when $v_1v_2>1/2$. This is a test for nonbilocality,
not a construction of a bilocal model when the inequality is not violated.

Source: C. Branciard, D. Rosset, N. Gisin and S. Pironio, *Bilocal versus nonbilocal correlations
in entanglement-swapping experiments*, Phys. Rev. A 85 (2012), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.85.032119), read in
[arXiv:1112.4502v1, Sec. III A 1, (31)–(33) and following
text, p. 10](https://arxiv.org/pdf/1112.4502v1#page=10). -/
theorem violation_iff {v₁ v₂ : ℝ} (h₁ : v₁ ∈ Set.Icc 0 1) (h₂ : v₂ ∈ Set.Icc 0 1) :
    let T := swappingCorrelator v₁ v₂
    1 < Real.sqrt |firstWitness T| + Real.sqrt |secondWitness T| ↔ 1 / 2 < v₁ * v₂ := by
  obtain ⟨_, hi, hj⟩ := swapping_values v₁ v₂
  have hnn := div_nonneg (mul_nonneg h₁.1 h₂.1) (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only; rw [hi, hj, abs_of_nonneg hnn]
  have h := Real.sq_sqrt (div_nonneg (mul_nonneg h₁.1 h₂.1) (by norm_num : (0 : ℝ) ≤ 2))
  have hn := Real.sqrt_nonneg (v₁ * v₂ / 2); constructor <;> intro h' <;> nlinarith

end BilocalSwapping
