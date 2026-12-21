/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.CapacityKLRadius
public import MathlibExt.InformationTheory.GallagerExponent
public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.InformationTheory.PolarTransform
public import MathlibExt.InformationTheory.SymmetricChannelCapacity
public import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Symmetric binary-input channels and the Bhattacharyya parameter

A binary-input channel `W : Bool → PMF α` has two output laws, `W false` and `W true`, at the
inputs `0` and `1`. It is symmetric when an involution `σ` of the output alphabet carries one law
to the other: `W(y | 1) = W(σ(y) | 0)`. Its Bhattacharyya parameter is
`Z(W) = ∑ y, √(W(y | 0) W(y | 1))` and its symmetric capacity is
`I(W) = ∑ y, ∑ x, (1/2) W(y | x) log₂ (W(y | x) / ((1/2) W(y | 0) + (1/2) W(y | 1)))`.

## Main results

* `bhattacharyyaParameter_mem_Icc`: `Z(W) ∈ [0, 1]`.
* `mlError_le_bhattacharyyaParameter`: `Z(W)` bounds the error probability of every
  maximum-likelihood decision on one channel use.
* `symmetricCapacity_eq_symmetricCapacitySum`: on a finite output alphabet, `I(W)` is the mutual
  information in bits under a uniform input (`symmetricCapacity`).
* `mutualInfoNats_channelKernel_uniform`: on a finite or countable output alphabet, `I(W) ln 2`
  is the mutual information in nats under a uniform input.
* `IsSymmetricChannel.isGreatest_mutualInfoNats`: for a symmetric channel on a finite or
  countable output alphabet, `I(W) ln 2` is the largest mutual information over all input laws.

## References

* [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv]
-/

@[expose] public section

namespace InformationTheory.PolarTransform

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Real MathlibExt.InformationTheory.GallagerExponent

variable {α : Type*}

/-- **Symmetric binary-input channel.** A binary-input channel `W : Bool → PMF α`, whose output
laws at the inputs `0` and `1` are `W false` and `W true`, is symmetric when some involution `σ`
of the output alphabet (`σ (σ y) = y` for every `y`) satisfies `W(y | 1) = W(σ(y) | 0)` for every
output `y`. The output alphabet is any type.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], the
  definition of a symmetric channel.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
def IsSymmetricChannel (W : Bool → PMF α) : Prop :=
  ∃ σ : α → α, Function.Involutive σ ∧ ∀ y, W true y = W false (σ y)

/-- **Bhattacharyya parameter.** For a binary-input channel `W : Bool → PMF α` on any output
alphabet, `Z(W) = ∑ y, √(W(y | 0) W(y | 1))`, where `W(y | 0)` and `W(y | 1)` are the masses of
`y` under `W false` and `W true`, and the sum of these nonnegative terms runs over `α`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], the
  definition of `Z(W)`.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
noncomputable def bhattacharyyaParameter (W : Bool → PMF α) : ℝ :=
  ∑' y, √((W false y).toReal * (W true y).toReal)

private theorem summable_toReal (p : PMF α) : Summable fun y ↦ (p y).toReal :=
  ENNReal.summable_toReal (by simp)

private theorem tsum_toReal (p : PMF α) : ∑' y, (p y).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun y ↦ PMF.apply_ne_top _ y), PMF.tsum_coe, ENNReal.toReal_one]

private theorem sqrt_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 := by
  have h := NNReal.coe_le_coe.mpr (NNReal.sqrt_mul_le_half_add a.toNNReal b.toNNReal)
  rw [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, Real.coe_toNNReal a ha,
    Real.coe_toNNReal b hb, NNReal.coe_ofNat] at h
  exact h

private theorem summable_sqrt (W : Bool → PMF α) :
    Summable fun y ↦ √((W false y).toReal * (W true y).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ sqrt_mul_le _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (((summable_toReal (W false)).add (summable_toReal (W true))).div_const 2)

/-- **The Bhattacharyya parameter lies in `[0, 1]`.** For a binary-input channel `W` on any
output alphabet, `0 ≤ Z(W) ≤ 1`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], which
  states it without a proof. The proof, by `√(ab) ≤ (a + b)/2` termwise, is derived here.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
theorem bhattacharyyaParameter_mem_Icc (W : Bool → PMF α) :
    bhattacharyyaParameter W ∈ Set.Icc 0 1 := by
  have h0 := summable_toReal (W false)
  have h1 := summable_toReal (W true)
  refine ⟨tsum_nonneg fun _ ↦ Real.sqrt_nonneg _, ?_⟩
  calc bhattacharyyaParameter W ≤ ∑' y, ((W false y).toReal + (W true y).toReal) / 2 :=
        (summable_sqrt W).tsum_le_tsum
          (fun y ↦ sqrt_mul_le _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ((h0.add h1).div_const 2)
    _ = 1 := by
        rw [tsum_div_const, h0.tsum_add h1, tsum_toReal, tsum_toReal]
        norm_num

/-- **The Bhattacharyya parameter bounds the maximum-likelihood error.** Let `W` be a
binary-input channel on any output alphabet and `d` a maximum-likelihood decision rule:
`W(y | x) ≤ W(y | d(y))` for every input `x` and output `y`, with ties broken in any way. For
each input `x`, the probability that `d` errs when `x` is sent, the sum of `W(y | x)` over the
outputs `y` with `d(y) ≠ x`, is at most `Z(W)`. Hence, when one uniformly random bit `x` is sent
over `W` once, the probability that `d` errs, the sum over `x` of `1/2` times that sum, is at most
`Z(W)`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], which
  states without a proof that `Z(W)` bounds the probability of maximum-likelihood decision error
  when `W` is used once to send a `0` or a `1`. The bound for each input, and the proofs, are
  derived here.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
theorem mlError_le_bhattacharyyaParameter (W : Bool → PMF α) (d : α → Bool)
    (hd : ∀ x y, W x y ≤ W (d y) y) :
    (∀ x, ∑' y, (if d y ≠ x then (W x y).toReal else 0) ≤ bhattacharyyaParameter W) ∧
      ∑ x, (1 / 2) * ∑' y, (if d y ≠ x then (W x y).toReal else 0) ≤
        bhattacharyyaParameter W := by
  have hx (x : Bool) :
      ∑' y, (if d y ≠ x then (W x y).toReal else 0) ≤ bhattacharyyaParameter W := by
    refine ((summable_toReal (W x)).of_nonneg_of_le (fun y ↦ by split_ifs <;> simp)
      (fun y ↦ by split_ifs <;> simp)).tsum_le_tsum (fun y ↦ ?_) (summable_sqrt W)
    split_ifs with h
    · have hdy : d y = !x := by cases x <;> cases hy : d y <;> simp_all
      have hle : (W x y).toReal ≤ (W (!x) y).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hdy ▸ hd x y)
      have a0 : 0 ≤ (W x y).toReal := ENNReal.toReal_nonneg
      calc (W x y).toReal = √((W x y).toReal * (W x y).toReal) := (Real.sqrt_mul_self a0).symm
        _ ≤ √((W x y).toReal * (W (!x) y).toReal) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle a0)
        _ = √((W false y).toReal * (W true y).toReal) := by cases x <;> simp [mul_comm]
    · exact Real.sqrt_nonneg _
  refine ⟨hx, ?_⟩
  rw [Fintype.sum_bool]
  linarith [hx true, hx false]

/-- **Symmetric capacity.** For a binary-input channel `W : Bool → PMF α` on any output alphabet,
`I(W) = ∑ y, ∑ x, (1/2) W(y | x) log₂ (W(y | x) / ((1/2) W(y | 0) + (1/2) W(y | 1)))`, where a
term with `W(y | x) = 0` contributes `0` and the outer sum runs over `α` (the real sum `tsum`,
which by convention is `0` for a family that is not summable).

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], where
  this sum, with base-2 logarithms, defines `I(W)`.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
noncomputable def symmetricCapacitySum (W : Bool → PMF α) : ℝ :=
  ∑' y, ∑ x, (1 / 2) * (W x y).toReal *
    logb 2 ((W x y).toReal / ((1 / 2) * (W false y).toReal + (1 / 2) * (W true y).toReal))

private theorem uniformChannelJoint_eq (W : Bool → PMF α) :
    uniformChannelJoint W = channelJoint W (PMF.uniformFintype Bool) :=
  rfl

private theorem toReal_uniformFintype_bool (x : Bool) :
    (PMF.uniformFintype Bool x).toReal = 1 / 2 := by
  simp [PMF.uniformFintype_apply]

/-- **On a finite alphabet, the symmetric capacity is the mutual information under a uniform
input.** For a binary-input channel `W` with a finite output alphabet, `symmetricCapacity W`,
the mutual information in bits of the joint law of a uniform input bit and
the output, equals the sum `I(W)` of `symmetricCapacitySum`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], where
  the sum defines `I(W)`. Its equality with the mutual information under a uniform input is
  derived here.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
theorem symmetricCapacity_eq_symmetricCapacitySum [Fintype α] (W : Bool → PMF α) :
    symmetricCapacity W = symmetricCapacitySum W := by
  have hJ (x : Bool) (y : α) :
      (uniformChannelJoint W (x, y)).toReal = (1 / 2) * (W x y).toReal := by
    rw [uniformChannelJoint_eq, channelJoint_apply, ENNReal.toReal_mul,
      toReal_uniformFintype_bool]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := mutualInfo_eq_sum (uniformChannelJoint W)
  rw [mutualInfo] at h
  rw [symmetricCapacitySum, tsum_fintype, symmetricCapacity, eq_div_of_mul_eq hlog2 h,
    Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hJ, ← Finset.mul_sum, sum_toReal_eq_one, Fintype.sum_bool]
  rw [mul_one, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.logb, mul_div_assoc]
  ring_nf

/-- The output law of a uniform input bit. -/
private noncomputable def uniformOutput (W : Bool → PMF α) : PMF α :=
  (PMF.uniformFintype Bool).bind W

private theorem uniformOutput_apply (W : Bool → PMF α) (y : α) :
    uniformOutput W y = 2⁻¹ * W true y + 2⁻¹ * W false y := by
  rw [uniformOutput, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformFintype_apply]

private theorem toReal_uniformOutput (W : Bool → PMF α) (y : α) :
    (uniformOutput W y).toReal = 1 / 2 * (W false y).toReal + 1 / 2 * (W true y).toReal := by
  rw [uniformOutput_apply, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem le_two_mul_uniformOutput (W : Bool → PMF α) (x : Bool) (y : α) :
    W x y ≤ 2 * uniformOutput W y := by
  rw [uniformOutput_apply, mul_add, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_mul]
  cases x
  · exact le_add_self
  · exact le_self_add

private theorem abs_mul_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2 * b) :
    |a * Real.log (a / b)| ≤ a * Real.log 2 + b := by
  rw [abs_mul, abs_of_pos ha]
  rcases le_total 1 (a / b) with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have : Real.log (a / b) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hb).mpr (by linarith))
    nlinarith [Real.log_nonneg one_le_two]
  · rw [abs_of_nonpos (Real.log_nonpos (by positivity) h), ← Real.log_inv, inv_div]
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : a * (b / a) = b := by field_simp
    nlinarith [Real.log_nonneg one_le_two]

private theorem abs_term_le {p q : PMF α} (h : ∀ y, p y ≤ 2 * q y) (y : α) :
    |(p y).toReal * Real.log ((p y).toReal / (q y).toReal)| ≤
      (p y).toReal * Real.log 2 + (q y).toReal := by
  by_cases hp : p y = 0
  · simp [hp]
  · have hq : q y ≠ 0 := fun hq ↦ hp (by simpa [hq] using h y)
    refine abs_mul_log_le (ENNReal.toReal_pos hp (p.apply_ne_top y))
      (ENNReal.toReal_pos hq (q.apply_ne_top y)) ?_
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (q.apply_ne_top y)) (h y)
    simpa [ENNReal.toReal_mul] using this

section Countable

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The channel as a Markov kernel.** A binary-input channel `W : Bool → PMF α`, on an output
alphabet with measurable singletons, as the Markov kernel from `{0, 1}` to `α` that sends each
input `x` to the law of `W x`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], the
  transition probabilities `W(y | x)` of a binary-input channel. Their form as a kernel is this
  definition's convention.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
noncomputable def channelKernel (W : Bool → PMF α) : Kernel Bool α where
  toFun x := (W x).toMeasure
  measurable' := measurable_of_countable _

instance instIsMarkovKernelChannelKernel (W : Bool → PMF α) :
    IsMarkovKernel (channelKernel W) :=
  ⟨fun x ↦ by
    change IsProbabilityMeasure (W x).toMeasure
    infer_instance⟩

/-- On a countable alphabet with measurable singletons, the divergence of PMF measures with
`p ≤ 2 q` is the sum `∑ y, p y log (p y / q y)`, which converges and is nonnegative. -/
private theorem klDiv_toMeasure_eq_tsum [Countable α] {p q : PMF α} (h : ∀ y, p y ≤ 2 * q y) :
    Summable (fun y ↦ (p y).toReal * Real.log ((p y).toReal / (q y).toReal)) ∧
      0 ≤ ∑' y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) ∧
      klDiv p.toMeasure q.toMeasure =
        ENNReal.ofReal (∑' y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)) := by
  have hsupp : p.support ⊆ q.support := fun y hy hq ↦ by
    rw [PMF.mem_support_iff] at hy
    exact hy (by simpa [hq] using h y)
  have hac : p.toMeasure ≪ q.toMeasure := PMF.toMeasure_absolutelyContinuous_iff.mpr hsupp
  have hterm (y : α) : (p y).toReal * llr p.toMeasure q.toMeasure y =
      (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
    by_cases hp : p y = 0
    · simp [hp]
    · have hq : q y ≠ 0 := fun hq ↦ hp (by simpa [hq] using h y)
      rw [llr, PMF.rnDeriv_toMeasure_apply p q hq, ENNReal.toReal_div]
  have hg : Summable fun y ↦ (p y).toReal * Real.log 2 + (q y).toReal :=
    ((summable_toReal p).mul_right _).add (summable_toReal q)
  have hsum : Summable fun y ↦ (p y).toReal * Real.log ((p y).toReal / (q y).toReal) :=
    Summable.of_norm_bounded hg fun y ↦ by rw [Real.norm_eq_abs]; exact abs_term_le h y
  have hint : Integrable (llr p.toMeasure q.toMeasure) p.toMeasure := by
    refine ⟨(measurable_llr _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
    have hle (y : α) : ‖llr p.toMeasure q.toMeasure y‖ₑ * p.toMeasure {y} ≤
        ENNReal.ofReal ((p y).toReal * Real.log 2 + (q y).toReal) := by
      rw [p.toMeasure_apply_singleton y (measurableSet_singleton y), Real.eNorm_eq_ofReal_abs]
      have hpy : p y = ENNReal.ofReal (p y).toReal :=
        (ENNReal.ofReal_toReal (p.apply_ne_top y)).symm
      calc ENNReal.ofReal |llr p.toMeasure q.toMeasure y| * p y
          = ENNReal.ofReal |llr p.toMeasure q.toMeasure y| * ENNReal.ofReal (p y).toReal := by
            rw [← hpy]
        _ = ENNReal.ofReal (|(p y).toReal * llr p.toMeasure q.toMeasure y|) := by
            rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              mul_comm]
        _ = ENNReal.ofReal |(p y).toReal * Real.log ((p y).toReal / (q y).toReal)| := by
            rw [hterm]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (abs_term_le h y)
    refine lt_of_le_of_lt (tsum_le_tsum fun y ↦ hle y) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity) hg]
    exact ENNReal.ofReal_lt_top
  have hintegral : ∫ y, llr p.toMeasure q.toMeasure y ∂p.toMeasure =
      ∑' y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
    rw [PMF.integral_eq_tsum p _ hint]
    exact tsum_congr fun y ↦ by rw [smul_eq_mul, hterm]
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac hint
  simp only [probReal_univ, add_sub_cancel_right, hintegral] at hnn
  refine ⟨hsum, hnn, ?_⟩
  rw [klDiv_of_ac_of_integrable hac hint, hintegral, probReal_univ, probReal_univ,
    add_sub_cancel_right]

/-- The row divergence sum `∑ y, W(y | x) ln (W(y | x) / q(y))` for the uniform output `q`. -/
private noncomputable def rowSum (W : Bool → PMF α) (x : Bool) : ℝ :=
  ∑' y, (W x y).toReal * Real.log ((W x y).toReal / (uniformOutput W y).toReal)

private theorem output_uniform (W : Bool → PMF α) [Countable α] :
    channelKernel W ∘ₘ (PMF.uniformFintype Bool).toMeasure = (uniformOutput W).toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (channelKernel W).measurable.aemeasurable,
    uniformOutput, PMF.toMeasure_bind_apply _ _ _ (measurableSet_singleton y),
    lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), mul_comm]
  rfl

private theorem expectedRowKL_eq [Countable α] (W : Bool → PMF α) (μ : Measure Bool) :
    ∫⁻ x, klDiv (channelKernel W x) (uniformOutput W).toMeasure ∂μ =
      ∑' x, ENNReal.ofReal (rowSum W x) * μ {x} := by
  rw [lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  congr 1
  exact (klDiv_toMeasure_eq_tsum (le_two_mul_uniformOutput W x)).2.2

/-- **The symmetric capacity is the mutual information under a uniform input.** For a
binary-input channel `W` on a finite or countable output alphabet with measurable singletons, the
mutual information in nats of `channelKernel W` under the uniform input law on `{0, 1}`
(`KernelChannel.mutualInfoNats`, the divergence of the joint law from the product of the input
law and the output law) is `I(W) ln 2`, with `I(W)` the sum of `symmetricCapacitySum`.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], where
  the sum defines `I(W)` for an arbitrary output alphabet. Its equality with the mutual
  information under a uniform input is derived here.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
theorem mutualInfoNats_channelKernel_uniform [Countable α] (W : Bool → PMF α) :
    KernelChannel.mutualInfoNats (channelKernel W)
        ⟨(PMF.uniformFintype Bool).toMeasure, inferInstance⟩ =
      ENNReal.ofReal (symmetricCapacitySum W * Real.log 2) := by
  have hmin := (KernelChannel.expectedRowKL_min_at_output (channelKernel W)
    ⟨(PMF.uniformFintype Bool).toMeasure, inferInstance⟩).1
  simp only [KernelChannel.expectedRowKL, ProbabilityMeasure.coe_mk, output_uniform] at hmin
  rw [← hmin, expectedRowKL_eq, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_bool]
  have ht := klDiv_toMeasure_eq_tsum (le_two_mul_uniformOutput W true)
  have hf := klDiv_toMeasure_eq_tsum (le_two_mul_uniformOutput W false)
  have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    rfl
  rw [h2, rowSum, rowSum, ← ENNReal.ofReal_mul ht.2.1, ← ENNReal.ofReal_mul hf.2.1,
    ← ENNReal.ofReal_add (by have := ht.2.1; positivity) (by have := hf.2.1; positivity)]
  congr 1
  rw [symmetricCapacitySum, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right,
    ← (ht.1.mul_right _).tsum_add (hf.1.mul_right _)]
  refine tsum_congr fun y ↦ ?_
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Fintype.sum_bool, Real.logb, ← toReal_uniformOutput]
  field_simp

/-- **The uniform input maximizes the mutual information of a symmetric channel.** For a
symmetric binary-input channel `W` (`IsSymmetricChannel`) on a finite or countable output
alphabet with measurable singletons, `I(W) ln 2`, with `I(W)` the sum of `symmetricCapacitySum`,
is the largest mutual information in nats of `channelKernel W` (`KernelChannel.mutualInfoNats`)
over all input laws on `{0, 1}`, and some input law attains it.

Sources:
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels* (§I-A, p. 1)][arikan2009polarizationarxiv], which
  states that `I(W)` equals the Shannon capacity of a symmetric channel, without a proof there.
  The statement as the largest mutual information over input laws, and its proof, through the
  row divergences from the uniform output and the symmetry `σ`, are derived here.
- [E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009) (§I-A)][arikan2009polarization] (not read; unverified). -/
theorem IsSymmetricChannel.isGreatest_mutualInfoNats [Countable α] {W : Bool → PMF α}
    (hW : IsSymmetricChannel W) :
    IsGreatest (Set.range (KernelChannel.mutualInfoNats (channelKernel W)))
      (ENNReal.ofReal (symmetricCapacitySum W * Real.log 2)) := by
  obtain ⟨σ, hσ, hW⟩ := hW
  have hWf (y : α) : W false (σ y) = W true y := (hW y).symm
  have hWt (y : α) : W true (σ y) = W false y := by rw [hW, hσ]
  have hq (y : α) : uniformOutput W (σ y) = uniformOutput W y := by
    rw [uniformOutput_apply, uniformOutput_apply, hWf, hWt, add_comm]
  have hrow : rowSum W true = rowSum W false := by
    rw [rowSum, rowSum, ← (Function.Involutive.toPerm σ hσ).tsum_eq]
    refine tsum_congr fun y ↦ ?_
    simp only [Function.Involutive.coe_toPerm, hWt, hq]
  have hconst (x : Bool) :
      klDiv (channelKernel W x) (uniformOutput W).toMeasure = ENNReal.ofReal (rowSum W false) := by
    have h := (klDiv_toMeasure_eq_tsum (le_two_mul_uniformOutput W x)).2.2
    change klDiv (W x).toMeasure (uniformOutput W).toMeasure = _
    rw [h]
    cases x
    · rfl
    · rw [← hrow]
      rfl
  have hR (P : ProbabilityMeasure Bool) :
      KernelChannel.expectedRowKL (channelKernel W) P
        ⟨(uniformOutput W).toMeasure, inferInstance⟩ = ENNReal.ofReal (rowSum W false) := by
    simp only [KernelChannel.expectedRowKL, ProbabilityMeasure.coe_mk, hconst, lintegral_const,
      measure_univ, mul_one]
  have hval : ENNReal.ofReal (symmetricCapacitySum W * Real.log 2) =
      ENNReal.ofReal (rowSum W false) := by
    have hmin := (KernelChannel.expectedRowKL_min_at_output (channelKernel W)
      ⟨(PMF.uniformFintype Bool).toMeasure, inferInstance⟩).1
    rw [← mutualInfoNats_channelKernel_uniform W, ← hmin, ← hR]
    congr 1
    exact Subtype.ext (output_uniform W)
  refine ⟨⟨_, mutualInfoNats_channelKernel_uniform W⟩, ?_⟩
  rintro _ ⟨P, rfl⟩
  have hmin := KernelChannel.expectedRowKL_min_at_output (channelKernel W) P
  rw [← hmin.1, hval, ← hR P]
  exact hmin.2 _

end Countable

end InformationTheory.PolarTransform

end
