/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Estimating a normalized unitary trace with one polarized qubit

## i. Overview

The control starts in $(I+\alpha Z)/2$ with $0\le\alpha\le1$ and the work register in $I/D$,
where $D>0$ is its dimension. Apply a Hadamard to the control and apply $U$ on the work
register only in the control-one branch. With the standard Pauli matrix $Y_{01}=-i$, the
output control expectations satisfy
$\langle X\rangle+i\langle Y\rangle=\alpha\operatorname{tr}(U)/D$.
Knill and Laflamme instead enable $U$ in the control-zero branch, giving the opposite sign for
the $Y$ expectation. The normalized trace is the identity-Pauli coefficient in their expansion.

For each component the sample space is the product law of independent binary projective
measurements on fresh circuit outputs. If $\alpha>0$, divide the sample mean of the signs by
$\alpha$. With $n$ shots per axis, the probability that either component has absolute error at
least $\varepsilon$ is at most $4\exp(-n\alpha^2\varepsilon^2/2)$, independently of $D$.
This is a sampling guarantee, not a bound on the cost of implementing controlled-$U$.

## ii. Key results

* `OneCleanQubit.control_density` computes the one-qubit partial trace of the circuit output.
* `OneCleanQubit.trace_readout` computes the real and imaginary normalized-trace signals.
* `OneCleanQubit.born_signs` connects the projective probabilities to the binary readout law.
* `OneCleanQubit.estimation_error` bounds one component's error and the joint failure event.

## iii. Table of contents

* A. Polarized preparation, controlled unitary and reduced control
* B. Binary Born probabilities
* C. Independent repetitions and the Hoeffding bound

## iv. References

E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1](https://arxiv.org/pdf/quant-ph/9802037v1), titled *On the Power of
One Bit of Quantum Information*: density and independent repetitions, p. 2; DQC1 and
Pauli-coefficient measurements (6)–(7), p. 3. The signed binary sampling model, explicit
partial-polarization dependence and Hoeffding bounds are treated here for projective readouts.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace OneCleanQubit

/-! ## A. Polarized preparation, controlled unitary and reduced control -/

/-- Basis of the control qubit. -/
private abbrev B :=
  Fin 2

/-- Square complex work-register matrices. -/
private abbrev M (d : Type*) :=
  Matrix d d ℂ

/-- Finite-dimensional work-register unitaries. -/
private abbrev Uni (d : Type*) [Fintype d] [DecidableEq d] :=
  Matrix.unitaryGroup d ℂ

/-- **Polarized input qubit.** For $0\le\alpha\le1$, the computational probabilities
$(1+\alpha)/2,(1-\alpha)/2$
prepare the state $(I+\alpha Z)/2$. At unit polarization this is the pure zero state; at zero
polarization the control is maximally mixed.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
This partial-polarization parametrization is defined here. -/
def polarizedControl (a : ℝ) (ha : a ∈ Set.Icc 0 1) : MState Qubit :=
  MState.ofClassical
    (ProbDistribution.mk' (fun i : Qubit ↦ if i = 0 then (1 + a) / 2 else (1 - a) / 2)
      (by intro i; split <;> linarith [ha.1, ha.2]) (by simp [Fin.sum_univ_two]; ring))

private lemma polmat (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (polarizedControl a ha).m = (1 / 2 : ℂ) • (1 + (a : ℂ) • Qubit.Z.val) := by
  ext i j
  change
    Matrix.diagonal (fun i : B ↦ ((if i = 0 then (1 + a) / 2 else (1 - a) / 2 : ℝ) : ℂ))
        i j =
      _
  fin_cases i <;> fin_cases j <;> norm_num [Qubit.Z, Matrix.one_apply] <;> ring

private lemma hg (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    Qubit.H.val * (polarizedControl a ha).m * Qubit.H.valᴴ =
      (1 / 2 : ℂ) • !![1, (a : ℂ); (a : ℂ), 1] :=
  by
  rw [polmat]; ext i j
  fin_cases i <;> fin_cases j <;>
          norm_num [Qubit.H, Qubit.Z, Matrix.vecMul, dotProduct, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
            Complex.real_smul, Complex.star_def] <;>
        ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt] <;>
    ring

private lemma mixmat (d : Type*) [Fintype d] [Nonempty d] [DecidableEq d] :
    (MState.uniform (d := d)).m = ((Fintype.card d : ℂ)⁻¹) • (1 : M d) := by
  ext i j
  change Matrix.diagonal (fun _ : d ↦ ((1 / (univ.card (α := d)) : ℝ) : ℂ)) i j = _
  simp [Matrix.diagonal_apply, Matrix.one_apply, mul_ite]

/-- **Output of the one-qubit trace circuit.** Prepare one polarized control and a maximally
mixed work register, apply a Hadamard on the control, and then apply the supplied unitary
on the work register if the control is one. The result is the joint mixed state before readout.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
The paper enables its conditional unitary on zero; the control-one circuit is defined here. -/
def output {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) : MState (Qubit × d) :=
  let prepare := (polarizedControl a ha).prod (MState.uniform (d := d))
  (prepare.uConj (Qubit.H ⊗ᵤ (1 : Matrix.unitaryGroup d ℂ))).uConj (Qubit.controllize U)

/-- The work-space block for a pair of control indices. -/
private def bl {d : Type*} (A : M (B × d)) (b c : B) : M d :=
  .of fun i j ↦ A (b, i) (c, j)

private lemma blmul {d : Type*} [Fintype d] (A T : M (B × d)) (b c : B) :
    bl (A * T) b c = bl A b 0 * bl T 0 c + bl A b 1 * bl T 1 c := by
  ext i j
  simp [bl, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma bladj {d : Type*} (A : M (B × d)) (b c : B) : bl Aᴴ b c = (bl A c b)ᴴ :=
  rfl

/-- Work-space action conditional on the bit. -/
private def op {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (b : B) : M d :=
  if b = 0 then 1 else U.val

private lemma blc {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (b c : B) :
    bl (Qubit.controllize U).val b c = if b = c then op U b else 0 := by
  ext i j
  fin_cases b <;> fin_cases c <;> simp [bl, op, Qubit.controllize, Matrix.one_apply]

private lemma ctrl {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) (T : M (B × d))
    (b c : B) :
    bl ((Qubit.controllize U).val * T * (Qubit.controllize U).valᴴ) b c =
      op U b * bl T b c * (op U c)ᴴ :=
  by simp_rw [blmul, bladj, blc]; fin_cases b <;> fin_cases c <;> simp

private lemma blK {d : Type*} (A : M B) (T : M d) (b c : B) :
    bl (A ⊗ₖ T) b c = A b c • T :=
  rfl

private lemma after {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (b c : B) :
    bl (output a ha U).m b c =
      ((1 / (2 * (Fintype.card d : ℂ))) * (if b = c then 1 else (a : ℂ))) •
        (op U b * (op U c)ᴴ) := by
  let V := (Qubit.controllize U).val; let H := Qubit.H.val
  let T := (MState.uniform (d := d)).m
  change
    bl (V * ((H ⊗ₖ (1 : M d)) * ((polarizedControl a ha).m ⊗ₖ T) * (H ⊗ₖ (1 : M d))ᴴ) * Vᴴ) b c = _
  rw [ctrl, Matrix.kronecker_conj_eq, hg, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, blK, show T = _ from mixmat d]
  simp only [smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; congr 1
  fin_cases b <;> fin_cases c <;> norm_num <;> ring

/-- Trace divided by the number of computational basis states. -/
private def τ {d : Type*} [Fintype d] [DecidableEq d] (U : Uni d) : ℂ :=
  U.val.trace / (Fintype.card d : ℂ)

private lemma red {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) :
    (output a ha U).traceRight.m =
      (1 / 2 : ℂ) • !![1, (a : ℂ) * star (τ U); (a : ℂ) * τ U, 1] :=
  by
  ext b c; change (bl (output a ha U).m b c).trace = _; rw [after, Matrix.trace_smul]
  fin_cases b <;> fin_cases c <;>
      simp [op, τ, Matrix.trace_conjTranspose,
        show U.val * U.valᴴ = 1 from U.property.2] <;>
    field_simp

/-- **Control density after the one-qubit trace circuit.** Begin with a control of polarization
$0\le\alpha\le1$ and a maximally mixed work register of dimension $D>0$. After the Hadamard and
control-one $U$, the reduced control has diagonal entries $1/2$ and lower-left entry
$\alpha\tau/2$, where $\tau=\operatorname{tr}(U)/D$. Its upper-right entry is the conjugate.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
The density formula for control on one and polarization $0\le\alpha\le1$ is derived here. -/
lemma control_density {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) :
    (polarizedControl a ha).m = (1 / 2 : ℂ) • (1 + (a : ℂ) • Qubit.Z.val) ∧
    (MState.uniform (d := d)).m = (Fintype.card d : ℂ)⁻¹ • 1 ∧
    (output a ha U).traceRight.m = (1 / 2 : ℂ) •
      !![1, (a : ℂ) * star (U.val.trace / (Fintype.card d : ℂ));
         (a : ℂ) * (U.val.trace / (Fintype.card d : ℂ)), 1] := ⟨polmat a ha, mixmat d, red a ha U⟩

/-! ## B. Binary Born probabilities -/

/-- Standard Pauli observable chosen for the real or imaginary part. -/
private def axis (imag : Bool) : M B :=
  if imag then Qubit.Y.val else Qubit.X.val

/-- Corresponding real coordinate of a complex scalar. -/
private def coord (imag : Bool) (t : ℂ) :=
  if imag then t.im else t.re

/-- **Pauli readout mean.** Measure the chosen observable of the output control: $X$ for the
real component and $Y$ for the imaginary component. Take the real trace of the observable
times the reduced density. With control on one the $Y$ signal has the positive sign.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
This sign convention is defined here. -/
def controlMean {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) (imag : Bool) : ℝ :=
  ((if imag then Qubit.Y.val else Qubit.X.val) * (output a ha U).traceRight.m).trace.re

private lemma readout {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (imag : Bool) :
    controlMean a ha U imag = a * coord imag (τ U) := by
  change ((axis imag * (output a ha U).traceRight.m).trace).re = _
  rw [red]
  cases imag <;>
      norm_num [axis, coord, Qubit.X, Qubit.Y, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.star_def] <;>
    ring

/-- Binary spectral projector of the selected Pauli observable. -/
private def effect (imag pos : Bool) : M B :=
  (1 / 2 : ℂ) • (1 + (if pos then (1 : ℂ) else -1) • axis imag)

/-- Born mass of the selected sign in the control state. -/
private def pr {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (imag pos : Bool) :=
  ((effect imag pos) * (output a ha U).traceRight.m).trace.re

private lemma probabilities {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (im pos : Bool) :
    pr a ha U im pos = (1 + (if pos then 1 else -1) * controlMean a ha U im) / 2 := by
  change (((1 / 2 : ℂ) • (1 + (if pos then (1 : ℂ) else -1) • axis im)) *
    (output a ha U).traceRight.m).trace.re = (1 + (if pos then 1 else -1) *
    ((axis im) * (output a ha U).traceRight.m).trace.re) / 2
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_add, MState.tr', Matrix.trace_smul]
  cases pos <;> simp [Complex.mul_re] <;> ring

private lemma normτ {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (U : Uni d) :
    ‖τ U‖ ≤ 1 := by
  have hd (i : d) : ‖U.val i i‖ ≤ 1 := by
    have h :=
      Finset.single_le_sum (s := univ) (f := fun j ↦ ‖U.val j i‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (mem_univ i)
    rw [Matrix.unitaryGroup_row_norm] at h; nlinarith [norm_nonneg (U.val i i)]
  have e : ‖U.val.trace‖ ≤ (Fintype.card d : ℝ) :=
    calc
      _ ≤ ∑ i, ‖U.val i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : d, (1 : ℝ) := (sum_le_sum (fun i _ ↦ hd i))
      _ = _ := by simp
  simpa [τ, norm_div, div_le_one (by positivity : 0 < (Fintype.card d : ℝ))] using e

/-- Positive sign probability with the unit-interval bounds. -/
private def pp {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (im : Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨pr a ha U im true,
    by
    have e : |coord im (τ U)| ≤ 1 := by
      cases im <;>
        first
        | exact (Complex.abs_re_le_norm _).trans (normτ U)
        | exact (Complex.abs_im_le_norm _).trans (normτ U)
    have e' : |a * coord im (τ U)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact (mul_le_mul_of_nonneg_left e ha.1).trans (by simpa using ha.2)
    rw [probabilities, readout]; simp only [ite_true, one_mul]
    constructor <;> linarith [abs_le.mp e' |>.1, abs_le.mp e' |>.2]⟩

private lemma effects (im : Bool) :
    (effect im true).IsHermitian ∧
      effect im true * effect im true = effect im true ∧
        effect im true + effect im false = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> cases im <;> fin_cases i <;> fin_cases j <;>
        norm_num [effect, axis, Qubit.X, Qubit.Y, Matrix.one_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;>
    norm_num

/-- **Complex trace from Pauli means.** For $0\le\alpha\le1$ and work dimension $D>0$,
the expected $X$ outcome plus $i$ times the expected $Y$ outcome on the output control is
$\alpha\operatorname{tr}(U)/D$. The imaginary part has positive sign because $U$ is controlled
on one and the $01$ entry of $Y$ is $-i$. Controlling on zero instead reverses that sign.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
The control-one, partially polarized form is derived here. -/
theorem trace_readout {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) :
    (controlMean a ha U false : ℂ) + I * (controlMean a ha U true : ℂ) =
      (a : ℂ) * (U.val.trace / (Fintype.card d : ℂ)) := by
  change _ = (a : ℂ) * τ U; rw [readout, readout]
  apply Complex.ext <;> simp [coord, Complex.mul_re, Complex.mul_im]

/-- **Positive-outcome Born probability.** Measure $X$ or $Y$ on the reduced control of the
one-polarized-qubit circuit. The positive-outcome probability is the trace of the density
against $(I+O)/2$ for the selected observable $O$. Its value lies in the unit interval.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
This positive-outcome probability for the control-one circuit is defined here. -/
def positiveProbability {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) (imag : Bool) : Set.Icc (0 : ℝ) 1 :=
  let O := if imag then Qubit.Y.val else Qubit.X.val
  ⟨(((1 / 2 : ℂ) • (1 + (1 : ℂ) • O)) * (output a ha U).traceRight.m).trace.re,
    by exact (pp a ha U imag).property⟩

/-- **Signed Born law for a readout.** For either $X$ or $Y$, the positive-outcome projector
is Hermitian and idempotent and together with its negative counterpart sums to the identity.
If $\mu$ is the corresponding control expectation, the Born probabilities are
$(1+\mu)/2$ and $(1-\mu)/2$, and the mean of the signs $+1,-1$ is $\mu$.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, DQC1 and (6)–(7),
p. 3](https://arxiv.org/pdf/quant-ph/9802037v1#page=3).
This two-outcome specialization of the expectation readout is derived here. -/
lemma born_signs {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Matrix.unitaryGroup d ℂ) (imag : Bool) :
    let O := if imag then Qubit.Y.val else Qubit.X.val
    let P := (1 / 2 : ℂ) • (1 + O)
    let N := (1 / 2 : ℂ) • (1 - O)
    let p := positiveProbability a ha U imag
    let μ := controlMean a ha U imag
    P.IsHermitian ∧ P * P = P ∧ P + N = 1 ∧ (p : ℝ) = (1 + μ) / 2 ∧
    (N * (output a ha U).traceRight.m).trace.re = (1 - μ) / 2 ∧
    (∫ b, (if b then (1 : ℝ) else -1) ∂(bernoulliMeasure true false p)) = μ := by
  dsimp only
  obtain ⟨hH, hI, hN⟩ := effects imag
  simp only [effect, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul, ← sub_eq_add_neg]
    at hH hI hN
  have hp : (positiveProbability a ha U imag : ℝ) = (1 + controlMean a ha U imag) / 2 := by
    change pr a ha U imag true = _; rw [probabilities]; simp
  refine ⟨hH, hI, hN, hp, ?_, ?_⟩
  · have h := probabilities a ha U imag false
    simpa only [pr, effect, Bool.false_eq_true, ite_false, neg_smul, one_smul, neg_one_mul,
      ← sub_eq_add_neg, axis] using h
  · rw [integral_bernoulliMeasure]; simp [hp]; ring

/-! ## C. Independent repetitions and the Hoeffding bound -/

/-- Value assigned to a binary measurement outcome. -/
private def sign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- One binary readout with positive probability $p$. -/
private def law (p : Set.Icc (0 : ℝ) 1) :=
  bernoulliMeasure true false p

/-- Independent repeated measurements on the indicated axis. -/
private def sample (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :=
  Measure.pi (fun _ : Fin n ↦ law p)

/-- Arithmetic mean of the measured signs. -/
private def avg {n : ℕ} (w : Fin n → Bool) : ℝ :=
  (∑ i, sign (w i)) / n

private lemma tail {n : ℕ} (hn : 0 < n) (p : Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    (sample n p).real {w | ε ≤ |avg w - (2 * p.val - 1)|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  let μ := sample n p; let m := 2 * p.val - 1
  let X := fun (i : Fin n) (w : Fin n → Bool) ↦ sign (w i) - m
  have : IsProbabilityMeasure (law p) := by unfold law; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ, sample]; infer_instance
  have indep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ b ↦ sign b - m)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have mg (i : Fin n) : HasSubgaussianMGF (X i) 1 μ := by
    have e : ∫ w, sign (w i) ∂μ = m := by
      have mp := measurePreserving_eval (fun _ : Fin n ↦ law p) i
      rw [show (∫ w, sign (w i) ∂μ) = ∫ z, sign z ∂(law p) from
          by
          conv_rhs =>
            rw [← mp.map_eq]
            rw [integral_map mp.measurable.aemeasurable
                (measurable_of_finite sign).aestronglyMeasurable]
          rfl]
      rw [law, integral_bernoulliMeasure]; simp [m, sign]; ring
    have h :=
      hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun w : Fin n → Bool ↦ sign (w i))
        (a := (-1 : ℝ)) (b := 1) (by exact (measurable_of_finite _).aemeasurable)
        (ae_of_all _ (fun w ↦ by cases w i <;> simp [sign]))
    rw [e] at h; norm_num at h; exact h
  have sumMG := HasSubgaussianMGF.sum_of_iIndepFun (s := univ) indep (fun i _ ↦ mg i)
  let S := fun w ↦ ∑ i : Fin n, X i w
  have hh : HasSubgaussianMGF S (n : NNReal) μ := by simpa [S] using sumMG
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have pos := hh.measure_ge_le (mul_nonneg hn'.le hε.le)
  have neg := hh.neg.measure_ge_le (mul_nonneg hn'.le hε.le)
  have sub : {w | ε ≤ |avg w - m|} ⊆ {w | n * ε ≤ S w} ∪ {w | n * ε ≤ (-S) w} := by
    intro w hw; change ε ≤ |avg w - m| at hw; change n * ε ≤ S w ∨ n * ε ≤ -S w
    have eq : S w = n * (avg w - m) := by
      simp [S, X, avg, Finset.sum_sub_distrib]
      field_simp
    rw [eq]; rcases le_abs.mp hw with h | h
    · left; exact mul_le_mul_of_nonneg_left h hn'.le
    · right; nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr h)]
  have expo : -(↑n * ε) ^ 2 / (2 * ((n : NNReal) : ℝ)) = -(n : ℝ) * ε ^ 2 / 2 := by
    push_cast; field_simp
  rw [expo] at pos neg
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma pmean {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (U : Uni d) (im : Bool) :
    2 * (pp a ha U im : ℝ) - 1 = a * coord im (τ U) := by
  change 2 * pr _ _ _ _ _ - 1 = _; rw [probabilities, readout]; simp; ring

private lemma scaled {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hpos : 0 < a) (U : Uni d) (im : Bool) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) :
    (sample n (pp a ha U im)).real {w | ε ≤ |avg w / a - coord im (τ U)|} ≤
      2 * Real.exp (-(n : ℝ) * (a * ε) ^ 2 / 2) := by
  have : IsProbabilityMeasure (sample n (pp a ha U im)) := by
    unfold sample law
    infer_instance
  have h := tail hn (pp a ha U im) (mul_pos hpos he); rw [pmean] at h
  apply
    le_trans (measureReal_mono (s₂ := {w | a * ε ≤ |avg w - a * coord im (τ U)|}) ?_) h
  intro w hw; change ε ≤ |avg w / a - coord im (τ U)| at hw
  change a * ε ≤ |avg w - a * coord im (τ U)|
  rw [show avg w - a * coord im (τ U) = a * (avg w / a - coord im (τ U)) by field_simp]
  rw [abs_mul, abs_of_pos hpos]; exact mul_le_mul_of_nonneg_left hw hpos.le

private lemma joint {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hpos : 0 < a) (U : Uni d) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (he : 0 < ε) :
    ((sample n (pp a ha U false)).prod (sample n (pp a ha U true))).real
        {w | ε ≤ |avg w.1 / a - (τ U).re| ∨ ε ≤ |avg w.2 / a - (τ U).im|} ≤
      4 * Real.exp (-(n : ℝ) * (a * ε) ^ 2 / 2) := by
  let μ := sample n (pp a ha U false); let ν := sample n (pp a ha U true)
  have inst (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (sample n p) := by
    unfold sample law; infer_instance
  have : IsProbabilityMeasure μ := inst _; have : IsProbabilityMeasure ν := inst _
  let A : Set (Fin n → Bool) := {w | ε ≤ |avg w / a - (τ U).re|}
  let B : Set (Fin n → Bool) := {w | ε ≤ |avg w / a - (τ U).im|}
  have hset :
    {w : (Fin n → Bool) × (Fin n → Bool) |
        ε ≤ |avg w.1 / a - (τ U).re| ∨ ε ≤ |avg w.2 / a - (τ U).im|} =
      (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) :=
    by ext w; simp [A, B]
  rw [hset]; change (μ.prod ν).real _ ≤ _; apply (measureReal_union_le _ _).trans
  simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul]
  have hx := scaled a ha hpos U false hn he; have hy := scaled a ha hpos U true hn he
  change μ.real A ≤ _ at hx; change ν.real B ≤ _ at hy; change μ.real A + ν.real B ≤ _
  linarith

/-- **Independent readout batch.** Use a fresh circuit output for each of $n$ shots on the
same Pauli axis. The outcomes are independent copies of the binary Born law, with `true`
denoting $+1$ and `false` denoting $-1$. This model specifies projective measurements, not
arbitrary additive bulk-measurement noise.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, independent bounded-variance readings,
pp. 2–3](https://arxiv.org/pdf/quant-ph/9802037v1#page=2).
This product Bernoulli model is defined here. -/
def shots {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ) (ha : a ∈ Set.Icc 0 1)
    (U : Matrix.unitaryGroup d ℂ) (imag : Bool) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false (positiveProbability a ha U imag))

/-- **Dimension-independent Hoeffding bounds.** Use $n>0$ independent projective shots on
each axis, on separate batches, with $0<\alpha\le1$. Dividing a sample mean of signs by
$\alpha$ estimates the corresponding component of $\tau=\operatorname{tr}(U)/D$. At tolerance
$\varepsilon>0$ the probability of absolute error at least $\varepsilon$ is at most
$2\exp(-n\alpha^2\varepsilon^2/2)$ per component. For either component to fail the bound is
$4\exp(-n\alpha^2\varepsilon^2/2)$. Neither bound depends on the work-register dimension $D$.

Source: E. Knill and R. Laflamme, *Power of One Bit of Quantum Information*, Phys. Rev. Lett. 81
(1998), 5672–5675, [DOI](https://doi.org/10.1103/PhysRevLett.81.5672), read in
[arXiv:quant-ph/9802037v1, independent bounded-variance readings,
pp. 2–3](https://arxiv.org/pdf/quant-ph/9802037v1#page=2).
The paper gives the sampling order for independent bounded-variance readings; these
Hoeffding bounds for the binary projective model are proved here. -/
theorem estimation_error {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] (a : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hpos : 0 < a) (U : Matrix.unitaryGroup d ℂ) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) :
    let τ := U.val.trace / (Fintype.card d : ℂ)
    let estimate := fun w : Fin n → Bool ↦ ((∑ i, if w i then (1 : ℝ) else -1) / n) / a
    (∀ im, (shots a ha U im n).real {w | ε ≤ |estimate w - (if im then τ.im else τ.re)|} ≤
        2 * Real.exp (-(n : ℝ) * (a * ε) ^ 2 / 2)) ∧
      ((shots a ha U false n).prod (shots a ha U true n)).real
        {w | ε ≤ |estimate w.1 - τ.re| ∨ ε ≤ |estimate w.2 - τ.im|} ≤
        4 * Real.exp (-(n : ℝ) * (a * ε) ^ 2 / 2) :=
  ⟨fun im ↦ scaled a ha hpos U im hn he, joint a ha hpos U hn he⟩

end OneCleanQubit
