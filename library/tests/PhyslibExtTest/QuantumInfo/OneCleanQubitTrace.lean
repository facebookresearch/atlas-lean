/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.OneCleanQubitTrace
import Mathlib.Tactic.NormNum

noncomputable section

open OneCleanQubit Matrix Complex MeasureTheory ProbabilityTheory

namespace OneCleanQubitExamples

-- The identity returns precisely the polarization in X, whereas the traceless Z returns no signal.
example (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (controlMean a ha (1 : Matrix.unitaryGroup Qubit ℂ) false : ℂ) +
      I * (controlMean a ha (1 : Matrix.unitaryGroup Qubit ℂ) true : ℂ) = a ∧
    (controlMean a ha Qubit.Z false : ℂ) + I * (controlMean a ha Qubit.Z true : ℂ) = 0 := by
  constructor <;> rw [trace_readout] <;>
    norm_num [Qubit, Qubit.Z, Matrix.trace, Matrix.one_apply, Fin.sum_univ_two]

-- S has normalized trace (1+i)/2. At half polarization both means are +1/4; this detects
-- the often-reversed imaginary-part convention. The +Y Born probability is consequently 5/8.
private lemma s_signal : controlMean (1 / 2) (by norm_num) Qubit.S false = 1 / 4 ∧
    controlMean (1 / 2) (by norm_num) Qubit.S true = 1 / 4 := by
  have e := trace_readout (1 / 2) (by norm_num) Qubit.S
  have x := congrArg Complex.re e; have y := congrArg Complex.im e
  norm_num [Qubit.S, Qubit, Matrix.trace, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    at x y
  exact ⟨x, y⟩

example : (positiveProbability (1 / 2) (by norm_num) Qubit.S true : ℝ) = 5 / 8 := by
  rw [(born_signs (1 / 2) (by norm_num) Qubit.S true).2.2.2.1, s_signal.2]; norm_num

-- Two fresh Y readouts both being positive has probability (5/8)^2, not 5/8.
example : (shots (1 / 2) (by norm_num) Qubit.S true 2).real
    (Set.pi Set.univ (fun _ ↦ {true})) = 25 / 64 := by
  have p := (born_signs (1 / 2) (by norm_num) Qubit.S true).2.2.2.1
  rw [s_signal.2] at p; norm_num at p
  have p' : (positiveProbability (2 : ℝ)⁻¹ (by norm_num) Qubit.S true : ℝ) = 5 / 8 := by
    simpa only [one_div] using p
  simp [shots, Measure.real, Measure.pi_pi, bernoulliMeasure_def, p']; norm_num

-- With no polarization there is no trace information, even for a gate with non-real trace.
example : (controlMean 0 (by norm_num) Qubit.S false : ℂ) +
    I * (controlMean 0 (by norm_num) Qubit.S true : ℂ) = 0 := by
  rw [trace_readout]; norm_num

end OneCleanQubitExamples
