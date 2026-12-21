/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mean-field steady state of a facilitating–depressing Tsodyks–Markram synapse

The continuous mean-field steady-state approximation of a Tsodyks–Markram synapse with baseline
utilization `U`, facilitation time `τF`, depression time `τD` and absolute efficacy `A`, driven at
rate `f`: the steady-state release probability, the available resources, the per-spike efficacy,
and the rate at which the efficacy peaks when facilitation dominates depression.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TsodyksMarkramMeanField

open Real

/-- **Mean-field steady-state release probability.** For a Tsodyks–Markram synapse with baseline
utilization `U` and facilitation time `τF`, driven at rate `f`, the steady-state release
probability is `uMf U τF f = U * (1 + f * τF) / (1 + U * f * τF)`.

Source: M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses", Neural
Computation 10(4) (1998), 821–835, §2, https://doi.org/10.1162/089976698300017502. -/
noncomputable def uMf (U τF f : ℝ) : ℝ :=
  U * (1 + f * τF) / (1 + U * f * τF)

/-- **Mean-field steady-state available resources.** For a Tsodyks–Markram synapse with baseline
utilization `U`, facilitation time `τF` and depression time `τD`, driven at rate `f`, the
steady-state fraction of available resources is `xMf U τF τD f = 1 / (1 + uMf U τF f * f * τD)`.

Source: M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses", Neural
Computation 10(4) (1998), 821–835, §2, https://doi.org/10.1162/089976698300017502. -/
noncomputable def xMf (U τF τD f : ℝ) : ℝ :=
  1 / (1 + uMf U τF f * f * τD)

/-- **Mean-field per-spike efficacy.** For a Tsodyks–Markram synapse with absolute efficacy `A`,
baseline utilization `U`, facilitation time `τF` and depression time `τD`, driven at rate `f`, the
steady-state per-spike efficacy is `efficacyMf A U τF τD f = A * uMf U τF f * xMf U τF τD f`.

Source: M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses", Neural
Computation 10(4) (1998), 821–835, §2, https://doi.org/10.1162/089976698300017502. -/
noncomputable def efficacyMf (A U τF τD f : ℝ) : ℝ :=
  A * uMf U τF f * xMf U τF τD f

/-- **Peak rate of the mean-field efficacy.** For a Tsodyks–Markram synapse with baseline
utilization `U`, facilitation time `τF` and depression time `τD`, the peak rate is
`fPeak U τF τD = (1 / τF) * (√(τF * (1 - U) / (U * τD)) - 1)`.

Source: P. Dayan and L. F. Abbott, Theoretical Neuroscience, MIT Press, 2001, Ch. 5, §5.8,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
noncomputable def fPeak (U τF τD : ℝ) : ℝ :=
  (1 / τF) * (√(τF * (1 - U) / (U * τD)) - 1)

end Domains.Biology.Neuroscience.TsodyksMarkramMeanField
