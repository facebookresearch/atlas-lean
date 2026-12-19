/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolution

/-!
# Tests for the convolution of an integrable kernel with a bounded signal

The general form applies to signals with values in a normed space that need not be complete, such
as an arbitrary subspace of a real normed space, where the Banach-space form does not apply.
-/

open MeasureTheory MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted

-- A real kernel and a signal with values in a subspace `p`, which need not be complete: the
-- integrands are integrable and the convolution is uniformly continuous.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Submodule ℝ E)
    (h : ℝ → ℝ) (u : ℝ → p) (K : ℝ) (hh : Integrable h volume)
    (hu : AEStronglyMeasurable u volume) (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    (∀ t : ℝ, Integrable (fun τ => h τ • u (t - τ)) volume) ∧
      UniformContinuous (fun t => ∫ τ, h τ • u (t - τ) ∂volume) :=
  ⟨(integrable_kernel_bounded_signal_convolution_general h u K hh hu hK).1,
    (integrable_kernel_bounded_signal_convolution_general h u K hh hu hK).2.2.1⟩
