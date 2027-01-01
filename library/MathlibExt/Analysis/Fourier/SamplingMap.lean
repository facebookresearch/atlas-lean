/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.SamplingAliasing

/-!
# The sampling map: aliasing and noninjectivity

One statement collecting aliasing of complex exponentials, the noninjectivity of uniform
sampling and the periodicity of the samples of a periodic signal, from
`MathlibExt.Analysis.Fourier.SamplingAliasing`.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
  Cambridge University Press, 2014, free version v1.1,
  <https://fourierandwavelets.org/FSP_v1.1_2014.pdf>, §5.4.2, Fig. 5.24 (p. 457) and the
  paragraph "Aliasing" (p. 460).
-/

public section

namespace MetaMathlibExt

open scoped ContDiff FourierTransform

/-- **The sampling map: aliasing and noninjectivity.** Let $T > 0$. The sampling map sends
$x : \mathbb R \to \mathbb C$ to the sequence $(S_T x)_n = x(nT)$, $n \in \mathbb Z$.

1. Aliasing: for every real frequency $f$ and every integer $k$, the complex exponentials
   $t \mapsto e^{2\pi i (f + k/T) t}$ and $t \mapsto e^{2\pi i f t}$ have the same samples.
2. Noninjectivity: the function $x(t) = \sin(\pi t / T)$ is smooth and bounded, has
   $S_T x = 0$ and $x(T/2) = 1$. So $S_T$ is not injective on continuous functions, nor on
   smooth bounded functions. More generally, $S_T$ identifies any two functions whose
   difference vanishes on $T\mathbb Z$.
3. Periodic signals: if $x$ is $NT$-periodic for an integer $N \ge 1$, then $S_T x$ is
   $N$-periodic, and there is a unique $y : \mathbb Z/N\mathbb Z \to \mathbb C$ with
   $y([n]) = (S_T x)_n$ for every integer $n$.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, free
version v1.1 (2014), §5.4.2, Fig. 5.24 (p. 457) and the paragraph "Aliasing" (p. 460), for
spectral replicas and aliasing under uniform sampling; the time-domain statements here are
derived here. -/
theorem sampleSignal_alias_noninjective_periodic {T : ℝ} (hT : 0 < T) :
    (∀ (f : ℝ) (k : ℤ), sampleSignal T (fun t ↦ (𝐞 ((f + (k : ℝ) / T) * t) : ℂ)) =
      sampleSignal T (fun t ↦ (𝐞 (f * t) : ℂ))) ∧
    (ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.sin (Real.pi * t / T) : ℂ)) ∧
      (∃ C : ℝ, ∀ t : ℝ, ‖(Real.sin (Real.pi * t / T) : ℂ)‖ ≤ C) ∧
      sampleSignal T (fun t ↦ (Real.sin (Real.pi * t / T) : ℂ)) = 0 ∧
      (Real.sin (Real.pi * (T / 2) / T) : ℂ) = 1) ∧
    ¬ Set.InjOn (sampleSignal T) {x : ℝ → ℂ | Continuous x} ∧
    ¬ Set.InjOn (sampleSignal T) {x : ℝ → ℂ | ContDiff ℝ ∞ x ∧ ∃ C : ℝ, ∀ t, ‖x t‖ ≤ C} ∧
    (∀ x y : ℝ → ℂ, (∀ n : ℤ, (x - y) ((n : ℝ) * T) = 0) →
      sampleSignal T x = sampleSignal T y) ∧
    (∀ (N : ℕ) (x : ℝ → ℂ), 1 ≤ N → Function.Periodic x ((N : ℝ) * T) →
      Function.Periodic (sampleSignal T x) (N : ℤ) ∧
        ∃! y : ZMod N → ℂ, ∀ n : ℤ, y (n : ZMod N) = sampleSignal T x n) :=
  ⟨sampleSignal_complexExp_alias, ⟨contDiff_samplingKernelSin T,
      ⟨1, norm_samplingKernelSin_le_one T⟩, sampleSignal_samplingKernelSin,
      samplingKernelSin_half_step hT.ne'⟩,
    sampleSignal_not_injOn_continuous hT.ne', sampleSignal_not_injOn_smooth_bounded hT.ne',
    fun _ _ h ↦ funext fun n ↦ sub_eq_zero.mp (h n),
    fun _ _ _ hx ↦ ⟨sampleSignal_periodic hx, sampleSignal_factors_zmod hx⟩⟩

end MetaMathlibExt
