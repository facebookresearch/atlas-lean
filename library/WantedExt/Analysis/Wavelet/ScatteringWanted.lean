/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.Wavelet.Scattering1D

/-!
# Energy conservation of the scattering transform (wanted)

The remaining target equates the sum of the squared `L²` norms of all path coefficients with the
squared `L²` norm of the real signal, for an admissible one-dimensional wavelet.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Wavelet.ScatteringWanted

open MathlibExt.Analysis.Wavelet.Scattering1D MathlibExt.Analysis.Wavelet.ScatteringCascade

/-- **Energy conservation of the windowed scattering transform** (S. Mallat, *Group invariant
scattering*, Comm. Pure Appl. Math. 65 (2012), Theorem 2.6, equation (32), in dimension `d = 1`
for real-valued signals). If `ψ` is an admissible scattering wavelet with low-pass `φ`
(conditions (9), (29), (30)), then for every `J ∈ ℤ` and every real-valued `f ∈ L²(ℝ)`,
`∑_{p ∈ P_J} ‖S_J[p] f‖² = ‖f‖²`, where `P_J` is the set of all finite paths of frequency
indices `j > -J`. -/
theorem_wanted tsum_lintegral_windowedScattering_eq
    {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hreal : ∀ x, (f x).im = 0) :
    ∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
        ∫⁻ x, ‖windowedScattering ψ φ J p.2 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2

end MathlibExt.Analysis.Wavelet.ScatteringWanted
