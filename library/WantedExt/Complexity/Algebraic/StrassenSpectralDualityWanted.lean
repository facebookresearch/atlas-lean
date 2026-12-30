/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.StrassenSpectralDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Strassen's spectral characterization of asymptotic rank and subrank

Over every field, the asymptotic rank and the asymptotic subrank of a tensor are the largest and
the smallest value at the tensor of a point of the asymptotic spectrum, and the matrix
multiplication exponent is the base-2 logarithm of the asymptotic rank of `⟨2, 2, 2⟩`. For complex
tensors, the quantum functional of every probability vector of weights on the three factors is a
point of the asymptotic spectrum.
-/

set_option autoImplicit false

open scoped NNReal

public section

namespace Cslib.Complexity.Algebraic.StrassenSpectralDualityWanted

open Cslib.Complexity.Algebraic.AsymptoticSpectrum
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

universe u

/-- **Asymptotic rank as a maximum over the asymptotic spectrum.** For every field `K` and every
finite tensor `T` over `K`, the asymptotic rank of `T` is the largest of the values `F T` over
the points `F` of the asymptotic spectrum of tensors over `K`.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of
tensors*, J. Amer. Math. Soc. 36 (2023), no. 1, pp. 31–79 (not read; unverified); read in
arXiv:1709.07851v3, whose numbering is used: Proposition 1.6 (§1.2, p. 8), stated there with a
reference to V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384
(1988), pp. 102–152, Theorem 3.8 (not read; unverified). -/
public theorem_wanted asymptoticRank_isGreatest (K : Type u) [Field K] (T : FiniteTensor K) :
    IsGreatest ((fun F : FiniteTensor K → ℝ≥0 ↦ F T) '' (strassenAsymptoticSpectrum K).spectrum)
      ((strassenAsymptoticSpectrum K).asymptoticRank T)

/-- **Asymptotic subrank as a minimum over the asymptotic spectrum.** For every field `K` and
every finite tensor `T` over `K`, the asymptotic subrank of `T` is the smallest of the values
`F T` over the points `F` of the asymptotic spectrum of tensors over `K`.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of
tensors*, J. Amer. Math. Soc. 36 (2023), no. 1, pp. 31–79 (not read; unverified); read in
arXiv:1709.07851v3, whose numbering is used: Proposition 1.6 (§1.2, p. 8), stated there with a
reference to V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384
(1988), pp. 102–152, Theorem 3.8 (not read; unverified). -/
public theorem_wanted asymptoticSubrank_isLeast (K : Type u) [Field K] (T : FiniteTensor K) :
    IsLeast ((fun F : FiniteTensor K → ℝ≥0 ↦ F T) '' (strassenAsymptoticSpectrum K).spectrum)
      ((strassenAsymptoticSpectrum K).asymptoticSubrank T)

/-- **The matrix multiplication exponent from the asymptotic rank of `⟨2, 2, 2⟩`.** For every
field `K`, the matrix multiplication exponent of `K`, as an element of `[0, ∞]`, equals `log₂` of
the asymptotic rank of the matrix multiplication tensor `⟨2, 2, 2⟩` over `K`.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Barriers for fast matrix multiplication from
irreversibility*, Theory of Computing 17 (2021), article 2, pp. 1–32 (not read; unverified);
read in arXiv:1812.06952v4, whose numbering is used: Proposition 1 (§2.1, p. 6), stated there
with a reference to M. Bläser, *Fast matrix multiplication*, Theory of Computing Library,
Graduate Surveys 5 (2013), pp. 1–60, Theorem 5.2 (not read; unverified). -/
public theorem_wanted matrixMultiplicationExponent_eq_logb_asymptoticRank (K : Type u) [Field K] :
    matrixMultiplicationExponent K = ENNReal.ofReal (Real.logb 2
      ((strassenAsymptoticSpectrum K).asymptoticRank (matrixMultiplicationFiniteTensor K 2 2 2)))

/-- **The quantum functionals are points of the asymptotic spectrum.** For every probability
vector `θ` on the three tensor factors (nonnegative weights `θ 0`, `θ 1`, `θ 2` with sum `1`), the
quantum functional `quantumFunctional θ` is a point of the asymptotic spectrum of complex
tensors.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of
tensors*, J. Amer. Math. Soc. 36 (2023), no. 1, pp. 31–79 (not read; unverified); read in
arXiv:1709.07851v3, whose numbering is used: Theorem 3.30 with its equation (25) and
Corollary 3.31 (§3.4, p. 27), for three factors, where every probability distribution on the
bipartitions is supported on the bipartitions that split off one factor (§3, p. 17). -/
public theorem_wanted quantumFunctional_mem_spectrum (θ : Fin 3 → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθ_sum : ∑ i, θ i = 1) :
    quantumFunctional θ ∈ (strassenAsymptoticSpectrum ℂ).spectrum

end Cslib.Complexity.Algebraic.StrassenSpectralDualityWanted
