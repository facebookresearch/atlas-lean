/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranTunnelingRate

/-!
# Tests for the Moran tunneling rate

The neutral and deleterious examples below derive the expected survival probabilities
from `WantedExt.Biology.MoranTunnelingRateWanted.moran_tunneling_rate` in two-cell populations
and a neutral three-cell population, with advantageous final fitness and positive mutation rates.
The three-cell example solves the coupled backward equations at both interior states.

## References

Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary
dynamics", Genetics 166 (2004), 1571–1579, pp. 1573–1574, equations (4) and (7),
https://doi.org/10.1534/genetics.166.3.1571.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Moran
open WantedExt.Biology.MoranTunnelingRateWanted

namespace DomainsTest.Biology.PopulationGenetics.MoranTunnelingRate

example :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix 2 1 (by norm_num))
    (∫ ω, noSuccessfulMutation 2 1 2 1 1 ω ∂μ) = 3 / 10 := by
  have h := moran_tunneling_rate 2 1 2 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  have h0 := h.2.2.1
  have h2 := h.2.2.2.1
  rw [show Fin.last 2 = (2 : Fin 3) by decide] at h2
  have hstep := h.2.2.2.2 1 (by norm_num) (by norm_num)
  norm_num [moranFixation] at hstep
  rw [h0, h2] at hstep
  linarith

example :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix 2 (1 / 2) (by norm_num))
    (∫ ω, noSuccessfulMutation 2 (1 / 2) 2 1 1 ω ∂μ) = 1 / 2 := by
  have h := moran_tunneling_rate 2 (1 / 2) 2 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  have h0 := h.2.2.1
  have h2 := h.2.2.2.1
  rw [show Fin.last 2 = (2 : Fin 3) by decide] at h2
  have hstep := h.2.2.2.2 1 (by norm_num) (by norm_num)
  norm_num [moranFixation] at hstep
  rw [h0, h2] at hstep
  linarith

example :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix 3 1 (by norm_num))
    (∫ ω, noSuccessfulMutation 3 1 2 1 1 ω ∂μ) = 182 / 471 ∧
      (∫ ω, noSuccessfulMutation 3 1 2 1 2 ω ∂μ) = 49 / 471 := by
  have h := moran_tunneling_rate 3 1 2 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  have h0 := h.2.2.1
  have h3 := h.2.2.2.1
  rw [show Fin.last 3 = (3 : Fin 4) by decide] at h3
  have hstep1 := h.2.2.2.2 1 (by norm_num) (by norm_num)
  have hstep2 := h.2.2.2.2 2 (by norm_num) (by norm_num)
  norm_num [moranFixation] at hstep1 hstep2
  rw [h0] at hstep1
  rw [h3] at hstep2
  constructor <;> linarith

end DomainsTest.Biology.PopulationGenetics.MoranTunnelingRate
