/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bounds for the explosion-time Green integral

Positivity and quantitative bounds for `meanExplosionTime`, derived from its
Catalan-constant evaluation.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2 (numbering of the arXiv version), Sections 2,
3, 4 and 6.
-/

@[expose] public section

open Real Set

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq

private theorem meanExplosionTime_pos : 0 < meanExplosionTime := by
  have hc : 0 < Real.catalanConstant := by
    have h := catalanConstant_mem_Icc.1
    linarith
  rw [meanExplosionTime_eq]
  exact div_pos (mul_pos (by norm_num) hc) (sqrt_pos.2 pi_pos)

private theorem meanExplosionTime_bounds :
    meanExplosionTime ∈ Icc (32 / (9 * √π)) (4 / √π) := by
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  have hc := catalanConstant_mem_Icc
  rw [meanExplosionTime_eq]
  constructor
  · calc
      _ = 4 * (8 / 9 : ℝ) / √π := by field_simp; norm_num
      _ ≤ 4 * Real.catalanConstant / √π :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 (by norm_num)) hp.le
  · apply div_le_div_of_nonneg_right _ hp.le
    linarith [hc.2]

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
