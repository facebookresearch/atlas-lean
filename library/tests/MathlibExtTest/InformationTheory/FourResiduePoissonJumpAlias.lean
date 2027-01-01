/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourResiduePoissonJumpAlias
import Mathlib.Tactic

open Complex InformationTheory

-- At total odd intensity 2π even strictly positive single and triple intensities
-- can be exchanged without changing either Fourier reading.
example (b : ℝ) :
    let F := fun (a b c : ℝ) (z : ℂ) =>
      cexp ((a:ℂ)*(z-1)+(b:ℂ)*(z^2-1)+(c:ℂ)*(z^3-1))
    let row := fun a c : ℝ => (F a b c (-1),F a b c I)
    row (3*Real.pi/2) (Real.pi/2)=row (Real.pi/2) (3*Real.pi/2) := by
  intro F row
  apply (four_residue_poisson_jump_alias.2.1 _ _ _ _ _ _).mpr
  exact ⟨by ring,rfl,1,by push_cast; ring⟩
