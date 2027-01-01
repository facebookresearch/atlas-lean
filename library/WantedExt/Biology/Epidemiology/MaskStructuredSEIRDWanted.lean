/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MaskStructuredSEIRD
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Reproduction numbers with universal and partial mask coverage

The two-type matrix keeps a column for each possible source status even when that group
has population share zero. Its outer product can vanish: for instance, everyone may wear a
mask that blocks all acquisition. The rank statement distinguishes this case from rank one.

Source: ATLAS, *Relative susceptibility and transmissibility of mask wearers*, Proposition,
Corollary and Expansion.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MaskStructuredSEIRDWanted

open Domains.Biology.Epidemiology.MaskStructuredSEIRD
open scoped NNReal unitInterval

/-- Under universal adoption, the spectral radius of the mask next-generation matrix is the
unmasked basic reproduction number `R₀ ≥ 0` times the product of the wearer's relative
transmissibility and susceptibility, each in `[0, 1]`. -/
theorem_wanted reproductionNumber_one (m : Mask) (R₀ : ℝ≥0) :
    reproductionNumber m R₀ 1 = (m.rt : ℝ) * m.rs * R₀

/-- Under proportional mixing with fixed mask status and coverage `f ∈ [0, 1]` independent
of infection, the spectral radius is the unmasked number `R₀ ≥ 0` times the weighted mean of
`1` and `rs * rt`, for relative susceptibility `rs` and transmissibility `rt` in `[0, 1]`.
The two-type matrix has rank one except when `R₀ = 0` or when coverage is universal and
susceptibility vanishes; in these cases its rank is zero. -/
theorem_wanted rank_and_reproductionNumber (m : Mask) (R₀ : ℝ≥0) (f : I) :
    (nextGenerationMatrix m R₀ f).rank = (if R₀ = 0 ∨ f = 1 ∧ m.rs = 0 then 0 else 1) ∧
      reproductionNumber m R₀ f = (R₀ : ℝ) * ((1 - (f : ℝ)) + f * (m.rs : ℝ) * m.rt)

end WantedExt.Biology.Epidemiology.MaskStructuredSEIRDWanted
