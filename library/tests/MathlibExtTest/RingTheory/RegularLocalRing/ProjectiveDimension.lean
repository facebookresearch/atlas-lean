/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Tests: projective dimension over regular local rings
-/

open CategoryTheory IsLocalRing MathlibExt.RingTheory.GlobalDimension

universe v u

namespace MathlibExtTest.RingTheory.RegularLocalRing.ProjectiveDimension

/-- `K` is an `n`-th syzygy of some module: it ends an exact sequence
`0 → K → P_(n-1) → ⋯ → P_0 → M → 0` with projective modules `P_i`. -/
private inductive IsSyzygy {R : Type u} [CommRing R] : ℕ → ModuleCat.{v} R → Prop
  | zero (M : ModuleCat.{v} R) : IsSyzygy 0 M
  | succ {n : ℕ} (S : ShortComplex (ModuleCat.{v} R)) (hS : S.ShortExact) (h : Projective S.X₂)
      (h₃ : IsSyzygy n S.X₃) : IsSyzygy (n + 1) S.X₁

/-- Over a regular local ring of dimension at most `n`, every `n`-th syzygy is projective. -/
example {R : Type u} [CommRing R] [IsRegularLocalRing R] [Small.{v} R] {n : ℕ}
    (hn : ringKrullDim R ≤ n) {K : ModuleCat.{v} R} (hK : IsSyzygy n K) : Projective K := by
  have h (m k : ℕ) (hm : m + k = n) {K : ModuleCat.{v} R} (hK : IsSyzygy m K) :
      HasProjectiveDimensionLE K k := by
    induction hK generalizing k with
    | zero M =>
      obtain rfl : k = n := by omega
      exact (projectiveDimension_le_iff M k).1
        ((IsRegularLocalRing.projectiveDimension_le_ringKrullDim M).trans hn)
    | succ S hS h _ ih => exact (hS.hasProjectiveDimensionLT_X₃_iff k h).1 (ih (k + 1) (by omega))
  exact (projective_iff_hasProjectiveDimensionLE_zero K).2 (h n 0 rfl hK)

private lemma ringKrullDim_eq_zero (K : Type u) [Field K] : ringKrullDim K = 0 := by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, maximalIdeal_eq_bot,
    Submodule.spanFinrank_bot, Nat.cast_zero]

/-- A field has global dimension zero. -/
example (K : Type u) [Field K] : globalDimension K = 0 :=
  le_antisymm (WithBot.coe_le_coe.1 ((IsRegularLocalRing.globalDimension_le_ringKrullDim K).trans
    (ringKrullDim_eq_zero K).le)) zero_le

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Over a discrete valuation ring, every module has projective dimension at most one. -/
private lemma projectiveDimension_le_one [Small.{v} R] (M : ModuleCat.{v} R) :
    projectiveDimension M ≤ 1 :=
  (IsRegularLocalRing.projectiveDimension_le_ringKrullDim M).trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one R).le

/-- The residue field attains the bound. -/
private lemma projectiveDimension_residueField :
    projectiveDimension (ModuleCat.of R (ResidueField R)) = 1 := by
  refine le_antisymm (projectiveDimension_le_one R _) (not_lt.1 fun h ↦ ?_)
  have := projective_iff_hasProjectiveDimensionLT_one.2 (projectiveDimension_lt_iff.1 h)
  -- A section of `R → ResidueField R` maps `1` to an element killed by a uniformizer.
  let π : ModuleCat.of R R ⟶ ModuleCat.of R (ResidueField R) :=
    ModuleCat.ofHom (Algebra.linearMap R (ResidueField R))
  have : Epi π := (ModuleCat.epi_iff_surjective π).2 residue_surjective
  let s := Projective.factorThru (𝟙 (ModuleCat.of R (ResidueField R))) π
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h₁ : x • (1 : ResidueField R) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact (residue_eq_zero_iff x).2 ((mem_maximalIdeal x).2 hx.not_isUnit)
  have h₂ : x * s (1 : ResidueField R) = 0 :=
    (s.hom.map_smul x 1).symm.trans ((congrArg s.hom h₁).trans (map_zero _))
  have h₃ : π (s (1 : ResidueField R)) = 1 :=
    congr($(Projective.factorThru_comp (𝟙 (ModuleCat.of R (ResidueField R))) π) 1)
  rw [(mul_eq_zero.1 h₂).resolve_left hx.ne_zero, map_zero] at h₃
  exact zero_ne_one h₃

/-- So a discrete valuation ring has global dimension one. -/
example : globalDimension R = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun h ↦ ?_)
  · exact (globalDimension_le_iff R 1).2 (projectiveDimension_le_one R)
  · have h := (globalDimension_le_iff R 0).1 (Order.lt_one_iff.1 h).le
      (ModuleCat.of R (ResidueField R))
    rw [projectiveDimension_residueField] at h
    exact absurd h (by decide)

end DVR

end MathlibExtTest.RingTheory.RegularLocalRing.ProjectiveDimension
