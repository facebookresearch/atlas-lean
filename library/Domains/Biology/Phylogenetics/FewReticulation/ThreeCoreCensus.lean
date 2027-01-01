/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.ThreeCoreRow0
public import Domains.Biology.Phylogenetics.FewReticulation.ThreeCoreRow1
public import Domains.Biology.Phylogenetics.FewReticulation.ThreeCoreRow2
public import Domains.Biology.Phylogenetics.FewReticulation.ThreeCoreRow3

/-!
# Certified three-reticulation census

The first three source slots partition the ordered core set into $4^3$ disjoint blocks.
The two sums below give the exact size and the packed split-count histogram.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalForestCensus

open NormalCoreBlocks

/-- Three-reticulation weighted census at 1. -/
theorem cores_three_card : weight (1 : ℕ) 3 = 202080 := by
  rw [weight_blocks]
  have u00 := slotSum (f := block 1 none none)
    (firstValue block_000) (firstValue block_001) (firstValue block_002) (firstValue block_003)
  have u01 := slotSum (f := block 1 none (some 0))
    (firstValue block_010) (firstValue block_011) (firstValue block_012) (firstValue block_013)
  have u02 := slotSum (f := block 1 none (some 1))
    (firstValue block_020) (firstValue block_021) (firstValue block_022) (firstValue block_023)
  have u03 := slotSum (f := block 1 none (some 2))
    (firstValue block_030) (firstValue block_031) (firstValue block_032) (firstValue block_033)
  have r0 := slotSum (f := fun b => ∑ c, block 1 none b c) u00 u01 u02 u03
  have u10 := slotSum (f := block 1 (some 0) none)
    (firstValue block_100) (firstValue block_101) (firstValue block_102) (firstValue block_103)
  have u11 := slotSum (f := block 1 (some 0) (some 0))
    (firstValue block_110) (firstValue block_111) (firstValue block_112) (firstValue block_113)
  have u12 := slotSum (f := block 1 (some 0) (some 1))
    (firstValue block_120) (firstValue block_121) (firstValue block_122) (firstValue block_123)
  have u13 := slotSum (f := block 1 (some 0) (some 2))
    (firstValue block_130) (firstValue block_131) (firstValue block_132) (firstValue block_133)
  have r1 := slotSum (f := fun b => ∑ c, block 1 (some 0) b c) u10 u11 u12 u13
  have u20 := slotSum (f := block 1 (some 1) none)
    (firstValue block_200) (firstValue block_201) (firstValue block_202) (firstValue block_203)
  have u21 := slotSum (f := block 1 (some 1) (some 0))
    (firstValue block_210) (firstValue block_211) (firstValue block_212) (firstValue block_213)
  have u22 := slotSum (f := block 1 (some 1) (some 1))
    (firstValue block_220) (firstValue block_221) (firstValue block_222) (firstValue block_223)
  have u23 := slotSum (f := block 1 (some 1) (some 2))
    (firstValue block_230) (firstValue block_231) (firstValue block_232) (firstValue block_233)
  have r2 := slotSum (f := fun b => ∑ c, block 1 (some 1) b c) u20 u21 u22 u23
  have u30 := slotSum (f := block 1 (some 2) none)
    (firstValue block_300) (firstValue block_301) (firstValue block_302) (firstValue block_303)
  have u31 := slotSum (f := block 1 (some 2) (some 0))
    (firstValue block_310) (firstValue block_311) (firstValue block_312) (firstValue block_313)
  have u32 := slotSum (f := block 1 (some 2) (some 1))
    (firstValue block_320) (firstValue block_321) (firstValue block_322) (firstValue block_323)
  have u33 := slotSum (f := block 1 (some 2) (some 2))
    (firstValue block_330) (firstValue block_331) (firstValue block_332) (firstValue block_333)
  have r3 := slotSum (f := fun b => ∑ c, block 1 (some 2) b c) u30 u31 u32 u33
  exact (slotSum (f := fun a => ∑ b, ∑ c, block 1 a b c) r0 r1 r2 r3).trans (by rfl)

/-- Three-reticulation weighted census at 1000000. -/
theorem cores_three_digits : weight (1000000 : ℕ) 3 = 30240080784069456020064001536000000 := by
  rw [weight_blocks]
  have u00 := slotSum (f := block 1000000 none none)
    (secondValue block_000) (secondValue block_001) (secondValue block_002) (secondValue block_003)
  have u01 := slotSum (f := block 1000000 none (some 0))
    (secondValue block_010) (secondValue block_011) (secondValue block_012) (secondValue block_013)
  have u02 := slotSum (f := block 1000000 none (some 1))
    (secondValue block_020) (secondValue block_021) (secondValue block_022) (secondValue block_023)
  have u03 := slotSum (f := block 1000000 none (some 2))
    (secondValue block_030) (secondValue block_031) (secondValue block_032) (secondValue block_033)
  have r0 := slotSum (f := fun b => ∑ c, block 1000000 none b c) u00 u01 u02 u03
  have u10 := slotSum (f := block 1000000 (some 0) none)
    (secondValue block_100) (secondValue block_101) (secondValue block_102) (secondValue block_103)
  have u11 := slotSum (f := block 1000000 (some 0) (some 0))
    (secondValue block_110) (secondValue block_111) (secondValue block_112) (secondValue block_113)
  have u12 := slotSum (f := block 1000000 (some 0) (some 1))
    (secondValue block_120) (secondValue block_121) (secondValue block_122) (secondValue block_123)
  have u13 := slotSum (f := block 1000000 (some 0) (some 2))
    (secondValue block_130) (secondValue block_131) (secondValue block_132) (secondValue block_133)
  have r1 := slotSum (f := fun b => ∑ c, block 1000000 (some 0) b c) u10 u11 u12 u13
  have u20 := slotSum (f := block 1000000 (some 1) none)
    (secondValue block_200) (secondValue block_201) (secondValue block_202) (secondValue block_203)
  have u21 := slotSum (f := block 1000000 (some 1) (some 0))
    (secondValue block_210) (secondValue block_211) (secondValue block_212) (secondValue block_213)
  have u22 := slotSum (f := block 1000000 (some 1) (some 1))
    (secondValue block_220) (secondValue block_221) (secondValue block_222) (secondValue block_223)
  have u23 := slotSum (f := block 1000000 (some 1) (some 2))
    (secondValue block_230) (secondValue block_231) (secondValue block_232) (secondValue block_233)
  have r2 := slotSum (f := fun b => ∑ c, block 1000000 (some 1) b c) u20 u21 u22 u23
  have u30 := slotSum (f := block 1000000 (some 2) none)
    (secondValue block_300) (secondValue block_301) (secondValue block_302) (secondValue block_303)
  have u31 := slotSum (f := block 1000000 (some 2) (some 0))
    (secondValue block_310) (secondValue block_311) (secondValue block_312) (secondValue block_313)
  have u32 := slotSum (f := block 1000000 (some 2) (some 1))
    (secondValue block_320) (secondValue block_321) (secondValue block_322) (secondValue block_323)
  have u33 := slotSum (f := block 1000000 (some 2) (some 2))
    (secondValue block_330) (secondValue block_331) (secondValue block_332) (secondValue block_333)
  have r3 := slotSum (f := fun b => ∑ c, block 1000000 (some 2) b c) u30 u31 u32 u33
  exact (slotSum (f := fun a => ∑ b, ∑ c, block 1000000 a b c) r0 r1 r2 r3).trans (by rfl)

end NormalForestCensus

end Domains.Biology.Phylogenetics.FewReticulation
