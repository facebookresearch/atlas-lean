/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.RecordedPresenceEffect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the effect of one recorded presence on rarefied pan and core counts

Four genomes and two families, with the presence table

| genome | family 0 | family 1 |
|---|---|---|
| `0` | yes | no |
| `1` | no | no |
| `2` | no | yes |
| `3` | no | yes |

so family `0` has frequency `d = 1` and genome `1` lacks it. Recording family `0` in genome
`1` moves, over the `2`-element row sets, the expected pan-genome size by
`C(4 - 1 - 1, 2 - 1) / C(4, 2) = 1 / 3` and the expected core-genome size by
`C(1, 2 - 1) / C(4, 2) = 1 / 6`, as the two conjuncts of
`Domains.Biology.RecordedPresenceEffect.expect_pan_core_single_presence` say. -/

namespace DomainsTest.Biology.RecordedPresenceEffect

open Domains.Biology.Omics.PanGenomeCurves Finset
open Domains.Biology.RecordedPresenceEffect
open scoped BigOperators

/-- The presence table: `presence g f` when genome `g` contains a member of family `f`. -/
def presence : Fin 4 → Fin 2 → Bool :=
  ![![true, false], ![false, false], ![false, true], ![false, true]]

/-- The presence table after recording family `0` in genome `1`. -/
def presence' : Fin 4 → Fin 2 → Bool :=
  ![![true, false], ![true, false], ![false, true], ![false, true]]

/-- The presence relation of the table. -/
def R (g : Fin 4) (f : Fin 2) : Prop := presence g f = true

/-- The presence relation after recording family `0` in genome `1`. -/
def R' (g : Fin 4) (f : Fin 2) : Prop := presence' g f = true

instance : DecidableRel R := fun g f => inferInstanceAs (Decidable (presence g f = true))

instance : DecidableRel R' := fun g f => inferInstanceAs (Decidable (presence' g f = true))

example : (𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 4)), (sizeCurves.pan R' A : ℝ)) -
    (𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 4)), (sizeCurves.pan R A : ℝ)) = 1 / 3 := by
  have hd : sizeCurves.frequency R 0 = 1 := by decide
  have habsent : ¬R 1 0 := by decide
  have hchange : ∀ g f, R' g f ↔ R g f ∨ (g = 1 ∧ f = 0) := by decide
  have h := expect_pan_core_single_presence R R' 1 0 1 2 hd habsent hchange
    (by decide : 1 ≤ 2) (by decide : 2 ≤ Fintype.card (Fin 4))
  have hc1 : (Fintype.card (Fin 4) - 1 - 1).choose (2 - 1) = 2 := by decide
  have hc2 : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [h.1, hc1, hc2]
  norm_num

example : (𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 4)), (sizeCurves.core R' A : ℝ)) -
    (𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 4)), (sizeCurves.core R A : ℝ)) = 1 / 6 := by
  have hd : sizeCurves.frequency R 0 = 1 := by decide
  have habsent : ¬R 1 0 := by decide
  have hchange : ∀ g f, R' g f ↔ R g f ∨ (g = 1 ∧ f = 0) := by decide
  have h := expect_pan_core_single_presence R R' 1 0 1 2 hd habsent hchange
    (by decide : 1 ≤ 2) (by decide : 2 ≤ Fintype.card (Fin 4))
  have hc1 : (1).choose (2 - 1) = 1 := by decide
  have hc2 : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [h.2, hc1, hc2]
  norm_num

end DomainsTest.Biology.RecordedPresenceEffect
