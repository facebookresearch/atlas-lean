/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.RainbowTableInversion
import Mathlib.Data.Fintype.Basic

open Cslib.Crypto.RainbowTable

namespace MathlibExtTest.ComputerScience.RainbowTableInversion

private def f : Fin 8 → Fin 8 := fun x => x + 1

private def R : ℕ → Fin 8 → Fin 8 := fun j x => x + (if j % 2 = 0 then 1 else 2)

private def starts : Fin 3 → Fin 8 :=
  fun j => if j = 0 then 0 else if j = 1 then 1 else 4

private theorem hend : Function.Injective (rainbowEndpoint f R starts 3) := by
  decide

private theorem covered4 : rainbowCovered f R starts 3 4 := ⟨0, 1, by decide, by decide⟩

private theorem covered1 : rainbowCovered f R starts 3 1 := ⟨0, 0, by decide, by decide⟩

private def fSq : Fin 8 → Fin 8 := fun x => x * x

private def RSq : ℕ → Fin 8 → Fin 8 :=
  fun j x => if j = 1 then x + 1 else if j = 2 then x + 2 else x + 3

private def startsSq : Fin 2 → Fin 8 := fun j => if j = 0 then 0 else 3

private theorem hendSq : Function.Injective (rainbowEndpoint fSq RSq startsSq 3) := by
  decide

private theorem coveredSq0 : rainbowCovered fSq RSq startsSq 3 0 :=
  ⟨0, 0, by decide, by decide⟩

example : ∃ x, (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).preimage
    = some x ∧ f x = 4 :=
  (rainbowTableInversion f R starts hend).1 4 covered4

example : ∃ x, (rainbowSearch f R (rainbowTableList f R starts 3) 3 1).preimage
    = some x ∧ f x = 1 :=
  (rainbowTableInversion f R starts hend).1 1 covered1

example : rainbowPrecomputeEvals f R starts 3 = 3 * 3 :=
  (rainbowTableInversion f R starts hend).2.1

example : (rainbowTableList f R starts 3).length = 3 :=
  (rainbowTableInversion f R starts hend).2.2.1

example : (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).lookupEvals
    ≤ 3 * (3 + 1) / 2 ∧
    (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).regenCount ≤ 3 ∧
    (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).regenEvals ≤
      (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).regenCount * 3 :=
  (rainbowTableInversion f R starts hend).2.2.2.1 4

example : ∀ x₀ y, (rainbowRegenCounted f R x₀ 3 y).2 ≤ 3 :=
  (rainbowTableInversion f R starts hend).2.2.2.2

example : (rainbowSearch f R (rainbowTableList f R starts 3) 3 4).lookupEvals ≤ 6 := by
  have h := ((rainbowTableInversion f R starts hend).2.2.2.1 4).1
  simpa using h

example : rainbowSearch f R (rainbowTableList f R starts 3) 3 2 =
    ⟨some 1, 0, 1, 3⟩ := by
  rfl

example : rainbowSearch f R (rainbowTableList f R starts 3) 3 4 =
    ⟨some 3, 1, 1, 2⟩ := by
  rfl

example : rainbowSearch f R (rainbowTableList f R starts 3) 3 1 =
    ⟨some 0, 3, 1, 1⟩ := by
  rfl

example : rainbowSearch f R (rainbowTableList f R starts 3) 3 3 =
    ⟨none, 3, 0, 0⟩ := by
  rfl

example : rainbowRegenCounted f R 1 3 7 = (some 6, 3) := by decide

example : rainbowRegenCounted f R 0 3 7 = (none, 3) := by decide

example : rainbowTableList f R starts 3 = [(0, 0), (1, 1), (4, 4)] := by decide

example : rainbowPrecomputeEvals f R starts 3 = 9 := by decide

example : ∃ x, (rainbowSearch fSq RSq (rainbowTableList fSq RSq startsSq 3) 3 0).preimage
    = some x ∧ fSq x = 0 :=
  (rainbowTableInversion fSq RSq startsSq hendSq).1 0 coveredSq0

example : rainbowSearch fSq RSq (rainbowTableList fSq RSq startsSq 3) 3 0 =
    ⟨some 0, 3, 2, 4⟩ := by
  rfl

example : rainbowSearch fSq RSq (rainbowTableList fSq RSq startsSq 3) 3 7 =
    ⟨none, 3, 2, 6⟩ := by
  rfl

example : rainbowTableList fSq RSq startsSq 3 = [(0, 4), (3, 7)] := by decide

example : rainbowPrecomputeEvals fSq RSq startsSq 3 = 6 := by decide

example : rainbowSuffix f R 4 2 1 = 0 := by decide

end MathlibExtTest.ComputerScience.RainbowTableInversion
