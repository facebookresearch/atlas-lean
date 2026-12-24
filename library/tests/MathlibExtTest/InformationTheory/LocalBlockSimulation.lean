/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.InformationTheory.LocalBlockSimulation

open CodingTheory.LocalBlockSimulation Finset
open scoped BigOperators

-- Each repeated-symbol inner block has three physical bits. Its local decoder reads only one.
private def oneRead (r : Fin 3) : Plan (Fin 3) Bool Bool 1 := .ask r .done
private def chooseSecond : Plan (Fin 3) Bool Bool 2 :=
  .ask 0 (fun a ↦ .ask (if a then 1 else 2) .done)
private def repeatIndex : Plan (Fin 3) Bool Bool 2 :=
  .ask 1 (fun a ↦ .ask 1 (fun b ↦ .done (a == b)))
private def actual (ij : Fin 3 × Fin 3) : Bool :=
  decide (ij.1 = 0 ∨ (ij.1 = 1 ∧ ij.2 ≠ 0))
private def result (z : Fin 3 → Fin 3) :=
  run actual (simulate (fun i ↦ oneRead (z i)) chooseSecond)

#guard result (fun _ ↦ 0) = false
#guard result (fun _ ↦ 2) = true
#guard (univ.filter (fun z ↦ result z)).card = 18
#guard (𝔼 z, if result z then (0 : ℚ) else 1) = 1 / 3
#guard (univ.filter (fun z : Fin 3 → Fin 3 ↦
  run actual (simulate (fun i ↦ oneRead (z i)) repeatIndex))).card = 27

-- Changing the first answer changes which block receives the second physical query.
#guard !(run (fun ij : Fin 3 × Fin 3 ↦ decide (ij.1 = 1))
  (simulate (fun _ ↦ oneRead 0) chooseSecond))

example (z : Fin 3 → Fin 3) : Plan (Fin 3 × Fin 3) Bool Bool 2 :=
  simulate (fun i ↦ oneRead (z i)) chooseSecond


-- Interpret the same received bits as corruption of three true repetition blocks. The last
-- block is wholly corrupt; the middle block has one error. A random outer read now fails
-- on exactly four of the nine block/position pairs.
private def readBlock (i : Fin 3) : Plan (Fin 3) Bool Bool 1 := .ask i .done
#guard (∑ i : Fin 3, (univ.filter (fun j ↦ actual (i, j) = false)).card) = 4
#guard (𝔼 i : Fin 3, 𝔼 z : Fin 3 → Fin 3, if run actual
    (simulate (fun j ↦ oneRead (z j)) (readBlock i)) then (0 : ℚ) else 1) = 4 / 9

-- Radius b=1 allows a completely arbitrary reply from one block. State the two component
-- guarantees as hypotheses and check that the compiled bound charges exactly one inner error.
example (α η : ℚ) (hη : 0 ≤ η)
    (hi : ∀ i : Fin 3, (univ.filter (fun j ↦ actual (i, j) ≠ true)).card < 3 →
      (𝔼 r, if run (fun j ↦ actual (i, j)) (oneRead r) = true then (0 : ℚ) else 1) ≤ η)
    (ho : ∀ v : Fin 3 → Bool, (univ.filter (fun i ↦ v i ≠ true)).card ≤ 1 →
      (𝔼 i, if run v (readBlock i) = true then (0 : ℚ) else 1) ≤ α) :
    (𝔼 i : Fin 3, 𝔼 z : Fin 3 → Fin 3, if run actual
      (simulate (fun j ↦ oneRead (z j)) (readBlock i)) = true then (0 : ℚ) else 1) ≤ α + η := by
  have h := simulated_error (fun _ : Fin 3 ↦ true) (fun b (_ : Fin 3) ↦ b) actual true
    oneRead readBlock 1 3 α η hη (by decide) hi ho
  simpa only [Nat.cast_one, one_mul] using h
