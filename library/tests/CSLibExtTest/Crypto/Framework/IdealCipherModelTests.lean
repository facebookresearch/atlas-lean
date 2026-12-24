/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.IdealCipherModel

namespace Cslib.Crypto.FrameworkTests.IdealCipherModel

open Cslib.Crypto.Framework Cslib.Crypto.Framework.IdealCipherModel
open Cslib.Crypto.Framework.LazySampling Cslib.Probability.PMF

/-! Two keys and three blocks. -/

private abbrev KeyTables : Type := Bool → Table (Fin 3) (Fin 3)

private def noEntries : KeyTables := fun _ => Table.empty

-- Key `true` records the block `1` at the block `0`; key `false` records nothing.
private def recorded : KeyTables :=
  Function.update noEntries true (Function.update Table.empty 0 (some 1))

-- The ideal cipher with two keys draws the two permutations independently and uniformly.
example : idealCipher Bool (Fin 3) =
    ((uniformOfFintype (Equiv.Perm (Fin 3))).bind fun a =>
      (uniformOfFintype (Equiv.Perm (Fin 3))).map fun b => (a, b)).map
        (Equiv.boolArrowEquivProd (Equiv.Perm (Fin 3))).symm := by
  rw [uniformOfFintype_prod, uniformOfFintype_map_equiv]
  rfl

-- From empty tables, the answer to a forward query is uniform on the blocks.
example : (lazyHandler noEntries (.forward true 0)).map Prod.fst = uniformOfFintype (Fin 3) := by
  simp only [lazyHandler, lazyRP, runState, rpStep, PMF.map_comp]
  rw [PMF.bind_pure, lazyStep_of_none _ rfl, PMF.map_comp]
  simp only [noEntries, freshSet_empty, condUniform_univ, Function.comp_def]
  exact PMF.map_id _

-- A recorded pair answers the inverse query with its input, whatever the direction of the query
-- that recorded it, and keeps the tables.
example : lazyHandler recorded (.inverse true 1) = PMF.pure (0, recorded) := by
  have hex : ∃ x, recorded true x = some 1 := ⟨0, by simp [recorded]⟩
  have hone : ∀ x : Fin 3, recorded true x = some 1 → x = 0 := by
    intro x hx
    fin_cases x <;> simp_all [recorded, Table.empty]
  simp only [lazyHandler, hex, ite_true, hone _ (Function.invFun_eq hex)]

-- A fresh forward query is answered uniformly among the blocks that key `true` has not used as
-- answers, here `0` and `2`.
example : (lazyHandler recorded (.forward true 2)).map Prod.fst =
    uniformOfFinset {0, 2} (by simp) := by
  have hfresh : freshSet (recorded true) = {0, 2} := by
    ext y
    fin_cases y <;> simp [mem_freshSet, recorded, Table.empty, Function.update_apply]
  have hnone : recorded true 2 = none := by simp [recorded, Table.empty]
  simp only [lazyHandler, lazyRP, runState, rpStep, PMF.map_comp]
  rw [PMF.bind_pure, lazyStep_of_none _ hnone, PMF.map_comp, hfresh,
    condUniform_of_nonempty (by simp)]
  exact PMF.map_id _

-- A fresh inverse query is answered uniformly among the blocks at which key `true` records
-- nothing, here `1` and `2`.
example : (lazyHandler recorded (.inverse true 0)).map Prod.fst =
    uniformOfFinset {1, 2} (by simp) := by
  have hno : ¬ ∃ x, recorded true x = some 0 := by
    rintro ⟨x, hx⟩
    fin_cases x <;> simp_all [recorded, Table.empty]
  have hfree : ({x | recorded true x = none} : Finset (Fin 3)) = {1, 2} := by
    ext x
    fin_cases x <;> simp [recorded, Table.empty]
  simp only [lazyHandler, hno, ite_false, PMF.map_comp, hfree, condUniform_of_nonempty
    (show ({1, 2} : Finset (Fin 3)).Nonempty by simp)]
  exact PMF.map_id _

-- The other key keeps its own table: its forward queries are still uniform on all blocks.
example : (lazyHandler recorded (.forward false 0)).map Prod.fst = uniformOfFintype (Fin 3) := by
  simp only [lazyHandler, lazyRP, runState, rpStep, PMF.map_comp]
  rw [PMF.bind_pure, lazyStep_of_none _ (by simp [recorded, noEntries, Table.empty]), PMF.map_comp]
  have : recorded false = Table.empty := by simp [recorded, noEntries]
  simp only [this, freshSet_empty, condUniform_univ, Function.comp_def]
  exact PMF.map_id _

/-! Transcripts and the lazy sampler. -/

-- Ask the forward query `(true, 0)`, then the inverse query of its answer, and report whether the
-- second answer is `0`.
private noncomputable def askThenInvert : Adversary uniformFinFamily Bool (Fin 3) Bool :=
  queryThen (.forward true 0) fun y => queryThen (.inverse true y) fun x => pure (x == 0)

-- Against a family of permutations, the transcript lists both queries with their answers.
example (π : Bool → Equiv.Perm (Fin 3)) :
    runWithTranscript cipherHandler askThenInvert π =
      PMF.pure (true, [(.forward true 0, π true 0), (.inverse true (π true 0), 0)]) := by
  simp [runWithTranscript, askThenInvert, cipherHandler, PMF.pure_map]

-- Private draws are not recorded.
example (h : Unit → Query Bool (Fin 3) → PMF (Fin 3 × Unit)) :
    runWithTranscript h (uniformThen 1 fun b => pure b : Adversary uniformFinFamily Bool (Fin 3)
      (Fin 2)) () = (uniformOfFintype (Fin 2)).map fun b => (b, []) := by
  rw [runWithTranscript, runProbabilisticOracle_uniform, PMF.map_bind]
  simp only [runProbabilisticOracle_pure, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

-- Through the lazy sampler, the inverse query returns the input of the forward query every time.
example : (runWithTranscript lazyHandler askThenInvert noEntries).map Prod.fst = PMF.pure true := by
  rw [show noEntries = fun _ => Table.empty from rfl, runWithTranscript_lazyHandler, PMF.map_bind]
  simp [runWithTranscript, askThenInvert, cipherHandler, PMF.pure_map]

-- The same round trip after a private uniform draw of the key.
private noncomputable def drawThenAsk : Adversary uniformFinFamily Bool (Fin 3) Bool :=
  uniformThen 1 fun b => queryThen (.forward (b == 0) 0) fun y =>
    queryThen (.inverse (b == 0) y) fun x => pure (x == 0)

example : (runWithTranscript lazyHandler drawThenAsk noEntries).map Prod.fst = PMF.pure true := by
  rw [show noEntries = fun _ => Table.empty from rfl, runWithTranscript_lazyHandler, PMF.map_bind]
  simp [runWithTranscript, drawThenAsk, uniformThen, cipherHandler, PMF.pure_map, PMF.map_bind,
    PMF.bind_const]

end Cslib.Crypto.FrameworkTests.IdealCipherModel
