/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Crypto.Framework.SSP.StatePackages

/-! Regression tests for dispatch and state threading in state package composition. -/

namespace Cslib.Crypto.StatePackages

open Cslib.Crypto.Framework (OracleSig)
open Cslib.Crypto.Framework.SSP (Sessions)

private abbrev Counter := OracleSig Unit ℕ

private noncomputable def counter : Package ℕ Counter Counter where
  initial := PMF.pure 0
  body _ n := .liftBind (.inl ()) fun (x : ℕ) =>
    .liftBind (.inr ⟨ℕ, PMF.pure (n + 1)⟩) fun m => .pure (x + n, m)

private noncomputable def twice : Package ℕ Counter Counter where
  initial := PMF.pure 0
  body _ n := .liftBind (.inl ()) fun (x : ℕ) =>
    .liftBind (.inl ()) fun (y : ℕ) => .pure (x + y + n, n + 1)

private noncomputable def tick (_ : Unit) (r : ℕ) : PMF (ℕ × ℕ) := PMF.pure (r, r + 10)

-- The second inner call uses both the updated counter and the updated external state.
example : runOracle (statePackages.sequential twice counter) tick () ((2, 10), 3) =
    PMF.pure (39, ((3, 12), 23)) := by
  rw [statePackages.sequential_call]
  simp only [twice, counter, tick, runOracle, runProgram, PMF.pure_bind, PMF.pure_map]

private noncomputable def splitTick (q : (Counter + Counter).A) (r : ℕ) :
    PMF ((Counter + Counter).B q × ℕ) :=
  match q with
  | .inl _ => PMF.pure ((10 : ℕ), r + 1)
  | .inr _ => PMF.pure ((20 : ℕ), r + 2)

-- A right export calls the right import and leaves the left state unchanged.
example : runOracle (statePackages.parallel counter counter) splitTick (.inr ()) ((3, 5), 0) =
    PMF.pure ((25 : ℕ), ((3, 6), 2)) := by
  rw [statePackages.parallel_right]
  simp only [counter, splitTick, runOracle, runProgram, PMF.pure_bind, PMF.pure_map]

private noncomputable def sessionTick (q : (Sessions 2 Counter).A) (r : ℕ) :
    PMF ((Sessions 2 Counter).B q × ℕ) :=
  PMF.pure (q.1.val, r + 1)

-- A call in session 1 keeps its tag and changes only its own state.
example : runOracle (statePackages.replicate 2 counter) sessionTick (1, ()) (![(3 : ℕ), 5], 0) =
    PMF.pure (6, (![3, 6], 1)) := by
  have h : Function.update (![3, 5] : Fin 2 → ℕ) 1 6 = ![3, 6] := by
    funext i
    fin_cases i <;> rfl
  rw [statePackages.replicate_call]
  simp only [counter, sessionTick, runOracle, runProgram, PMF.pure_bind, PMF.pure_map]
  change PMF.pure (6, (Function.update (![3, 5] : Fin 2 → ℕ) 1 6, 1)) = _
  rw [h]

-- With no sessions, the unique state has mass 1.
example : (statePackages.replicate 0 counter).initial Fin.elim0 = 1 := by
  rw [statePackages.replicate_initial]
  simp

end Cslib.Crypto.StatePackages
