/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.PPZRound
meta import CSLibExt.Algorithms.SAT.PPZRound

/-! # Regressions for forced values and one PPZ round -/

open Cslib.Algorithms.SAT.PPZ
open Cslib.Logic.LegacyPL

private def unset : PartialAssignment := fun _ => none

private def zeroDraws {n : Nat} (i : Fin n) : Fin (n - i.val) := ⟨0, by omega⟩

private def swapDraws (i : Fin 2) : Fin (2 - i.val) :=
  ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩

private def chain : CNF := [[(1, true)], [(1, false), (4, false)], [(4, true), (9, true)]]

private def chainAssignment : Nat → Bool :=
  roundWithOrder chain #v[1, 4, 9] (fun i => i.val == 1)

-- The three noncontiguous variables all ignore guesses of the opposite bits.
example : chainAssignment 1 = true ∧ chainAssignment 4 = false ∧
    chainAssignment 9 = true ∧ chainAssignment 2 = false := by decide

example : Succeeds chain chainAssignment := by
  refine (CNF.satisfies_cons.mpr ⟨?_, CNF.satisfies_cons.mpr
    ⟨?_, CNF.satisfies_cons.mpr ⟨?_, CNF.satisfies_nil _⟩⟩⟩)
  · exact ⟨(1, true), by simp, CNFLiteral.satisfies_def.mpr (by decide)⟩
  · exact ⟨(4, false), by simp, CNFLiteral.satisfies_def.mpr (by decide)⟩
  · exact ⟨(9, true), by simp, CNFLiteral.satisfies_def.mpr (by decide)⟩

#guard let v := roundWithDraws chain zeroDraws (fun i => i.val == 1)
  [v 1, v 4, v 9, v 2] == [true, false, true, false]

private def orderSensitive : CNF := [[(0, true)], [(0, false), (1, true)]]

-- With all guesses false, moving variable 1 before 0 changes variable 1 from forced to guessed.
#guard roundWithDraws orderSensitive zeroDraws (fun _ => false) 1 == true
#guard roundWithDraws orderSensitive swapDraws (fun _ => false) 1 == false

-- An unset other variable is not falsified; a satisfied other literal also blocks forcing.
example : forcedValue [[(0, true), (1, false)]] unset 0 = none ∧
    forcedValue [[(0, true), (1, false)]] (fun x => if x = 1 then some false else none) 0 = none :=
  by decide

-- All copies of the forced literal are exempt, but a variable already set is never forced.
example : ForcedTo [[(3, false), (3, false)]] unset 3 false ∧
    ¬ForcedTo [[(3, false)]] (fun _ => some true) 3 false := by decide

-- Both polarities can be forced by different clauses. False first does not win.
private def conflict : CNF := [[(0, false)], [(0, true)]]

example : ForcedTo conflict unset 0 false ∧ ForcedTo conflict unset 0 true ∧
    forcedValue conflict unset 0 = some true := by decide

#guard roundWithDraws conflict zeroDraws (fun _ => false) 0 == true

example : ¬Succeeds conflict (roundWithDraws conflict zeroDraws (fun _ => false)) := by
  simp [Succeeds, conflict]

-- A tautological clause does not force either polarity, so supplied opposite guesses survive.
private def tautology : CNF := [[(0, false), (0, true), (0, true)]]

example : forcedValue tautology unset 0 = none := by decide

#guard roundWithDraws tautology zeroDraws (fun _ => false) 0 == false
#guard roundWithDraws tautology zeroDraws (fun _ => true) 0 == true

-- The PMF of the guessed bit is uniform, not just supported on two possible outcomes.
example : (roundDistribution tautology).map (· 0) =
    Cslib.Probability.PMF.uniformOfFintype Bool := by
  rw [roundDistribution_eq_uniform, PMF.map_bind]
  change (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 1))).bind
    (fun σ => ((Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Bool)).map
      (roundWithOrder tautology (Vector.ofFn fun i => (formulaVariables tautology)[σ i]))).map
        (· 0)) = _
  simp only [PMF.map_comp]
  have horder (σ : Equiv.Perm (Fin 1)) :
      (Vector.ofFn fun i => (formulaVariables tautology)[σ i]) = #v[0] := by
    rw [Equiv.Perm.subsingleton_eq_refl σ]
    apply Vector.toList_inj.mp
    simp [formulaVariables, tautology, CNFClause.vars, Vector.toList]
    rfl
  simp only [horder]
  have hguess : ((· 0) : (Nat → Bool) → Bool) ∘ roundWithOrder tautology #v[0] =
      ⇑(Equiv.funUnique (Fin 1) Bool) := by
    funext g
    rfl
  rw [hguess, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  exact PMF.bind_const _ _

example : forcedValue [[]] unset 0 = none := by decide

example : Succeeds [] (roundWithDraws [] zeroDraws Fin.elim0) := by simp [Succeeds]

example : ¬Succeeds [[]] (roundWithDraws [[]] zeroDraws Fin.elim0) := by simp [Succeeds]

-- Under the swapped order the first guess is now on variable 1, and the round fails.
#guard let (v, ok) := lazyRoundWithDraws orderSensitive zeroDraws (fun _ => false)
  [v 0, v 1, ok] == [true, true, true]
#guard let (v, ok) := lazyRoundWithDraws orderSensitive swapDraws (fun _ => false)
  [v 0, v 1, ok] == [true, false, false]
#guard let (v, ok) := lazyRoundWithDraws conflict zeroDraws (fun _ => false)
  v 0 && !ok
#guard (lazyRoundWithDraws [] zeroDraws Fin.elim0).2
#guard !(lazyRoundWithDraws [[]] zeroDraws Fin.elim0).2

example (formula : CNF) : (lazyRound formula).map Prod.fst = roundDistribution formula := by
  rw [lazyRound_eq_map, PMF.map_comp]
  exact PMF.map_id _

example : roundDistribution [] = PMF.pure (fun _ => false) := by
  rw [roundDistribution_eq_uniform]
  change (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 0))).bind
    (Function.const _ ((Cslib.Probability.PMF.uniformOfFintype (Fin 0 → Bool)).map
      (Function.const _ (fun _ => false)))) = _
  rw [PMF.map_const]
  exact PMF.bind_const _ _
