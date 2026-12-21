/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.FiniteRealization
import Mathlib.Data.Fintype.EquivFin

open MathlibExt.GameTheory.ExtensiveFormGameWanted

namespace FiniteRealizationTest

private abbrev Menu (_ : Unit) (_ : Unit) := Bool
private abbrev Tree := GameTree Unit (fun _ => Unit) Menu
private def payoff (a : Bool) (_ : Unit) : ℝ := if a then 3 else 1
private abbrev child (a : Bool) : Tree := .leaf (payoff a)
private abbrev game : Game Unit (fun _ => Unit) Menu :=
  ⟨.decision () () child, fun i h => by
    cases i; cases h; exact Occurs.here (C := Menu) () () child⟩
private noncomputable abbrev realizing := finiteExtensiveFormGame Unit (fun _ => Unit) Menu

-- Even after mapping to payoffs, play must distinguish the two different terminal histories.
example (a : Bool) : (realizing.pureDistribution game (fun _ _ => a)).map (leafPayoff game.tree) =
    PMF.pure (payoff a) := by
  let e : Bool ≃ Fin 2 := finTwoEquiv.symm
  let next (k : Fin 2) := MathlibExt.GameTheory.PerfectInfoGame.leaf (payoff (e.symm k))
  let sub (k : Fin 2) : (next k).Profile := .leaf (payoff (e.symm k))
  let τ := MathlibExt.GameTheory.PerfectInfoGame.Profile.node () next (e a) sub
  have hc : CompatibleProfile (fun _ _ => a) game.tree τ := by
    refine CompatibleProfile.decision (C := Menu) (σ := fun _ _ => a) (i := ()) (h := ())
      child next e (e a) sub rfl ?_
    intro c
    cases c <;> exact CompatibleProfile.leaf (σ := fun (_ : Unit) (_ : Unit) => a) (C := Menu) _
  have h := realizing.perfectInfo_agreement game _ τ hc
  simpa [τ, sub, MathlibExt.GameTheory.PerfectInfoGame.Profile.outcome] using h

-- A deterministic chance law still records *which* branch was drawn, even when both
-- children have the same payoff. Raw subtrees need not mention every information set.
example (k : Fin 2) (σ : ∀ i, BehaviorStrategy Menu i) :
    realizing.treeSemantics.behaviorDistribution
      (.chance (PMF.pure k) (fun _ => GameTree.leaf (payoff false))) σ =
      PMF.pure (⟨k, PUnit.unit⟩ : Σ _ : Fin 2, PUnit) := by
  let kids (_ : Fin 2) : Tree := .leaf (payoff false)
  have law := realizing.treeSemantics.behavior_chance (PMF.pure k) kids σ
  rw [PMF.pure_bind] at law
  have leaf := realizing.treeSemantics.behavior_leaf (payoff false) σ
  exact law.trans ((congrArg (PMF.map (Sigma.mk k)) leaf).trans (PMF.pure_map _ _))

end FiniteRealizationTest
