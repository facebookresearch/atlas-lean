/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.FluxomerBalances
import Mathlib.Tactic.NormNum

/-! # Tests for fluxomer labeling and atom transitions -/

open Fluxomer

namespace FluxomerTests

noncomputable section

-- One atom from each of two pools. The outputs exchange the atoms: the product in pool
-- `false` gets the right atom, not the left atom coming from that same pool.
private def exchange : Network Unit Bool (fun _ => 1) where
  leftSize _ := 1
  rightSize _ := 1
  left _ := .pool false (.refl _)
  right _ := .pool true (.refl _)
  distinct _ p h := by cases p <;> simp_all [Source.origin]
  transition _ p := some (if p then ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    else ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩)
  transition_disjoint := by
    intro i p q hpq f g hf hg
    cases p <;> cases q <;> try exact (hpq rfl).elim
    all_goals
      obtain rfl := Option.some.inj hf
      obtain rfl := Option.some.inj hg
      apply Set.disjoint_left.mpr
      rintro _ ⟨a, rfl⟩ ⟨b, h⟩
      cases h

-- Both targets are one-atom products. Even individually injective maps cannot assign the
-- same substrate position to the two product atoms of a single reaction.
example (N : Network Unit Bool (fun _ => 1))
    (f g : Fin 1 ↪ (Fin (N.leftSize ()) ⊕ Fin (N.rightSize ()))) (hcopy : f 0 = g 0) :
    ¬ (N.transition () false = some f ∧ N.transition () true = some g) := by
  rintro ⟨hf, hg⟩
  exact Set.disjoint_left.mp (N.transition_disjoint () Bool.false_ne_true hf hg)
    ⟨0, rfl⟩ ⟨0, hcopy.symm⟩

private def mixed : exchange.Entry := ⟨(), (fun _ => false), (fun _ => true)⟩

example : exchange.incomingMatrix false id (fun _ => true) mixed = 1 ∧
    exchange.incomingMatrix true id (fun _ => true) mixed = 0 := by
  classical
  simp [Network.incomingMatrix, Network.productLabel, mixed, exchange, Function.comp_def]
  refine ⟨rfl, fun h => ?_⟩
  have h' : false = true := congrFun h 0
  cases h'

-- All-wildcard readout, no loss of rate; the opposite full-pattern selector above rejected it.
example : exchange.incomingMatrix true (fun _ => ()) () mixed = 1 := by
  classical
  simp [Network.incomingMatrix, Network.productLabel, mixed, exchange]

example : exchange.outflow (fun _ => 12) false = 12 ∧
    exchange.outflow (fun _ => 12) true = 12 := by
  classical
  simp [Network.outflow, Source.origin, exchange]

-- Unequal substrate fractions on purpose: 12 · (1/4) · (2/3) = 2.
private def mix (p : Bool) (s : Label 1) : ℝ :=
  if p then (if s 0 then 2/3 else 1/3) else (if s 0 then 3/4 else 1/4)

private theorem read_id (a : Bool → Label 1 → ℝ) (p : Bool) (t : Label 1) :
    (Source.pool (n := fun _ => 1) p (Function.Embedding.refl _)).fraction a t = a p t := by
  change FunOnFinite.map id (a p) t = a p t
  rw [FunOnFinite.map_id]
  rfl

example : exchange.fluxomer (fun _ => 12) mix mixed = 2 := by
  change 12 * (Source.pool (n := fun _ => 1) false (.refl _)).fraction mix (fun _ => false) *
    (Source.pool (n := fun _ => 1) true (.refl _)).fraction mix (fun _ => true) = 2
  rw [read_id, read_id]
  norm_num [mix]

-- One positive steady state on this recycling network: every atom is unlabeled. The
-- incoming selector sends a single occupied column to precisely one row in each pool.
private def cold : exchange.Entry := ⟨(), (fun _ => false), (fun _ => false)⟩

private def coldFraction (_p : Bool) (s : Label 1) : ℝ := if s = (fun _ => false) then 1 else 0

private theorem cold_rates : exchange.fluxomer (fun _ => 12) coldFraction =
    Pi.single cold 12 := by
  classical
  funext ⟨⟨⟩, s, t⟩
  change Label 1 at s t
  change 12 * (Source.pool (n := fun _ => 1) false (.refl _)).fraction coldFraction s *
    (Source.pool (n := fun _ => 1) true (.refl _)).fraction coldFraction t = _
  rw [read_id, read_id]
  by_cases hs : s = (fun _ => false) <;> by_cases ht : t = (fun _ => false) <;>
    simp [Pi.single_apply, cold, coldFraction, hs, ht]
  · rfl
  · exact fun h => ht (congrArg Prod.snd h)
  · exact fun h => hs (congrArg Prod.fst h)
  · exact fun h => hs (congrArg Prod.fst h)

example : exchange.IsotopomerBalance (fun _ => 12) coldFraction := by
  classical
  intro p v
  rw [cold_rates, Matrix.mulVec_single]
  cases p <;> by_cases hv : v = (fun _ => false) <;>
    simp [Network.incomingMatrix, Network.productLabel, Network.outflow, Source.origin,
      exchange, cold, coldFraction, hv, Function.comp_def, eq_comm]

-- A boundary fragment of width zero multiplies all rates by one, for any supplied mixture.
example (w : Convexity.StdSimplex ℝ (Label 0)) (a : Bool → Label 1 → ℝ) (t : Label 0) :
    (Source.boundary (n := fun _ => 1) w).fraction a t = 1 := by
  exact w.weights_apply_eq_one t

end

end FluxomerTests
