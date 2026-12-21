/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

/-!
# Valence checks on small molecules

With budgets C = 4, N = 3, O = 2 and H = 1, the ethene and ethyne carbon skeletons respect
valence, carbon dioxide has no unspent valence, and a carbon with five single bonds to hydrogen
is not admissible. The examples also distinguish promotion by one unit from inserting a new bond.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

private inductive Atom where
  | C | N | O | H

private def budget : Atom → ℕ
  | .C => 4
  | .N => 3
  | .O => 2
  | .H => 1

private def unbonded {V : Type*} [Fintype V] [DecidableEq V] (t : V → Atom) :
    MolecularGraph V Atom where
  atomType := t
  bondOrder _ := none
  loopless _ := rfl

private def carbonPair := unbonded (V := Fin 2) fun _ => Atom.C
private def ethene := carbonPair.setBond (u := 0) (v := 1) (by decide) (some .double)
private def ethyne := ethene.setBond (u := 1) (v := 0) (by decide) (some .triple)

example : ∀ v, ethene.explicitDegree v = 2 ∧ ethene.implicitValence budget v = 2 := by decide
example : ethene.IsAdmissible budget := by decide
example : ∀ v, ethyne.explicitDegree v = 3 ∧ ethyne.implicitValence budget v = 1 := by decide

private def carbonDioxide :=
  let atoms := unbonded (V := Fin 3) fun v => if v = 1 then Atom.C else Atom.O
  let first := atoms.setBond (u := 0) (v := 1) (by decide) (some .double)
  first.setBond (u := 1) (v := 2) (by decide) (some .double)

example : carbonDioxide.explicitDegree 0 = 2 ∧ carbonDioxide.explicitDegree 1 = 4 ∧
    carbonDioxide.explicitDegree 2 = 2 := by decide
example : carbonDioxide.IsAdmissible budget ∧ ∀ v, carbonDioxide.implicitValence budget v = 0 := by
  decide

private def pentavalent :=
  let atoms := unbonded (V := Fin 6) fun v => if v = 0 then Atom.C else Atom.H
  let a := atoms.setBond (u := 0) (v := 1) (by decide) (some .single)
  let b := a.setBond (u := 0) (v := 2) (by decide) (some .single)
  let c := b.setBond (u := 0) (v := 3) (by decide) (some .single)
  let d := c.setBond (u := 0) (v := 4) (by decide) (some .single)
  d.setBond (u := 0) (v := 5) (by decide) (some .single)

example : pentavalent.explicitDegree 0 = 5 := by decide
example : ¬pentavalent.IsAdmissible budget := fun h => (by decide : ¬5 ≤ 4) (h 0)

example : ethene.totalBondOrder = 2 ∧ ethyne.totalBondOrder = 3 ∧
    carbonDioxide.totalBondOrder = 4 := by decide

-- The old pair is already double, so promotion to a triple spends only one additional unit.
example : ethyne.IsAdmissible budget := by
  apply (ethene.isAdmissible_promoteBond_iff (ν := budget) (by decide)
    (u := 1) (v := 0) (by decide) (a := .double) (b := .triple) (by decide)
    (δ := 1) (by decide)).2
  decide

-- For a C/O pair a new triple bond fits carbon's four-unit budget, but not oxygen's two.
example : let co := unbonded (V := Fin 2) fun v => if v = 0 then Atom.C else Atom.O
    ¬(co.setBond (u := 0) (v := 1) (by decide) (some .triple)).IsAdmissible budget := by
  dsimp only
  rw [MolecularGraph.isAdmissible_addBond_iff _ (by decide) _ (by decide)]
  decide

-- Saturating ethene gives both carbons degree four and every new hydrogen degree one.
example : ∀ x, (ethene.saturate budget).explicitDegree x = (x.elim (fun _ => 4) (fun _ => 1)) := by
  intro x
  rw [ethene.saturate_explicitDegree (by decide : ethene.IsAdmissible budget)]
  cases x <;> rfl

end Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
