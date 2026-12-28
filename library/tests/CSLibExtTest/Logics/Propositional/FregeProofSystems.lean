/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.FregeProofSystems

/-! # Tests for Frege proof systems -/

namespace Cslib.Logic.FregeTest

open Cslib.Logic.LegacyPL (Proposition)
open Frege

private def p : FregeFormula := .atom (some 0)
private def q : FregeFormula := .atom (some 1)

private def modusPonens : FregeRule where
  premises := [p, .imp p q]
  conclusion := q

-- Modus ponens is a non-vacuous sound rule scheme under every uniform substitution.
example : modusPonens.IsSound := by
  intro σ v _ h
  have hsubP : substitute σ p = σ 0 := by rfl
  have hsubQ : substitute σ q = σ 1 := by rfl
  have hsubImp : substitute σ (.imp p q) = .imp (σ 0) (σ 1) := by rfl
  have hp : (σ 0).evalBool v = true := by
    apply h (σ 0)
    change σ 0 ∈ [substitute σ p, substitute σ (.imp p q)]
    rw [hsubP, hsubImp]
    simp
  have himp : (Proposition.imp (σ 0) (σ 1)).evalBool v = true := by
    apply h (.imp (σ 0) (σ 1))
    change Proposition.imp (σ 0) (σ 1) ∈ [substitute σ p, substitute σ (.imp p q)]
    rw [hsubP, hsubImp]
    simp
  have heval : (Proposition.imp (σ 0) (σ 1)).evalBool v =
      (!(σ 0).evalBool v || (σ 1).evalBool v) :=
    Proposition.evalBool_imp (A := σ 0) (B := σ 1) (v := v)
  rw [heval, hp] at himp
  change (σ 1).evalBool v = true
  simpa using himp

-- The concrete complexity measures have their stated values on a two-line derivation.
example : Frege.length [p, .imp p q] = 2 := rfl
example : Frege.size [p, .imp p q] = 3 := rfl

end Cslib.Logic.FregeTest
