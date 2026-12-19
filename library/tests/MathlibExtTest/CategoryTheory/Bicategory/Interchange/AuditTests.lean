/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public meta import MathlibExt.CategoryTheory.Bicategory.Interchange.Audit
import Mathlib.CategoryTheory.Bicategory.Basic
/-!
# Interchange audit regression tests

Extracted from production `Interchange.Audit`. Guards `Layer`/`traceEq`
sanity and that `interchange_audit` diagnostic does not assign the goal,
reporting identical-order and equal-up-to-interchange verdicts while real
proofs close goals.
-/

namespace CategoryTheory.Interchange.AuditTests

open CategoryTheory Bicategory
open CategoryTheory.Interchange

section LayerRegression

private meta def regLayerA : Layer := ⟨`a, 0, 0⟩
private meta def regLayerB : Layer := ⟨`b, 1, 0⟩
private meta def regLayerBSameDepth : Layer := ⟨`b, 0, 0⟩

private meta def checkLayerRegression : Lean.Elab.Tactic.TacticM Unit := do
  unless traceEq #[regLayerA, regLayerB] #[regLayerA, regLayerB] do
    throwError "traceEq identical order failed"
  unless traceEq #[regLayerA, regLayerB] #[regLayerB, regLayerA] do
    throwError "traceEq disjoint swap should commute"
  if traceEq #[regLayerA, regLayerBSameDepth] #[regLayerBSameDepth, regLayerA] then
    throwError "traceEq same-depth swap must not commute"
  if traceEq #[regLayerA] #[regLayerA, regLayerB] then
    throwError "traceEq size mismatch must be non-equivalent"

-- Meta assertions via `run_tac` evaluating the existing `meta traceEq`.
set_option linter.unusedTactic false in
example : True := by
  run_tac checkLayerRegression
  trivial

-- Genuine `whisker_exchange`-shaped goal: audit reports equal-up-to-interchange
-- and a real proof closes the goal. The audit never assigns the goal.
set_option linter.unusedTactic false in
example {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    whiskerLeft f θ ≫ whiskerRight η i =
      whiskerRight η h ≫ whiskerLeft g θ := by
  interchange_audit
  exact whisker_exchange η θ

-- Identical-order audit: both sides have the same layer order, so the audit
-- reports the identical-order verdict and `rfl` closes the goal.
set_option linter.unusedTactic false in
example {B : Type*} [Bicategory B] {a b : B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) : η ≫ θ = η ≫ θ := by
  interchange_audit
  rfl

end LayerRegression

end CategoryTheory.Interchange.AuditTests
