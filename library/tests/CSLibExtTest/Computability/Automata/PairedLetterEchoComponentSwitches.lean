/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PairedLetterEchoComponentSwitches
public meta import CSLibExt.Computability.Automata.PairedLetterEchoComponentSwitches

import Mathlib.Tactic
open EchoSwitch
private def t (_ : Fin 3) (b : Bool) : Fin 3 := if b then 2 else 1
private def parentOnly (i : Fin 3) := decide (i=0)
private def oneChild (i : Fin 3) := decide (i=1)
example : camera (turn t parentOnly) = camera t := by decide
example : turn t parentOnly 0 false ≠ t 0 false := by decide
example : camera (turn t oneChild) 0 ≠ camera t 0 := by decide
