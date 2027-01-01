/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.RetractionSquareRootFiberCensus
public meta import CSLibExt.Computability.Automata.RetractionSquareRootFiberCensus

open RootFiber Finset
-- Three named nonroots, exactly one direct mover, both other arrows forced to it.
example : ((univ : Finset (Fin 3 → Option (Fin 3))).filter (fun f =>
    (univ.filter (fun i => f i=none)).card=1 ∧ ∀ i j,f i=some j → f j=none)).card=3 := by decide

-- With two needy sectors and only one donor, no root involution can supply both.
example : ¬∃ p : Fin 3 → Fin 3,(∀ i,p (p i)=i) ∧ (∀ i,i ≠ 2 → p i=2) := by decide
