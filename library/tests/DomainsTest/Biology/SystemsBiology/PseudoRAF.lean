/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.PseudoRAF
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for pseudo-RAF sets and the alternating maxRAF algorithm

Three catalytic reaction systems on three molecule types $0, 1, 2$ with food set $\{0\}$ and two
reactions:

* in `withRAF`, reaction $0$ turns $0$ into $1$ and is catalysed by $1$, and reaction $1$ turns
  $0$ and $1$ into $2$ and is catalysed by $2$; both reactions together form an RAF, which the
  alternating algorithm returns;
* in `withoutRAF`, reaction $0$ needs $0$ and $2$ to make $1$ instead; the closure of the food set
  is $\{0\}$, both reactions together form a pseudo-RAF that is not food-generated, the algorithm
  returns $\emptyset$, and by its correctness the system has no RAF;
* in `withPruning`, reaction $0$ turns $0$ into $1$ and is catalysed by $1$, and reaction $1$ turns
  $2$, which nothing produces, into $0$; iterating $p$ removes reaction $1$, and the algorithm
  returns the RAF $\{0\}$, a nonempty proper subset of the reactions.
-/

@[expose] public section

open Domains.Biology.SystemsBiology

namespace DomainsTest.Biology.SystemsBiology.PseudoRAF

/-- Food $\{0\}$; reaction $0$: $0 \to 1$, catalysed by $1$; reaction $1$: $0 + 1 \to 2$,
catalysed by $2$. -/
def withRAF : CatalyticReactionSystem (Fin 3) (Fin 2) where
  reactants := ![{0}, {0, 1}]
  products := ![{1}, {2}]
  catalysis := {(1, 0), (2, 1)}
  food := {0}

/-- Food $\{0\}$; reaction $0$: $0 + 2 \to 1$, catalysed by $1$; reaction $1$: $0 + 1 \to 2$,
catalysed by $2$. -/
def withoutRAF : CatalyticReactionSystem (Fin 3) (Fin 2) where
  reactants := ![{0, 2}, {0, 1}]
  products := ![{1}, {2}]
  catalysis := {(1, 0), (2, 1)}
  food := {0}

/-- Food $\{0\}$; reaction $0$: $0 \to 1$, catalysed by $1$; reaction $1$: $2 \to 0$, catalysed
by $0$. -/
def withPruning : CatalyticReactionSystem (Fin 3) (Fin 2) where
  reactants := ![{0}, {2}]
  products := ![{1}, {0}]
  catalysis := {(1, 0), (0, 1)}
  food := {0}

/-- Under both reactions of `withRAF` the food set generates every molecule type. -/
theorem withRAF_closure : withRAF.closure Finset.univ withRAF.food = Finset.univ := by
  decide +kernel

/-- Both reactions of `withRAF` form an RAF. -/
theorem withRAF_isRAF : withRAF.IsRAF Finset.univ := by decide +kernel

/-- The alternating algorithm returns both reactions of `withRAF`. -/
theorem withRAF_alternatingMaxRAF : withRAF.alternatingMaxRAF = Finset.univ := by decide +kernel

/-- Under both reactions of `withoutRAF` the closure of the food set is the food set. -/
theorem withoutRAF_closure : withoutRAF.closure Finset.univ withoutRAF.food = {0} := by
  decide +kernel

/-- Both reactions of `withoutRAF` form a pseudo-RAF. -/
theorem withoutRAF_isPseudoRAF : withoutRAF.IsPseudoRAF Finset.univ := by decide +kernel

/-- Both reactions of `withoutRAF` together are not food-generated, and their closure of the food
set is not the food set together with their products. -/
theorem withoutRAF_not_isFoodGenerated : ¬ withoutRAF.IsFoodGenerated Finset.univ ∧
    withoutRAF.closure Finset.univ withoutRAF.food ≠
      withoutRAF.food ∪ withoutRAF.productsOf Finset.univ := by
  decide +kernel

/-- The alternating algorithm returns $\emptyset$ on `withoutRAF`. -/
theorem withoutRAF_alternatingMaxRAF : withoutRAF.alternatingMaxRAF = ∅ := by decide +kernel

/-- By the correctness of the algorithm, `withoutRAF` has no RAF. -/
theorem withoutRAF_no_RAF : ¬ ∃ S, withoutRAF.IsRAF S := by
  intro h
  have hout := (withoutRAF.isRAF_alternatingMaxRAF h).1
  rw [withoutRAF_alternatingMaxRAF] at hout
  exact Finset.not_nonempty_empty hout

/-- In `withPruning`, iterating $p$ removes reaction $1$, whose reactant $2$ is neither food nor
produced. -/
theorem withPruning_fixP : withPruning.fixP Finset.univ = {0} := by decide +kernel

/-- The alternating algorithm returns $\{0\}$ on `withPruning`. -/
theorem withPruning_alternatingMaxRAF : withPruning.alternatingMaxRAF = {0} := by decide +kernel

/-- Reaction $0$ alone is an RAF of `withPruning`. -/
theorem withPruning_isRAF : withPruning.IsRAF {0} := by decide +kernel

end DomainsTest.Biology.SystemsBiology.PseudoRAF
