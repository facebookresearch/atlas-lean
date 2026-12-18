/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.Computability.DFA
public import Batteries.Util.ProofWanted

/-!
# Černý’s reset-word bound

Szykuła, arXiv:2608.24245v1, pp. 1–2, considers deterministic finite complete
semiautomata and asks for a reset word of length at most (n−1)². Both the state
type and alphabet are finite here. A DFA has a total transition function and a
start state, excluding an empty state type. Its accepting states do not enter
the statement. A single state admits the empty reset word at bound zero, even
with an empty alphabet. The retrieved survey describes the bound as conjectural.

References and upstream attribution:

* problem_source: Ján Černý, Poznámka k homogénnym experimentom s konečnými automatmi,
  Matematicko-fyzikálny časopis 14 (1964), 208–216
  https://dml.cz/bitstream/handle/10338.dmlcz/126647/MathSlov_14-1964-3_2.pdf
* result_reference: Marek Szykuła, Synchronizing Automata: Open Problems, Electronic
  Proceedings in Theoretical Computer Science 451 (2026), 33–47
  https://doi.org/10.4204/EPTCS.451.3
* https://github.com/google-deepmind/formal-conjectures/blob/0700f35f4681a07e6301c0c1fb55bb3d8311f232/FormalConjectures/Wikipedia/CernyConjecture.lean
* https://github.com/google-deepmind/formal-conjectures/blob/0700f35f4681a07e6301c0c1fb55bb3d8311f232/FormalConjecturesForMathlib/Computability/DFA.lean
* https://github.com/google-deepmind/formal-conjectures/pull/3906
* https://arxiv.org/abs/2608.24245v1
-/

@[expose] public section

namespace MathlibExt.Combinatorics.CernyResetWordBoundWanted

/-- A word maps every state of the automaton to one common state. -/
def IsSynchronizingWord {alpha sigma : Type*} (M : DFA alpha sigma) (w : List alpha) : Prop :=
  ∃ p : sigma, ∀ q : sigma, M.evalFrom q w = p

/-- The automaton admits a synchronizing word. -/
def IsSynchronizing {alpha sigma : Type*} (M : DFA alpha sigma) : Prop :=
  ∃ w : List alpha, IsSynchronizingWord M w

/-- The Černý conjecture: for finite types of letters and states, every synchronizing DFA with n
states has a reset word of length at most (n − 1)². -/
def conjecture : Prop :=
  ∀ {alpha sigma : Type*} [Fintype alpha] [Fintype sigma] (M : DFA alpha sigma),
    IsSynchronizing M →
      ∃ w : List alpha,
        IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card sigma - 1) ^ 2

/-- The Černý conjecture: for finite types of letters and states, every synchronizing DFA with n
states has a reset word of length at most (n − 1)².

Moved from `OpenConjectures/Combinatorics/CernyResetWordBound`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.CernyResetWordBoundWanted
