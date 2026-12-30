/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.NFA
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Order

/-!
# Labelled affine vector addition systems with states

The finite control graph carries the updates. Its configuration graph can be infinite, so we use
Mathlib's `NFA` on the whole configuration space, not just on the control states. This gives
word-labelled runs (`NFA.Path`) and language acceptance without a separate recursion on words.

## References

* [A. Draghici, C. Haase and F. Manea, *Semënov arithmetic, affine VASS, and string constraints*
  (§2.4)][draghici2024semenov] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder in
abbrev LAVASS.Condition (d : ℕ) :=
  {φ : (Language.sum Language.presburger Language.order).Formula (Fin d) // φ.IsQF}

/-- A **labelled affine vector addition system with states** (LAVASS) has a finite alphabet
$\alpha$, a finite set $Q$ of control states and $d$ natural counters, possibly none. A transition
is a triple $(q,A,q')$ of two states and a set of letters. It reads any one letter of $A$ and
takes control from $q$ to $q'$. For each transition and counter there is one pair of integer
coefficients $(a,b)$: the new value must equal $ax+b$ for that counter's old value $x$. All
counters change simultaneously, so a negative result in any coordinate rules out the step.

A run starts in the initial state with all counters zero. Its word is accepted if it ends in a
final state and its last counter vector satisfies the given quantifier-free Presburger formula
in $(\mathbb{N},0,1,+,\le)$. The language consists of the words with such a run.

Source: [A. Draghici, C. Haase and F. Manea, *Semënov arithmetic, affine VASS, and string
constraints* (§2.4)][draghici2024semenov] (not read; unverified). -/
structure LAVASS (α Q : Type*) [Finite α] [Finite Q] (d : ℕ) where
  transitions : Finset (Q × Set α × Q)
  update : ↥transitions → Fin d → ℤ × ℤ
  initial : Q
  final : Set Q
  condition : LAVASS.Condition d

namespace LAVASS

variable {α Q : Type*} [Finite α] [Finite Q] {d : ℕ} (V : LAVASS α Q d)

-- Compare in ℤ: converting the right side to ℕ would turn a forbidden decrement into a reset.
def toNFA : NFA α (Q × (Fin d → ℕ)) where
  start := {(V.initial, 0)}
  step c x := {c' | ∃ t : ↥V.transitions,
    t.val.1 = c.1 ∧ x ∈ t.val.2.1 ∧ t.val.2.2 = c'.1 ∧
      ∀ i, (c'.2 i : ℤ) = (V.update t i).1 * c.2 i + (V.update t i).2}
  accept := letI := FirstOrder.Language.orderStructure ℕ
    {c | c.1 ∈ V.final ∧ V.condition.val.Realize c.2}

abbrev language : Language α := V.toNFA.accepts

def Nonempty : Prop := V.language ≠ 0

-- The supremum in ℕ also handles an empty transition table or zero counters.
def updateNorm : ℕ :=
  V.transitions.attach.sup fun t ↦ Finset.univ.sup fun i ↦
    (V.update t i).1.natAbs + (V.update t i).2.natAbs

-- Keep the logarithm base and the representation used to measure the formula explicit.
noncomputable def size {Γ : Type*} (base : ℝ) (code : Computability.Encoding (Condition d) Γ) : ℝ :=
  Nat.card Q + (V.transitions.card : ℝ) * (d + 1 : ℝ) * Real.logb base (V.updateNorm + 1 : ℝ) +
    (code.encode V.condition).length

end LAVASS

end Cslib.Automata
