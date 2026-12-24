/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.RiceApplications
public import Mathlib.Computability.Reduce

/-!
# Many-one completeness of the emptiness index set

We use the standard numbering of partial recursive programs given by `Denumerable.ofNat Code`.
-/

public section

namespace Cslib.Decidability

open Nat.Partrec (Code)

/-- **The emptiness index set is $\Pi^0_1$-complete.** Let $E$ consist of the natural numbers
$e$ for which the program with index $e$ diverges on every natural number input. Then $E$ is
in $\Pi^0_1$, the class of sets defined by a universal number quantifier over a computable
predicate. For every $B \subseteq \mathbb{N}$ in this class there is a total computable function
$f : \mathbb{N} \to \mathbb{N}$ such that $x \in B$ if and only if $f(x) \in E$ for every $x$.

Source: [Arnold W. Miller, *Lecture Notes in Computability Theory*
(§40, Proposition 40.1)][miller2008computability] (not read; unverified). -/
theorem_wanted emptyCode_piOne_complete :
    IsPi 1 (EmptyCode ∘ Denumerable.ofNat Code) ∧
      ∀ B : ℕ → Prop, IsPi 1 B → ManyOneReducible B (EmptyCode ∘ Denumerable.ofNat Code)

end Cslib.Decidability
