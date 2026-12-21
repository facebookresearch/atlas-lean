/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.Order

/-!
# The optimal abstraction is the most precise sound one

For two Galois connections between complete lattices and a monotone semantic function, the
statement that the optimal abstraction, obtained by concretizing, applying the semantic function
and abstracting, is a sound abstraction that lies below every sound abstraction.

## References

* A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University,
  version of October 15, 2026, Section 12.4.
-/

@[expose] public section

namespace Cslib.AbstractInterpretation.OptimalAbstractionWanted

/-- **The optimal abstraction is the most precise sound one.** Let $\alpha, \gamma$ between
$L_1$ and $L_2$ and $\alpha', \gamma'$ between $L_1'$ and $L_2'$ be Galois connections between
complete lattices, and let $c : L_1 \to L_1'$ be monotone. Then the optimal abstraction
$a^\sharp = \alpha' \circ c \circ \gamma$ of $c$ is a sound abstraction of $c$, that is,
$\alpha'(c(x)) \sqsubseteq a^\sharp(\alpha(x))$ for every $x \in L_1$, and every monotone
$a : L_2 \to L_2'$ that is a sound abstraction of $c$, that is,
$\alpha'(c(x)) \sqsubseteq a(\alpha(x))$ for every $x \in L_1$, satisfies
$a^\sharp(y) \sqsubseteq a(y)$ for every $y \in L_2$.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus
University, version of October 15, 2026, Section 12.4: for one Galois connection and functions
$c_f : L_1 \to L_1$ and $a_f : L_2 \to L_2$, the proof that $\alpha \circ c_f \circ \gamma$ lies
below every monotone sound abstraction of $c_f$, and the definition of the optimal abstraction
$\alpha' \circ c_g \circ \gamma$ for two Galois connections. The source does not prove that the
optimal abstraction is sound, nor the minimality for two Galois connections. -/
public theorem_wanted optimalAbstraction_sound_and_le {L₁ L₂ L₁' L₂' : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₁'] [CompleteLattice L₂']
    (α : L₁ →o L₂) (γ : L₂ →o L₁) (α' : L₁' →o L₂') (γ' : L₂' →o L₁')
    (hαγ : GaloisConnection α γ) (hαγ' : GaloisConnection α' γ') (c : L₁ →o L₁') :
    (∀ x : L₁, α' (c x) ≤ α' (c (γ (α x)))) ∧
      ∀ a : L₂ →o L₂', (∀ x : L₁, α' (c x) ≤ a (α x)) → ∀ y : L₂, α' (c (γ y)) ≤ a y

end Cslib.AbstractInterpretation.OptimalAbstractionWanted
