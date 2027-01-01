/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.LowEventKnowledge

/-!
# Noninterference is constancy of attacker knowledge

`Cslib.Security.InformationFlow.LowEventKnowledge.noninterference_iff_knowledge_constant` states
that a command of the language with low events is noninterferent exactly when observing any of
its terminating low-event sequences leaves the attacker's termination-insensitive knowledge equal
to the initial knowledge.
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.LowEventKnowledge

/-- **Noninterference is constancy of attacker knowledge.** Let $\Gamma$ assign the level low
(`false`) or high (`true`) to each variable and let $c$ be a command of the language with low
events. Say that $c$ satisfies noninterference when, for all memories $M_1, M_2$ that agree on the
low variables, every terminating run of $c$ from $M_1$ and every terminating run of $c$ from $M_2$
produce the same sequence of low events. Then $c$ satisfies noninterference if and only if, for
every initial low projection $M^0_L$ and every low-event sequence $\vec\ell$ produced by a
terminating run of $c$ from a memory with low projection $M^0_L$, the termination-insensitive
knowledge $k_\downarrow(c, M^0_L, \vec\ell)$ equals the initial knowledge $k(c, M^0_L)$: observing a
run never refines the attacker's initial knowledge.

The low projection $M^0_L$ is represented by any memory with that low projection, as in
`attackerKnowledge`.

Source: A. Askarov and A. Sabelfeld, *Gradual release: unifying declassification, encryption and
key release policies*, IEEE Symposium on Security and Privacy (2007), §2, Definition 1 and
Proposition 2 (not read; unverified). -/
public theorem_wanted noninterference_iff_knowledge_constant (Γ : Nat → Bool) (c : Command) :
    (∀ (M₁ M₂ M₁' M₂' : Memory) (ℓ₁ ℓ₂ : List (LowEvent Γ)), LowEquiv Γ false M₁ M₂ →
      Emits Γ (.running M₁ c) ℓ₁ (.terminated M₁') →
      Emits Γ (.running M₂ c) ℓ₂ (.terminated M₂') → ℓ₁ = ℓ₂) ↔
    ∀ (low₀ : Memory), ∀ ℓ ∈ (attackerKnowledge Γ).language c low₀,
      (attackerKnowledge Γ).terminationInsensitive c low₀ ℓ = (attackerKnowledge Γ).initial c low₀

end Cslib.Security.InformationFlow.LowEventKnowledge
