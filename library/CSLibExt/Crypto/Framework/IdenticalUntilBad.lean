/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.LazySampling

/-!
# Stateful oracle handlers that are identical until bad

The handlers have the same state-first type `σ → X → PMF (Y × σ)` as the handlers
passed to `runState` for `OracleComp X Y α`. The set `Bad` may, for example, consist
of the states whose sticky Boolean bad flag is set.

`IdenticalUntilBad` compares one-step transition masses, not programs or entire runs.
In particular, two handlers can give different answers on a transition that enters
`Bad`, or on a transition that starts there. `identicalUntilBad_iff_support_subset`
expresses the absorption condition using the support of each handler's distribution.
`runCoinsStateful` runs an oracle program with private coins against such a handler.

## References

* Mihir Bellare and Phillip Rogaway, *The Security of Triple Encryption and a Framework
  for Code-Based Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004, pp. 409–426,
  Section 2 ("The fundamental lemma").
* Victor Shoup, *Sequences of Games: A Tool for Taming Complexity in Security Proofs*,
  IACR Cryptology ePrint Archive, Report 2004/332, Lemma 1.
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, Theorem 4.7.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.LazySampling

variable {σ X Y : Type*}

/-- **Stateful oracle handlers that are identical until bad.** For states `s` and `t`
outside `Bad`, every query `q` and answer `a` give equal masses at `(a, t)` in
`H₁ s q` and `H₂ s q`. For `s ∈ Bad` and `t ∉ Bad`, each handler gives mass zero at
`(a, t)` for every `q` and `a`. There is no pointwise agreement condition on outcomes
with `t ∈ Bad`. The state, query and answer types need not be finite, and `Bad` is any set
of states. This is a semantic, one-step version of the code-based condition in Bellare
and Rogaway, Section 2 ("The fundamental lemma", p. 412). -/
def IdenticalUntilBad (Bad : Set σ) (H₁ H₂ : σ → X → PMF (Y × σ)) : Prop :=
  (∀ s ∉ Bad, ∀ q a t, t ∉ Bad → H₁ s q (a, t) = H₂ s q (a, t)) ∧
    ∀ s ∈ Bad, ∀ q,
      (∀ a t, t ∉ Bad → H₁ s q (a, t) = 0) ∧ (∀ a t, t ∉ Bad → H₂ s q (a, t) = 0)

/-- **Support criterion for being identical until bad.** Two handlers are identical
until bad exactly when all good-to-good transition masses agree and, at every bad
state and query, the support of each handler contains only outcomes with a bad next
state. -/
theorem identicalUntilBad_iff_support_subset {Bad : Set σ} {H₁ H₂ : σ → X → PMF (Y × σ)} :
    IdenticalUntilBad Bad H₁ H₂ ↔
      (∀ s ∉ Bad, ∀ q a t, t ∉ Bad → H₁ s q (a, t) = H₂ s q (a, t)) ∧
        ∀ s ∈ Bad, ∀ q,
          (H₁ s q).support ⊆ Prod.snd ⁻¹' Bad ∧ (H₂ s q).support ⊆ Prod.snd ⁻¹' Bad := by
  have absorbs (p : PMF (Y × σ)) :
      (∀ a t, t ∉ Bad → p (a, t) = 0) ↔ p.support ⊆ Prod.snd ⁻¹' Bad := by
    constructor
    · intro h x hx
      by_contra ht
      exact (PMF.apply_eq_zero_iff p x).mp (h x.1 x.2 ht) hx
    · intro h a t ht
      exact (PMF.apply_eq_zero_iff p (a, t)).mpr fun hp => ht (h hp)
  simp_rw [IdenticalUntilBad, absorbs]

end Cslib.Crypto.Framework.LazySampling

namespace Cslib.Crypto.Framework

/-- **Running an oracle program with private coins against a stateful handler.**
Run an oracle program with private coins against a stateful handler from `σ0`:
sample `r` from `coins`, then run `A r` with `LazySampling.runState`. -/
noncomputable def runCoinsStateful {σ X Y α R : Type*} (H : σ → X → PMF (Y × σ))
    (coins : PMF R) (A : R → OracleComp X Y α) (σ0 : σ) : PMF (α × σ) :=
  coins.bind fun r => LazySampling.runState H (A r) σ0

end Cslib.Crypto.Framework
