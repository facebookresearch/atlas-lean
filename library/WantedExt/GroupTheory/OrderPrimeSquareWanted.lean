/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Groups of prime-square order
-/

namespace WantedExt.GroupTheory.OrderPrimeSquare

/-- For $n > 0$, write $C_n$ for the cyclic group of order $n$, modelled by the additive group
of $\mathbb Z/n\mathbb Z$ in multiplicative notation. The classification attributed to Conrad
states that for every prime $p$, every group $G$ of order $p^2$ is either isomorphic to the
direct product $C_p \times C_p$ or cyclic (isomorphic to $C_{p^2}$).

Source: [Keith Conrad, *Conjugation in a group*
(Corollary 6.11, p. 14) (not read; unverified)][conradConjugation]. -/
public theorem_wanted classification_of_card_eq_prime_sq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    let C := Multiplicative (ZMod p)
    letI : Mul (C × C) := Prod.instGroup.toMul
    Nonempty (G ≃* (C × C)) ∨ IsCyclic G

end WantedExt.GroupTheory.OrderPrimeSquare
