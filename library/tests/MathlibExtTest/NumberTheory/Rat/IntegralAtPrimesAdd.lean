/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.IntegralAtPrimesAdd

/-!
# Tests for sums of rings of rationals integral at sets of primes
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace IntegralAtPrimesAddTest

/-- $1/6 \in \mathbb{Z}_{(2)} + \mathbb{Z}_{(3)}$, as $\{2\} \cap \{3\} = \emptyset$. -/
example : (1 / 6 : ℚ) ∈ Rat.integralAtPrimes {⟨2, Nat.prime_two⟩} +
    Rat.integralAtPrimes {⟨3, Nat.prime_three⟩} := by
  rw [Rat.integralAtPrimes_add_integralAtPrimes]
  intro ℓ hℓ
  exact absurd (congrArg Subtype.val (hℓ.1.symm.trans hℓ.2)) (by decide)

/-- No finiteness is needed: $\mathbb{Z}_{(\ell)}$ for all $\ell$ plus
$\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ is
$\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$. -/
example (Δ : Set Nat.Primes) :
    Rat.integralAtPrimes Set.univ + Rat.integralAtPrimes Δ = Rat.integralAtPrimes Δ := by
  rw [Rat.integralAtPrimes_add_integralAtPrimes, Set.univ_inter]

#check @Rat.integralAtPrimes_add_integralAtPrimes

end IntegralAtPrimesAddTest
