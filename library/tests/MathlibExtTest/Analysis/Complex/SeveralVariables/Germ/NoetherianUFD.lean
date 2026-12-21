/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.NoetherianUFD

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

/-! Every ideal of `𝒪ₙ` is finitely generated, and `𝒪ₙ` is a unique factorization domain: its
irreducible elements are prime. -/

example (n : ℕ) (I : Ideal (holomorphicGerms n)) : I.FG :=
  IsNoetherian.noetherian I

example (n : ℕ) {f : holomorphicGerms n} (hf : Irreducible f) : Prime f :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 hf

/-! Every nonzero germ is, up to a unit, a product of primes. -/
example (n : ℕ) {f : holomorphicGerms n} (hf : f ≠ 0) :
    ∃ s : Multiset (holomorphicGerms n), (∀ g ∈ s, Prime g) ∧ Associated s.prod f :=
  UniqueFactorizationMonoid.exists_prime_factors f hf

/-! At the single point of `ℂ⁰`, germs are numbers. -/

example (g : holomorphicGerms 0) : ringEquivComplex g = evalAtZero g :=
  rfl

/-! `z₁²` divides `Q(z₁)` in `𝒪ₙ₊₁` exactly when `X²` divides `Q` in `𝒪ₙ[X]`. -/

example (n : ℕ) (Q : Polynomial (holomorphicGerms n)) :
    z1 ^ 2 ∣ polyEmbed Q ↔ Polynomial.X ^ 2 ∣ Q := by
  have hP : IsWeierstrassPolynomial (Polynomial.X ^ 2 : Polynomial (holomorphicGerms n)) 2 :=
    isWeierstrassPolynomial_iff.2 ⟨Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2,
      fun j hj => by rw [Polynomial.coeff_X_pow, ite_eq_right hj.ne, map_zero]⟩
  rw [← polyEmbed_dvd_polyEmbed_iff hP, map_pow, polyEmbed_X]

end MathlibExtTest.SeveralComplexVariables
