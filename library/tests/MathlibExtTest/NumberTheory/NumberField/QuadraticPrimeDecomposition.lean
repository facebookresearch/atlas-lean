/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticPrimeDecomposition
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

@[expose] public section

set_option autoImplicit false

/-! Tests for `MathlibExt.NumberTheory.NumberField.QuadraticPrimeDecomposition`. -/

namespace NumberField.QuadraticPrimeDecompositionTest

open NumberField

#check @discr_eq_of_adjoin_eq_top
#check @quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top
#check @quadraticPrimeDecomposition_ramified
#check @quadraticPrimeDecomposition_split
#check @quadraticPrimeDecomposition_inert

section Generic

variable {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
  {ω : integralClosure ℤ K} (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ}
  (hroot : ω ^ 2 + b • ω + c • 1 = 0)
include hK hω hroot

example : NumberField.discr K = b ^ 2 - 4 * c :=
  discr_eq_of_adjoin_eq_top hK hω hroot

example {p : ℕ} (hp : p.Prime) :
    quadraticSplittingSign K p = MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p :=
  quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp

/-- The splitting sign is the Kronecker symbol of the discriminant of `K`. -/
example {p : ℕ} (hp : p.Prime) :
    quadraticSplittingSign K p = MetaMathlibExt.kroneckerSym (NumberField.discr K) p := by
  rw [discr_eq_of_adjoin_eq_top hK hω hroot]
  exact quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp

example {p : ℕ} (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p = -1) :
    (Ideal.span {(p : integralClosure ℤ K)}).IsPrime :=
  (quadraticPrimeDecomposition_inert hK hω hroot hp h).1

end Generic

section Gaussian

/-! The concrete field `ℚ(i) = ℚ(ζ₄)`, with `𝒪 = ℤ[ζ₄]` and `ζ₄² + 1 = 0`. -/

/-- The fourth cyclotomic field over `ℚ`. -/
abbrev K4 := CyclotomicField 4 ℚ

noncomputable instance : IsCyclotomicExtension {4} ℚ K4 :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

theorem finrank_K4 : Module.finrank ℚ K4 = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) K4
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
  decide

theorem zeta_sq_add_one (ζ : K4) (h : IsPrimitiveRoot ζ 4) : ζ ^ 2 + 1 = 0 := by
  have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    linear_combination h.pow_eq_one
  have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  rcases mul_eq_zero.mp h4 with h' | h'
  · exact absurd (sub_eq_zero.mp h') h2
  · exact h'

theorem root_K4 : (IsCyclotomicExtension.zeta_spec 4 ℚ K4).toInteger ^ 2 +
    (0 : ℤ) • (IsCyclotomicExtension.zeta_spec 4 ℚ K4).toInteger + (1 : ℤ) • (1 : 𝓞 K4) = 0 := by
  apply RingOfIntegers.coe_injective
  simp
  exact zeta_sq_add_one _ (IsCyclotomicExtension.zeta_spec 4 ℚ K4)

theorem adjoin_K4 :
    Algebra.adjoin ℤ {(IsCyclotomicExtension.zeta_spec 4 ℚ K4).toInteger} = ⊤ :=
  IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (IsCyclotomicExtension.zeta_spec 4 ℚ K4)

/-- The discriminant of `ℚ(i)` is `-4`. -/
example : NumberField.discr K4 = -4 := by
  rw [discr_eq_of_adjoin_eq_top finrank_K4 adjoin_K4 root_K4]
  norm_num

/-- `2` ramifies in `ℚ(i)`: `2𝒪 = 𝔭²` with `N(𝔭) = 2` (the statement is inferred). -/
example :=
  quadraticPrimeDecomposition_ramified finrank_K4 adjoin_K4 root_K4 Nat.prime_two
    (by rw [MetaMathlibExt.kroneckerSym_two]; decide)

/-- `𝒪 = integralClosure ℤ K4` is a Dedekind domain, as `𝓞 K4` is. -/
local instance : IsDedekindDomain (integralClosure ℤ K4) :=
  inferInstanceAs (IsDedekindDomain (𝓞 K4))

/-- `5` splits in `ℚ(i)`: `5𝒪 = 𝔭𝔮` with `𝔭 ≠ 𝔮`, both of norm `5`, and `𝔮` the conjugate of
`𝔭` under the nontrivial automorphism. -/
example : ∃ P Q : Ideal (integralClosure ℤ K4), P ≠ Q ∧
    Ideal.span {((5 : ℕ) : integralClosure ℤ K4)} = P * Q ∧
    Ideal.absNorm P = 5 ∧ Ideal.absNorm Q = 5 ∧
    ∀ σ : K4 ≃ₐ[ℚ] K4, σ ≠ 1 → Q = P.map (galRestrict ℤ ℚ K4 (integralClosure ℤ K4) σ) := by
  have h5 : MetaMathlibExt.kroneckerSym ((0 : ℤ) ^ 2 - 4 * 1) 5 = 1 := by
    rw [MetaMathlibExt.kroneckerSym_prime _ _ Nat.prime_five]
    decide
  obtain ⟨P, Q, hPQ, -, -, hspan, hP, hQ, hσ⟩ :=
    quadraticPrimeDecomposition_split finrank_K4 adjoin_K4 root_K4 Nat.prime_five h5
  exact ⟨P, Q, hPQ, hspan, hP, hQ, hσ⟩

end Gaussian

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {θ : integralClosure ℤ K} (hθ : θ ^ 2 = 5) :
    differentIdeal ℤ (integralClosure ℤ K) = Ideal.span {θ} := by
  simpa using NumberField.differentIdeal_quadratic hK (d := 5)
    (Int.squarefree_natAbs.mp Nat.prime_five.squarefree) (by decide) (θ := θ) (by simpa using hθ)

end NumberField.QuadraticPrimeDecompositionTest

end
