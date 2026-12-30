/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Algebra.DeepPowerSumCongruences
public import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasse
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerSpan
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdealPow
public import MathlibExt.Algebra.DeepPowerSumCongruences.ElemSymmOfPowerSum
public import MathlibExt.Algebra.DeepPowerSumCongruences.Moebius
public import MathlibExt.Algebra.DeepPowerSumCongruences.PadicInt
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClassDisjointProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionIntegrality
public import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PolyPowerSumCongruence
public import MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp

/-!
# Elementary symmetric functions and deep power-sum congruences

Statements from Samuele Anni, Alexandru Ghitza and Anna Medvedovsky, *Elementary Symmetric
Functions and Deep Power-Sum Congruences*, INTEGERS 24 (2024), Article A46 (arXiv `2207.07108`,
TeX source read).

Conventions. A torsion-free `ℤ_(p)`-algebra `A` is a commutative ring with `IsAddTorsionFree A` in
which every natural number prime to `p` is a unit. An ideal `𝔞` is a *divided-power ideal* when
`a ^ k / k! ∈ 𝔞` for every `a ∈ 𝔞` and `k ≥ 1`; stated division-free as `IsDividedPowerIdeal`.
"`x ≡ y mod n𝔞`" is `∃ c ∈ 𝔞, x - y = n * c`. For a monic `P ∈ A[X]`, `polyElemSymm P n` is the
paper's `e_n(P)` and `polyPowerSum P n` its `p_n(P)`, defined through Newton's identities with
`p_0(P) = deg P`, as in the paper's Notation of Section 3.2. Symmetric functions are taken in
finitely many variables (`MvPolynomial σ ℚ`, `σ` finite), which loses nothing for identities
between them.

Proposition 3, `pow_mem_prime_pow_padicValNat_factorial_iff`, Kummer's theorem for multinomial
coefficients, `padicValNat_multinomial_eq_sum_carries`, and Corollary 24,
`padicValNat_sum_le_add_padicValNat_multinomial`, are proved in
`MathlibExt.Algebra.DeepPowerSumCongruences`.

`MathlibExt.Algebra.DeepPowerSumCongruences.ElemSymmOfPowerSum` defines `polyElemSymm` and
`polyPowerSum` and proves `polyElemSymm_sub_mem_of_polyPowerSum_sub_mem`. The converse,
`polyPowerSum_sub_mem_of_polyElemSymm_sub_mem`, is proved in
`MathlibExt.Algebra.DeepPowerSumCongruences.PolyPowerSumCongruence`.

The $p$-splitting relation `IsPSplitting`, the $p$-equivalence classes `pEquivClass` and their class
sums `pEquivClassSum` used below are defined in
`MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass`, which also proves that the signs in a
class sum are constant for odd $p$ (`pEquivClassSum_eq_neg_one_pow_smul`).
-/

open Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **The zero ideal is a divided-power ideal.** In every commutative ring, the zero ideal is a
divided-power ideal.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the definition). -/
theorem isDividedPowerIdeal_bot {A : Type*} [CommRing A] : IsDividedPowerIdeal (⊥ : Ideal A) := by
  intro a ha k hk
  rw [Ideal.mem_bot] at ha
  refine ⟨0, Ideal.zero_mem _, ?_⟩
  rw [ha, zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero]

/-- **Ideals with divided powers are divided-power ideals.** Let $I$ be an ideal of a commutative
ring $A$. If $I$ carries a divided-power structure $(\gamma_k)_{k \ge 0}$ in the usual sense, then
$I$ is a divided-power ideal: for every $a \in I$ and every $k \ge 1$ there is $c \in I$ with
$a^k = k!\, c$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the maps `γ_k(a) = a ^ k / k!`). -/
theorem DividedPowers.isDividedPowerIdeal {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) : IsDividedPowerIdeal I := by
  intro a ha k hk
  exact ⟨hI.dpow k a, hI.dpow_mem (Nat.one_le_iff_ne_zero.mp hk) ha,
    (hI.factorial_mul_dpow_eq_pow ha).symm⟩

/-- **Elementary symmetric functions vanish above the degree.** Let $P$ be a polynomial of degree
$d$ over a commutative ring, with $d = 0$ for $P = 0$. Then $e_n(P) = 0$ for every $n > d$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_of_natDegree_lt {A : Type*} [CommRing A] {P : A[X]} {n : ℕ}
    (h : P.natDegree < n) : polyElemSymm P n = 0 := by
  simp [polyElemSymm, Nat.not_le.mpr h]

/-- **The zeroth power sum of a polynomial is its degree.** For every polynomial $P$ over a
commutative ring $A$, the power sum $p_0(P)$ equals the degree of $P$ as a natural number
(taken to be $0$ for $P = 0$), viewed as an element of $A$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyPowerSum_zero {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 0 = P.natDegree :=
  rfl

/-- **The first power sum is the first elementary symmetric function.** For every polynomial $P$
over a commutative ring, $p_1(P) = e_1(P)$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_one {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 1 = polyElemSymm P 1 := by
  rw [polyPowerSum_succ]
  simp

/-- **The Artin–Hasse exponential has $p$-integral coefficients.** Let $p$ be a prime and let
$F(z) = \exp\big(\sum_{j \ge 0} z^{p^j} / p^j\big) \in \mathbb{Q}[[z]]$ be the Artin–Hasse
exponential. For every $n \ge 0$, the coefficient of $z^n$ in $F$, written in lowest terms, has a
denominator not divisible by $p$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Corollary 29 (`integers-2024-A46-cor-29`). -/
public theorem_wanted artinHasse_coeff_den_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (PowerSeries.coeff n (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ)).den

end

end MetaMathlibExt
