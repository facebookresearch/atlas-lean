/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinary

import MathlibExt.Combinatorics.PolynomialFreimanRuzsaExponentNine

/-!
# The least binary coset-cover exponent

The set of admissible asymptotic coset-cover exponents over the two-element field has a least
element, the Marton coset-cover exponent.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

/-- **The set of admissible coset-cover exponents.** This is the set of all real numbers $C$
that are admissible asymptotic coset-cover exponents: for every real $\varepsilon > 0$ there is a
real $K_0 \ge 1$ such that for every real $K \ge K_0$, every $n \in \mathbb{N}$ and every
nonempty finite set $A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there are an
$\mathbb{F}_2$-linear subspace $H$ of $\mathbb{F}_2^n$ with $|H| \le |A|$ and a finite set
$F \subseteq \mathbb{F}_2^n$ with $|F| \le K^{C + \varepsilon}$ and $A \subseteq F + H$.

Source: Optimization Problems constant 18a. -/
def asymptoticCosetCoverExponents : Set ℝ :=
  {C | IsAsymptoticCosetCoverExponent C}

/-- **The Marton coset-cover exponent.** Call a real number $C$ an admissible asymptotic
coset-cover exponent if for every $\varepsilon > 0$ there is $K_0 \ge 1$ such that for every real
$K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set $A \subseteq \mathbb{F}_2^n$
with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$ with $|H| \le |A|$ such that
$A$ is covered by at most $K^{C + \varepsilon}$ translates of $H$. The Marton coset-cover exponent
is the infimum in $\mathbb{R}$ of the set of admissible exponents, with the convention that this
infimum is $0$ when the set is empty or unbounded below.

Source: Optimization Problems constant 18a. -/
noncomputable def martonPFRCoverExponent : ℝ :=
  sInf asymptoticCosetCoverExponents

/-- **Statement that the Marton coset-cover exponent is attained.** The proposition that the
Marton coset-cover exponent $C^*$, the infimum of the admissible asymptotic coset-cover exponents,
is the least admissible exponent: $C^*$ is itself an admissible asymptotic coset-cover exponent,
and $C^* \le C$ for every admissible asymptotic coset-cover exponent $C$.

Source: Optimization Problems constant 18a. -/
def leastCoverExponentClaim : Prop :=
  IsLeast asymptoticCosetCoverExponents martonPFRCoverExponent

/-- **Statement that an admissible coset-cover exponent exists.** The proposition that some
real number $C$ is an admissible asymptotic coset-cover exponent: for every $\varepsilon > 0$
there is $K_0 \ge 1$ such that for every real $K \ge K_0$, every $n \in \mathbb{N}$ and every
nonempty finite set $A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$
of $\mathbb{F}_2^n$ with $|H| \le |A|$ such that $A$ is covered by at most $K^{C + \varepsilon}$
translates of $H$.

This is an asymptotic form of Marton's conjecture over $\mathbb{F}_2^n$, which was proved by
Gowers, Green, Manners and Tao.

Source: Optimization Problems constant 18a and GGMT, arXiv:2311.05762. -/
def martonPFRFinitenessTheorem : Prop :=
  asymptoticCosetCoverExponents.Nonempty

/-- **The least coset-cover exponent is attained.** The set of admissible asymptotic coset-cover
exponents has a least element, namely its infimum $C^*$ (the Marton cover exponent): $C^*$ is
itself admissible, and $C^* \le C$ for every admissible asymptotic coset-cover exponent $C$.

Source: Optimization Problems constant 18a. -/
public theorem leastCoverExponentClaim_holds : leastCoverExponentClaim := by
  refine ⟨fun ε hε => ?_, fun C hC => csInf_le ⟨1, basisVectorsLowerBound1_holds⟩ hC⟩
  -- Some admissible exponent `C` lies within `ε / 2` of the infimum.
  obtain ⟨C, hC, hlt⟩ : ∃ C ∈ asymptoticCosetCoverExponents, C < martonPFRCoverExponent + ε / 2 :=
    exists_lt_of_csInf_lt ⟨9, liao2024UpperBound9_holds⟩ (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨K₀, hK₀, hcover⟩ := hC (ε / 2) (half_pos hε)
  refine ⟨K₀, hK₀, fun K hK n A hA hdoubling => ?_⟩
  obtain ⟨H, hH, hAH⟩ := hcover K hK n A hA hdoubling
  exact ⟨H, hH, hAH.mono (Real.rpow_le_rpow_of_exponent_le (hK₀.trans hK) (by linarith))⟩

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
