/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Valuation bridge for ramified DVR extensions

Exact valuation plumbing for the corrected ATLAS N261 Stage A bound.
The eventual different-exponent theorem (`e - 1 ≤ d ≤ e - 1 + v(e)` plus
tame equality) needs `emultiplicity` rather than Nat `multiplicity`,
because the correction term is infinite when `(e : B) = 0`. This file
supplies only that plumbing: the identification of ideal-theoretic
`emultiplicity` at the maximal ideal with `addVal` on a DVR, the
scaling of `addVal` along a torsion-free local DVR extension by the
current unprimed ramification index, and the residue-characteristic
criterion for `n : R` to be a unit. No different-exponent bound is
stated here.
-/

@[expose] public section

namespace IsDiscreteValuationRing

/-- **Multiplicity of the maximal ideal equals the additive valuation.** Let $R$ be a discrete
valuation ring with maximal ideal $\mathfrak{m}$ and normalized additive valuation
$v \colon R \to \mathbb{N} \cup \{\infty\}$. For every $x \in R$, the multiplicity of
$\mathfrak{m}$ in the principal ideal $(x)$, that is, the supremum in $\mathbb{N} \cup \{\infty\}$
of the $n \in \mathbb{N}$ such that $\mathfrak{m}^n$ divides $(x)$ as ideals, equals $v(x)$. -/
theorem emultiplicity_maximalIdeal_span_eq_addVal
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (x : R) :
    emultiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {x}) = addVal R x := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.emultiplicity_span_eq_emultiplicity, addVal,
    multiplicity_addValuation_apply]
  exact emultiplicity_eq_of_associated_left
    (associated_of_irreducible R
      (Classical.choose_spec (exists_prime R)).irreducible hϖ)

end IsDiscreteValuationRing

/-- **Additive valuations scale by the ramification index.** Let $A$ and $B$ be discrete
valuation rings, and let $B$ be an $A$-algebra that is torsion-free as an $A$-module and whose
structure map $\varphi \colon A \to B$ is a local homomorphism. Let $v_A$ and $v_B$ be the
normalized additive valuations of $A$ and $B$, with values in $\mathbb{N} \cup \{\infty\}$, and
let $e$ be the ramification index of the maximal ideal of $B$ over $A$. Then
$v_B(\varphi(x)) = e \cdot v_A(x)$ for every $x \in A$. -/
theorem IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [IsLocalHom (algebraMap A B)] (x : A) :
    addVal B (algebraMap A B x) =
      ((IsLocalRing.maximalIdeal B).ramificationIdx A : ℕ∞) * addVal A x := by
  have hp_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hq_bot : IsLocalRing.maximalIdeal B ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hAprime : (IsLocalRing.maximalIdeal A).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  have hBprime : (IsLocalRing.maximalIdeal B).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal B).isPrime
  have hp_irr : Irreducible (IsLocalRing.maximalIdeal A) :=
    (Ideal.prime_of_isPrime hp_bot hAprime).irreducible
  have hw_irr : Irreducible (IsLocalRing.maximalIdeal B) :=
    (Ideal.prime_of_isPrime hq_bot hBprime).irreducible
  let p := IsLocalRing.maximalIdeal A
  let q := IsLocalRing.maximalIdeal B
  have hp_map : p.map (algebraMap A B) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hp_bot
  have hq_dvd : q ∣ p.map (algebraMap A B) :=
    Ideal.dvd_iff_le.mpr <| Ideal.map_le_iff_le_comap.mpr (q.over_def p).le
  have he : q.ramificationIdx A ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q hp_map]
    exact Nat.ne_of_gt
      ((dvd_iff_multiplicity_pos
        (FiniteMultiplicity.of_prime_left hw_irr.prime hp_map)).mpr hq_dvd)
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero]
    exact (ENat.mul_top (by exact_mod_cast he)).symm
  · have hspan : Ideal.span {x} ≠ ⊥ :=
      fun h => hx (Ideal.span_singleton_eq_bot.mp h)
    rw [← IsDiscreteValuationRing.emultiplicity_maximalIdeal_span_eq_addVal,
      ← IsDiscreteValuationRing.emultiplicity_maximalIdeal_span_eq_addVal,
      ← Set.image_singleton, ← Ideal.map_span]
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx' p q hp_map]
    exact Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
      hspan hp_irr hw_irr hq_bot

/-- **Natural numbers that are units in a local ring.** Let $R$ be a commutative local ring and
let $p$ be the characteristic of its residue field. For every natural number $n$, the image of
$n$ in $R$ is a unit if and only if $p$ does not divide $n$. -/
theorem IsLocalRing.isUnit_natCast_iff_ringChar_not_dvd
    {R : Type*} [CommRing R] [IsLocalRing R] (n : ℕ) :
    IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq, ringChar.spec]
