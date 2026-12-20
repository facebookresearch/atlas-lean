/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.SInteger

/-! # Distinguishing rings of S-integers by a single pole -/

namespace MetaMathlibExt
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

private lemma onePole {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : HeightOneSpectrum R) :
    ∃ x : K, 1 < p.valuation K x ∧ ∀ q ≠ p, (q : HeightOneSpectrum R).valuation K x ≤ 1 := by
  let P : FractionalIdeal R⁰ K := p.asIdeal
  have nP : P ≠ 0 := coeIdeal_ne_zero.mpr p.ne_bot
  have lt : P < 1 := lt_of_le_of_ne coeIdeal_le_one (fun h ↦
    p.isPrime.ne_top ((coeIdeal_eq_one.mp h).trans Ideal.one_eq_top))
  have H : (1 : FractionalIdeal R⁰ K) < P⁻¹ := (one_lt_inv₀ (bot_lt_iff_ne_bot.mpr nP)).mpr lt
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt H
  have away (q : HeightOneSpectrum R) (h : q ≠ p) : q.valuation K x ≤ 1 := by
    have notle : ¬ p.asIdeal ≤ q.asIdeal := fun le ↦ h
      (HeightOneSpectrum.asIdeal_injective (p.isMaximal.eq_of_le q.isPrime.ne_top le)).symm
    obtain ⟨a,ha,hq⟩ := IsConcreteLE.not_le_iff_exists.mp notle
    have M := (mem_inv_iff nP).mp hx _ (mem_coeIdeal_of_mem R⁰ ha)
    obtain ⟨b,hb⟩ := (mem_one_iff R⁰).mp M
    have B := q.valuation_le_one (K := K) b
    change q.valuation K (algebraMap R K b) ≤ 1 at B
    rwa [hb,map_mul,(q.valuation_eq_one_iff_notMem (K := K)).mpr hq,mul_one] at B
  refine ⟨x,?_,away⟩; by_contra! le; apply hx'; rw [mem_one_iff]
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one K; intro q
  by_cases h : q = p
  · simpa [h] using le
  · exact away q h

/-- **A fraction with one pole distinguishes any two different sets of allowed poles.**
Let $R$ be a Dedekind domain with fraction field $K$. For each height-one prime $p$, there
is a fraction integral at every other height-one prime but not at $p$. In particular, the
map from subsets $S$ of height-one primes to rings of $S$-integers in $K$ is injective.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 23, Lemma 23.1(a),(b), p. 366. -/
public theorem single_pole_separates_dedekind_overrings (R K : Type*) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ p : HeightOneSpectrum R, ∃ x : K, 1 < p.valuation K x ∧ ∀ q ≠ p, q.valuation K x ≤ 1) ∧
    Function.Injective (fun S : Set (HeightOneSpectrum R) ↦ S.integer K) := by
  refine ⟨onePole,?_⟩
  have monoBack (S T : Set (HeightOneSpectrum R)) (le : S.integer K ≤ T.integer K) : S ⊆ T := by
    intro p hp; by_contra ht
    obtain ⟨x,hp',hq⟩ := onePole (K := K) p
    have mem : x ∈ S.integer K := fun q hqs ↦ hq q (fun H ↦ hqs (H ▸ hp))
    exact hp'.not_ge ((le mem : x ∈ T.integer K) p ht)
  intro S T e; exact Set.Subset.antisymm (monoBack S T e.le) (monoBack T S e.ge)

end MetaMathlibExt
