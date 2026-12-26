/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RegularLocalRing.SmoothSpecialFibre
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Smooth algebras over a Dedekind domain at the generic points of a closed fibre

* `Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain`: let `R` be a Dedekind
  domain, `m` a nonzero prime of `R`, `B` a smooth `R`-algebra and `q` a prime of `B` minimal over
  `m B`. Then the localization `B_q` is a discrete valuation ring.

It reduces to the case of the discrete valuation ring `R_m`
(`Algebra.Smooth.isDiscreteValuationRing_localization_of_mem_minimalPrimes`), through the
`R_m`-algebra `B_m = R_m ⊗_R B`, smooth by base change.

Reference: S. Lichtenstein, "Néron models", Stanford seminar notes, 2011, proof 2.2.6 of
Proposition 2.2.4, p. 9.
-/

@[expose] public section

open IsLocalRing

namespace Algebra.Smooth

variable {R B : Type*} [CommRing R] [IsDedekindDomain R] [CommRing B] [Algebra R B]
  [Algebra.Smooth R B]

/-- **Smooth algebras over a Dedekind domain at the generic points of a closed fibre.** Let `B` be
a smooth algebra over a Dedekind domain `R`, `m` a nonzero prime of `R` and `q` a prime of `B`
minimal over `m B`. Then the localization `B_q` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_of_isDedekindDomain {m : Ideal R} [m.IsPrime]
    (hm : m ≠ ⊥) {q : Ideal B} [q.IsPrime] (hq : q ∈ (Ideal.map (algebraMap R B) m).minimalPrimes)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra B A] [IsLocalization.AtPrime A q] :
    IsDiscreteValuationRing A := by
  have : m.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hm
  let Rm := Localization.AtPrime m
  let M := Submonoid.map (algebraMap R B) m.primeCompl
  let Bm := Localization M
  have hle : m.primeCompl ≤ Submonoid.comap (algebraMap R B) M :=
    fun r hr ↦ Submonoid.mem_map_of_mem _ hr
  let φ : Rm →+* Bm := IsLocalization.map Bm (algebraMap R B) hle
  let _ : Algebra Rm Bm := φ.toAlgebra
  have : IsScalarTower R Rm Bm := IsScalarTower.of_algebraMap_eq' (IsLocalization.map_comp hle).symm
  have : IsDiscreteValuationRing Rm :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hm Rm
  -- `B_m` is the base change of `B` to `R_m`, so it is smooth over `R_m`
  have : IsLocalization (Algebra.algebraMapSubmonoid B m.primeCompl) Bm :=
    inferInstanceAs (IsLocalization M Bm)
  have hpush : Algebra.IsPushout R B Rm Bm :=
    Algebra.isPushout_of_isLocalization m.primeCompl Rm B Bm
  have : Algebra.Smooth Rm (TensorProduct R Rm B) := Algebra.Smooth.baseChange R B Rm
  have hsm : Algebra.Smooth Rm Bm :=
    Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv R Rm B Bm (h := hpush.symm))
  -- `q` contracts to `m`, so it is disjoint from `M`
  have hcomap : q.comap (algebraMap R B) = m :=
    ((Ideal.IsMaximal.eq_of_le inferInstance (Ideal.comap_isPrime q (algebraMap R B)).ne_top
      (Ideal.map_le_iff_le_comap.mp hq.1.2))).symm
  have hdisj : Disjoint (M : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrq
    exact hr (hcomap ▸ hrq)
  let q' : Ideal Bm := q.map (algebraMap B Bm)
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M Bm q inferInstance hdisj
  have hq'c : q'.comap (algebraMap B Bm) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M Bm (I := q) inferInstance hdisj
  have hmap : Ideal.map (algebraMap Rm Bm) (maximalIdeal Rm) =
      (Ideal.map (algebraMap R B) m).map (algebraMap B Bm) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    exact IsLocalization.map_comp hle
  have hq' : q' ∈ (Ideal.map (algebraMap Rm Bm) (maximalIdeal Rm)).minimalPrimes := by
    rw [hmap, IsLocalization.minimalPrimes_map M Bm, Set.mem_preimage]
    have : Ideal.under B q' = q := hq'c
    rwa [this]
  let A' := Localization.AtPrime q'
  have := isDomain_localization Rm q' A'
  have hA' := isDiscreteValuationRing_localization_of_mem_minimalPrimes hq' A'
  have key : ∀ (p : Ideal B) [p.IsPrime], p = q → IsLocalization.AtPrime A' p →
      IsLocalization.AtPrime A' q := by
    rintro p _ rfl h
    exact h
  have : IsLocalization.AtPrime A' q :=
    key _ hq'c (IsLocalization.isLocalization_atPrime_localization_atPrime M q')
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv q.primeCompl A' A)

end Algebra.Smooth
