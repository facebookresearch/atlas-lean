/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/RingTheory/LocalRing/ResidueField/Fiber.lean` (Mathlib):
Copyright (c) 2025 Jingting Wang, Junyan Xu. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jingting Wang, Junyan Xu, Andrew Yang
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Maps
import MathlibExt.RingTheory.LocalRing.FlatTower
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Fibrewise criterion of flatness for algebras

* `Module.flat_of_flat_of_flat_fiber`: let `R → A → B` be ring maps with `A` and `B` Noetherian
  and `B` flat over `R`. If the maps of fibres `κ(𝔭) ⊗[R] A → κ(𝔭) ⊗[R] B` are flat for all primes
  `𝔭` of `R`, then `B` is flat over `A`.

Flatness is checked at the primes `𝔮` of `B`. With `𝔭 ⊆ R` and `P ⊆ A` the primes under `𝔮`, the
local rings `R_𝔭 → A_P → B_𝔮` satisfy the hypotheses of the fibrewise criterion of flatness for
local rings (`IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map`): `B_𝔮`
is flat over `R_𝔭`, and `B_𝔮 ⧸ 𝔭B_𝔮` is flat over `A_P ⧸ 𝔭A_P`, being a localization of the flat
map of fibres, since the localization of `κ(𝔭) ⊗[R] S` at the prime over `𝔮` is `S_𝔮 ⧸ 𝔭S_𝔮`.

Reference: the Stacks project, Algebra, Lemma 10.99.15 (Tag 00MP), in a form that does not need
`R_𝔭` Noetherian.
-/

@[expose] public section

open Algebra.TensorProduct Algebra Ideal

universe u

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]

/-- The ring map of the right tensor factor of the fibre. -/
private noncomputable abbrev fiberRight : S →+* p.Fiber S :=
  (includeRight : S →ₐ[R] p.Fiber S).toRingHom

-- The localization of the fibre `κ(𝔭) ⊗[R] S` at a prime `q` is the quotient of the localization of
-- `S` at the prime under `q` by `𝔭`, as `S`-algebras. This is Mathlib's `Ideal.Fiber.algEquivAux₂`,
-- adapted to be `S`-linear rather than `R`-linear, so that the square with the map of fibres
-- commutes on elements of `S`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def fiberLocEquiv (q : Ideal (p.Fiber S)) [q.IsPrime] :
    Localization.AtPrime q ≃ₐ[S] Localization.AtPrime (q.comap (fiberRight (S := S) p)) ⧸
      (p.map (algebraMap R S)).map
        (algebraMap S (Localization.AtPrime (q.comap (fiberRight (S := S) p)))) :=
  letI Sp := Localization (algebraMapSubmonoid S p.primeCompl)
  letI pS := p.map (algebraMap R S)
  letI SpS := S ⧸ pS
  letI r := q.comap (fiberRight (S := S) p)
  letI Sr := Localization.AtPrime r
  letI e₁ : p.Fiber S ≃ₐ[S] Sp ⧸ pS.map (algebraMap S Sp) := Ideal.Fiber.algEquivAux₁ p
  letI q' : Ideal (Sp ⧸ pS.map (algebraMap S Sp)) := q.comap e₁.symm.toAlgHom.toRingHom
  haveI : q'.LiesOver (q.under S) := ⟨by
    ext s
    change algebraMap S (p.Fiber S) s ∈ q ↔ e₁.symm (algebraMap S _ s) ∈ q
    rw [e₁.symm.commutes]⟩
  haveI : (q'.under SpS).LiesOver r := under_liesOver_of_liesOver SpS q' (q.under S)
  haveI : algebraMapSubmonoid SpS r.primeCompl = (q'.under SpS).primeCompl :=
    algebraMapSubmonoid_primeCompl_of_liesOver_surjective (q'.under SpS) r Quotient.mk_surjective
  haveI : IsLocalization (algebraMapSubmonoid SpS r.primeCompl) (Localization.AtPrime q') := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (algebraMapSubmonoid SpS (algebraMapSubmonoid S p.primeCompl)) (Localization.AtPrime q') q'
  haveI := IsScalarTower.to₁₃₄ S S SpS (Localization.AtPrime q')
  ((Localization.localAlgEquiv q' q e₁.symm rfl).symm).trans
    ((IsLocalization.algEquiv (algebraMapSubmonoid SpS r.primeCompl) (Localization.AtPrime q')
      (Sr ⧸ pS.map (algebraMap S Sr))).restrictScalars S)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem fiberLocEquiv_algebraMap (q : Ideal (p.Fiber S)) [q.IsPrime] (s : S) :
    fiberLocEquiv p q (algebraMap (p.Fiber S) (Localization.AtPrime q) (1 ⊗ₜ s)) =
      Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime (q.comap (fiberRight (S := S) p))) s) :=
  (fiberLocEquiv p q).commutes s

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Fibrewise criterion of flatness for algebras.** Let `R → A → B` be ring maps with `A` and `B`
Noetherian and `B` flat over `R`. If for every prime `𝔭` of `R` the map of fibres
`κ(𝔭) ⊗[R] A → κ(𝔭) ⊗[R] B` is flat, then `B` is flat over `A`. At a prime `𝔮` of `B`, this is the
fibrewise criterion of flatness for the local rings `R_𝔭 → A_P → B_𝔮`, with `𝔭` and `P` the primes
under `𝔮` (a form of the Stacks project, Algebra, Lemma 10.99.15, Tag 00MP, that does not need
`R_𝔭` Noetherian), as the localizations of the fibres are the closed fibres of these local
rings. -/
theorem Module.flat_of_flat_of_flat_fiber {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat R B]
    (H : ∀ (p : Ideal R) [p.IsPrime], (Algebra.TensorProduct.map
      (AlgHom.id p.ResidueField p.ResidueField) (IsScalarTower.toAlgHom R A B)).toRingHom.Flat) :
    Module.Flat A B := by
  rw [← RingHom.flat_algebraMap_iff]
  refine RingHom.Flat.ofLocalizationPrime _ fun Q hQ => ?_
  obtain ⟨p, hp⟩ : ∃ p, p = Q.comap (algebraMap R B) := ⟨_, rfl⟩
  have : p.IsPrime := hp ▸ inferInstance
  have hQp : Q ∈ p.primesOver B := ⟨hQ, ⟨hp⟩⟩
  set Q' := (PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨Q, hQp⟩).asIdeal
  have hQ' : Q'.comap (fiberRight (S := B) p) = Q := by
    have := congrArg Subtype.val
      ((PrimeSpectrum.primesOverOrderIsoFiber R B p).symm_apply_apply ⟨Q, hQp⟩)
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply] at this
    exact this
  have : Q'.IsPrime := (PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨_, hQp⟩).isPrime
  clear_value Q'
  subst hQ'
  set φ := Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
    (IsScalarTower.toAlgHom R A B)
  set P' := Q'.comap φ.toRingHom
  have hP' : P'.comap (fiberRight (S := A) p) =
      (Q'.comap (fiberRight (S := B) p)).comap (algebraMap A B) := by
    ext a
    simp [P', φ]
  suffices key : ∀ (P : Ideal A) [P.IsPrime] (hPQ : P = (Q'.comap (fiberRight (S := B) p)).comap
      (algebraMap A B)), (Localization.localRingHom P _ (algebraMap A B) hPQ).Flat from key _ rfl
  intro P _ hPQ
  obtain rfl : P = P'.comap (fiberRight (S := A) p) := hPQ.trans hP'.symm
  set P₀ := P'.comap (fiberRight (S := A) p)
  set Q₀ := Q'.comap (fiberRight (S := B) p)
  have hpP : p = P₀.comap (algebraMap R A) := by
    calc
      p = Q₀.comap (algebraMap R B) := hp
      _ = Q₀.comap ((algebraMap A B).comp (algebraMap R A)) :=
        congrArg (fun f : R →+* B => Q₀.comap f) (IsScalarTower.algebraMap_eq R A B)
      _ = (Q₀.comap (algebraMap A B)).comap (algebraMap R A) :=
        (Ideal.comap_comap _ _).symm
      _ = P₀.comap (algebraMap R A) :=
        congrArg (Ideal.comap (algebraMap R A)) hPQ.symm
  have hpQ : p = Q₀.comap (algebraMap R B) := hp
  let Rp := Localization.AtPrime p
  let AP := Localization.AtPrime P₀
  let BQ := Localization.AtPrime Q₀
  let _ : Algebra Rp AP := (Localization.localRingHom p P₀ (algebraMap R A) hpP).toAlgebra
  let _ : Algebra AP BQ := (Localization.localRingHom P₀ Q₀ (algebraMap A B) hPQ).toAlgebra
  let _ : Algebra Rp BQ := (Localization.localRingHom p Q₀ (algebraMap R B) hpQ).toAlgebra
  have : IsLocalHom (algebraMap Rp AP) := Localization.isLocalHom_localRingHom _ _ _ _
  have : IsLocalHom (algebraMap AP BQ) := Localization.isLocalHom_localRingHom _ _ _ _
  have : IsScalarTower Rp AP BQ := IsScalarTower.of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext r
    simp only [RingHom.comp_apply]
    change Localization.localRingHom p Q₀ (algebraMap R B) hpQ (algebraMap R Rp r) =
      Localization.localRingHom P₀ Q₀ (algebraMap A B) hPQ
        (Localization.localRingHom p P₀ (algebraMap R A) hpP (algebraMap R Rp r))
    rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map,
      Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply R A B,
      ← IsScalarTower.algebraMap_apply R B]
  have hflat : Module.Flat Rp BQ := by
    have : Module.Flat B BQ := IsLocalization.flat _ Q₀.primeCompl
    have hRB : Module.Flat R BQ := Module.Flat.trans R B BQ
    have : IsScalarTower R Rp BQ := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R BQ r = Localization.localRingHom p Q₀ (algebraMap R B) hpQ
        (algebraMap R Rp r)
      rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply R B BQ]
    exact (Module.flat_iff_of_isLocalization Rp p.primeCompl BQ).mpr hRB
  refine IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map hflat ?_
  have hIA : (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp AP) =
      (p.map (algebraMap R A)).map (algebraMap A AP) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    ext r
    exact Localization.localRingHom_to_map p P₀ (algebraMap R A) hpP r
  have hIB : (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp BQ) =
      (p.map (algebraMap R B)).map (algebraMap B BQ) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    ext r
    exact Localization.localRingHom_to_map p Q₀ (algebraMap R B) hpQ r
  let cA := Ideal.quotEquivOfEq hIA
  let cB := Ideal.quotEquivOfEq hIB
  let eA := (fiberLocEquiv p P').toRingEquiv
  let eB := (fiberLocEquiv p Q').toRingEquiv
  have hψ := RingHom.Flat.localRingHom (H p) Q' P' rfl
  have hcomp := RingHom.Flat.comp (RingHom.Flat.comp
    (RingHom.Flat.of_bijective (f := (cA.trans eA.symm).toRingHom) (cA.trans eA.symm).bijective) hψ)
    (RingHom.Flat.of_bijective (f := (eB.trans cB.symm).toRingHom) (eB.trans cB.symm).bijective)
  refine (@RingHom.flat_algebraMap_iff
    (AP ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp AP))
    (BQ ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp BQ)) _ _
    (Ideal.Quotient.algebraQuotientOfLEComap (p := (IsLocalRing.maximalIdeal Rp).map
      (algebraMap Rp AP)) (P := (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp BQ))
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq Rp AP BQ]))))).mp ?_
  convert hcomp using 1
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext P₀.primeCompl
  ext a
  have h1 : eA.symm (Ideal.Quotient.mk _ (algebraMap A AP a)) =
      algebraMap (p.Fiber A) (Localization.AtPrime P') (1 ⊗ₜ a) := by
    rw [RingEquiv.symm_apply_eq]
    exact (fiberLocEquiv_algebraMap p P' a).symm
  have h2 : eB (algebraMap (p.Fiber B) (Localization.AtPrime Q') (1 ⊗ₜ (algebraMap A B a))) =
      Ideal.Quotient.mk _ (algebraMap B BQ (algebraMap A B a)) :=
    fiberLocEquiv_algebraMap p Q' _
  have hA (z : AP ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp AP)) :
      (cA.trans eA.symm).toRingHom z = eA.symm (cA z) := rfl
  have hB (z : Localization.AtPrime Q') :
      (eB.trans cB.symm).toRingHom z = cB.symm (eB z) := rfl
  simp only [RingHom.comp_apply, hA, hB]
  rw [show cA (Ideal.Quotient.mk _ (algebraMap A AP a)) = Ideal.Quotient.mk _ (algebraMap A AP a)
    from Ideal.quotEquivOfEq_mk _ _, h1, Localization.localRingHom_to_map]
  change _ = cB.symm (eB (algebraMap (p.Fiber B) (Localization.AtPrime Q')
    (1 ⊗ₜ (algebraMap A B a))))
  rw [h2]
  change Ideal.Quotient.mk _ (Localization.localRingHom P₀ Q₀ (algebraMap A B) hPQ
    (algebraMap A AP a)) = _
  rw [Localization.localRingHom_to_map, RingEquiv.eq_symm_apply, Ideal.quotEquivOfEq_mk]
