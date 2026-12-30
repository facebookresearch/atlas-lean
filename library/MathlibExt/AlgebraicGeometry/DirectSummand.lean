/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Direct summand theorem and derived variant

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.AlgebraicGeometry.DirectSummand` — direct_summand (manifest `manifests/problems/direct_summand.toml`, rev 1, submitter Junyan Xu, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.DirectSummandWanted` namespace. Mathematical
statements are unchanged. Source:
-/
/- The notice above covers the statement of `direct_summand`, not the proof below. -/
module

public import Mathlib
import MathlibExt.AlgebraicGeometry.DirectSummandCharP
import MathlibExt.AlgebraicGeometry.DirectSummandMixedSplit
import MathlibExt.AlgebraicGeometry.DirectSummandNormal

/-!
# Direct summand theorem

Hochster's direct summand conjecture says that a regular ring `A` is a direct summand, as an
`A`-module, of every finite `A`-algebra into which it maps injectively. It is a theorem of André,
whose proof uses his perfectoid Abhyankar lemma. Bhatt's proof avoids that lemma, as does the proof
here.

Source: Y. André, *La conjecture du facteur direct* (arXiv:1609.00345v1, 2016, Conjecture 0.1.1
and Théorème 0.2.1).

Source: Y. André, *Le lemme d'Abhyankar perfectoïde* (arXiv:1609.00320v1, 2016).

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Theorem 1.1).

Source: cf. L. Ma, *A short proof of the direct summand theorem via the flatness lemma*,
https://www.math.purdue.edu/~ma326/DSC.pdf.

Source: M. Hochster, *Contracted ideals from integral extensions of regular rings* (Nagoya Math. J.
51, 1973, 25–43).
-/

public section

open IsLocalRing

namespace MathlibExt.AlgebraicGeometry.DirectSummandWanted.AlgebraicGeometry.DirectSummand

section Retraction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem exists_comp_eq_id_iff :
    (∃ π : S →ₗ[R] R, π ∘ₗ Algebra.linearMap R S = .id) ↔ ∃ π : S →ₗ[R] R, π 1 = 1 := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, by simpa using LinearMap.congr_fun hπ 1⟩
  · rintro ⟨π, hπ⟩
    refine ⟨π, LinearMap.ext fun r => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one, hπ]

private theorem exists_map_one_eq_one_of_quotient (I : Ideal S)
    (H : ∃ π : S ⧸ I →ₗ[R] R, π 1 = 1) : ∃ π : S →ₗ[R] R, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := H
  exact ⟨π ∘ₗ (Ideal.Quotient.mkₐ R I).toLinearMap, by simpa using hπ⟩

private theorem exists_map_one_eq_one_of_localization_maximal [IsNoetherianRing R]
    [Module.Finite R S] (H : ∀ (m : Ideal R) [m.IsMaximal],
      ∃ π : Localization (Algebra.algebraMapSubmonoid S m.primeCompl) →ₗ[Localization.AtPrime m]
        Localization.AtPrime m, π 1 = 1) :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  let I : Ideal R := LinearMap.range (LinearMap.applyₗ (R := R) (M₂ := R) (1 : S))
  suffices hI : I = ⊤ by
    obtain ⟨π, hπ⟩ : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨π, hπ⟩
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨ψ, hψ⟩ := H m
  let Rₘ := Localization.AtPrime m
  let Sₘ := Localization (Algebra.algebraMapSubmonoid S m.primeCompl)
  let f : S →ₗ[R] Sₘ := (IsScalarTower.toAlgHom R S Sₘ).toLinearMap
  let g : R →ₗ[R] Rₘ := Algebra.linearMap R Rₘ
  obtain ⟨⟨φ, s⟩, hφ⟩ := IsLocalizedModule.surj m.primeCompl
    (IsLocalizedModule.mapExtendScalars m.primeCompl f g Rₘ) ψ
  have hf1 : f 1 = 1 := map_one (IsScalarTower.toAlgHom R S Sₘ)
  have h := LinearMap.congr_fun hφ (f 1)
  rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply, hf1,
    Submonoid.smul_def, LinearMap.smul_apply, hψ] at h
  have hu : IsUnit (algebraMap R Rₘ (φ 1)) := by
    have : algebraMap R Rₘ (φ 1) = algebraMap R Rₘ s := by
      simpa [g, Algebra.smul_def] using h.symm
    rw [this]
    exact IsLocalization.map_units Rₘ s
  exact (IsLocalization.AtPrime.isUnit_to_map_iff Rₘ m (φ 1)).mp hu (hIm ⟨φ, rfl⟩)

end Retraction

private theorem exists_map_one_eq_one_of_algebraRat (R S : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra ℚ R] [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Finite R S] [FaithfulSMul R S] :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  classical
  let K := FractionRing R
  let L := FractionRing S
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).mpr <| by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp (FaithfulSMul.algebraMap_injective R S)
  let : Algebra K L := FractionRing.liftAlgebra R L
  let T : S →ₗ[R] K :=
    (Algebra.trace K L).restrictScalars R ∘ₗ (IsScalarTower.toAlgHom R S L).toLinearMap
  have hT : ∀ s, T s ∈ LinearMap.range (Algebra.linearMap R K) := by
    intro s
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := R) (L := K) (F := L)
        ((Algebra.IsIntegral.isIntegral (R := R) s).map (IsScalarTower.toAlgHom R S L)))
    exact ⟨r, hr⟩
  have hι : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
  let τ : S →ₗ[R] R := (LinearEquiv.ofInjective _ hι).symm.toLinearMap ∘ₗ T.codRestrict _ hT
  have hτ : ∀ s, algebraMap R K (τ s) = T s := fun s =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hι).apply_symm_apply ⟨T s, hT s⟩)
  have hn : (Module.finrank K L : ℚ) ≠ 0 := by
    have : 0 < Module.finrank K L := Module.finrank_pos
    exact_mod_cast this.ne'
  have hτ1 : τ 1 = Module.finrank K L := by
    apply IsFractionRing.injective R K
    rw [hτ, map_natCast]
    change Algebra.trace K L ((IsScalarTower.toAlgHom R S L) 1) = _
    rw [map_one, ← map_one (algebraMap K L), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  refine ⟨algebraMap ℚ R (Module.finrank K L : ℚ)⁻¹ • τ, ?_⟩
  rw [LinearMap.smul_apply, hτ1, smul_eq_mul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ hn, map_one]

private theorem exists_map_one_eq_one_of_isDomain (R S : Type*) [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S] :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  have := IsRegularLocalRing.isDomain R
  refine split_by_characteristic_domain R ?_ ?_ ?_
  · intro p hp _
    exact DirectSummandAux.Internal.split_charP R S p hp
  · intro _
    have := DirectSummandAux.Internal.regular_normal R
    exact exists_map_one_eq_one_of_algebraRat R S
  · intro p hp _
    exact DirectSummandAux.exists_map_one_eq_one_of_mixedCharZero R S p hp

private theorem exists_map_one_eq_one_of_isRegularLocalRing (R S : Type*) [CommRing R]
    [IsRegularLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S] :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  have := IsRegularLocalRing.isDomain R
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  obtain ⟨P, -, hP, hPR⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R)
    (⊥ : Ideal S) (by simp [Ideal.under, Ideal.comap_bot_of_injective _ hinj])
  apply exists_map_one_eq_one_of_quotient P
  have : Module.Finite R (S ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R P).toLinearMap
      (Ideal.Quotient.mkₐ_surjective R P)
  have : FaithfulSMul R (S ⧸ P) := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro r hr
    have hr' : r ∈ P.under R := by
      rw [IsScalarTower.algebraMap_apply R S (S ⧸ P), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem] at hr
      exact Ideal.mem_comap.mpr hr
    rwa [hPR, Ideal.mem_bot] at hr'
  exact exists_map_one_eq_one_of_isDomain R (S ⧸ P)

set_option linter.dupNamespace false in
/-- **Direct summand theorem.** Let $A$ be a regular commutative ring and let $B$ be a commutative
$A$-algebra that is finitely generated as an $A$-module and on which $A$ acts faithfully
(equivalently, the structure map $A \to B$ is injective). Then there is an $A$-linear map
$\pi \colon B \to A$ with $\pi(a \cdot 1) = a$ for every $a \in A$; that is, $A$ is a direct
summand of $B$ as an $A$-module.

Source: see manifest Via leanprover/lean-eval@38361be, problem `direct_summand`. -/
theorem direct_summand (A : Type*) [CommRing A] [IsRegularRing A] (B : Type*) [CommRing B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] :
    ∃ π : B →ₗ[A] A, π ∘ₗ Algebra.linearMap A B = .id := by
  rw [exists_comp_eq_id_iff]
  refine exists_map_one_eq_one_of_localization_maximal fun m _ => ?_
  have : FaithfulSMul (Localization.AtPrime m)
      (Localization (Algebra.algebraMapSubmonoid B m.primeCompl)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (localizationAlgebra_injective (Localization.AtPrime m)
        (Localization (Algebra.algebraMapSubmonoid B m.primeCompl))
        (FaithfulSMul.algebraMap_injective A B))
  exact exists_map_one_eq_one_of_isRegularLocalRing _ _

end MathlibExt.AlgebraicGeometry.DirectSummandWanted.AlgebraicGeometry.DirectSummand
