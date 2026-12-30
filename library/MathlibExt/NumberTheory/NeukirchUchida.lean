/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Neukirch–Uchida theorem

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.NeukirchUchida`
— neukirch_uchida (manifest `manifests/problems/neukirch_uchida.toml`, rev 1,
submitter Junyan Xu, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.NeukirchUchidaWanted` namespace.
Mathematical statements are unchanged.
Source: Jürgen Neukirch, Alexander Schmidt, Kay Wingberg. *Cohomology of Number Fields*, Theorem
12.2.1.
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Valuation.RamificationGroup
import MathlibExt.NumberTheory.FrobeniusDensity
import MathlibExt.NumberTheory.Padics.DecompositionSubgroup
import MathlibExt.RingTheory.Valuation.FrobeniusExists
import MathlibExt.RingTheory.Valuation.FrobeniusRootsOfUnity
import MathlibExt.RingTheory.Valuation.InertiaFixedField
import MathlibExt.RingTheory.Valuation.InertiaRootsOfUnity
import MathlibExt.RingTheory.Valuation.ResidueChar
import MathlibExt.RingTheory.Valuation.ResidueFieldRoots

/-!
# The Neukirch–Uchida theorem

Every topological group isomorphism between absolute Galois groups of two number fields is induced
by a unique isomorphism between their separable closures that sends one field to the other.
A foundational result of anabelian geometry.

References:
https://en.wikipedia.org/wiki/Neukirch%E2%80%93Uchida_theorem
Jürgen Neukirch, Alexander Schmidt, Kay Wingberg. *Cohomology of Number Fields*, Theorem 12.2.1.
-/

namespace MathlibExt.NumberTheory.NeukirchUchidaWanted

namespace NumberTheory

open scoped IntermediateField NumberField Pointwise

section Galois

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- The image of the base field in a separable closure is the field fixed by the Galois group.
private theorem mem_range_iff_forall_apply_eq (x : K') :
    x ∈ (algebraMap K K').range ↔ ∀ g : Gal(K'/K), g x = x := by
  rw [RingHom.mem_range, ← Set.mem_range]
  exact InfiniteGalois.mem_range_algebraMap_iff_fixed x

-- A ring automorphism of `K'` commuting with `Gal(K'/K)` maps every intermediate field into
-- itself.
private theorem apply_mem_of_commute {τ : K' ≃+* K'}
    (hτ : ∀ (g : Gal(K'/K)) (x : K'), τ (g x) = g (τ x)) {N : IntermediateField K K'}
    {x : K'} (hx : x ∈ N) : τ x ∈ N := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
  intro g hg
  rw [← hτ g x, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x hx]

end Galois

section Uniqueness

-- A ring automorphism `ρ` of a number field `F` that moves some element has an element `a`
-- such that `a * ρ a` is not a square in `F`.
private theorem exists_not_sq_mul_apply {F : Type*} [Field F] [NumberField F] (ρ : F ≃+* F)
    (hρ : ∃ x, ρ x ≠ x) : ∃ a : F, ∀ y : F, a * ρ a ≠ y ^ 2 := by
  classical
  let ρO : 𝓞 F ≃+* 𝓞 F := NumberField.RingOfIntegers.mapRingEquiv ρ
  have hρO : ∀ b : 𝓞 F, ((ρO b : 𝓞 F) : F) = ρ (b : F) := fun b => rfl
  -- an integer moved by `ρ`
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 F, ρ (θ : F) ≠ θ := by
    obtain ⟨x, hx⟩ := hρ
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    by_contra! h
    apply hx
    rw [map_div₀]
    exact congrArg₂ (· / ·) (h p) (h q)
  -- a maximal ideal moved by `ρ`
  obtain ⟨P, hPmax, hP⟩ : ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.comap ρO ≠ P := by
    by_contra! H
    have hI : ∀ I : Ideal (𝓞 F), I.map ρO.symm = I := by
      intro I
      induction I using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => exact Ideal.map_bot
      | h₂ I hI => rw [Ideal.isUnit_iff.mp hI, Ideal.map_top]
      | h₃ I p hI0 hp ih =>
        rw [Ideal.map_mul, ih]
        congr 1
        have hpmax : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
        rw [← Ideal.comap_symm, RingEquiv.symm_symm]
        exact H p hpmax
    have hu : ∀ c : 𝓞 F, ∃ u : (𝓞 F)ˣ, c * u = ρO c := by
      intro c
      have h1 := hI (Ideal.span {ρO c})
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.symm_apply_apply] at h1
      exact Ideal.span_singleton_eq_span_singleton.mp h1
    have hne : ∀ n : ℕ, (θ : F) + n ≠ 0 := by
      intro n h
      apply hθ
      rw [eq_neg_of_add_eq_zero_left h, map_neg, map_natCast]
    set w : ℕ → F := fun n => (ρ (θ : F) + n) / ((θ : F) + n) with hw
    have hw_int : ∀ n, IsIntegral ℤ (w n) := by
      intro n
      obtain ⟨u, hu'⟩ := hu (θ + n)
      have h2 := congrArg (fun z : 𝓞 F => (z : F)) hu'
      simp only [map_add, map_natCast, hρO] at h2
      push_cast at h2
      have : w n = ((u : 𝓞 F) : F) := by
        change (ρ (θ : F) + n) / ((θ : F) + n) = _
        rw [div_eq_iff (hne n), ← h2]
        ring
      rw [this]
      exact (u : 𝓞 F).isIntegral_coe
    have hw_inj : Function.Injective w := by
      intro m n hmn
      simp only [hw] at hmn
      rw [div_eq_div_iff (hne m) (hne n)] at hmn
      have h3 : ((m : F) - n) * (ρ (θ : F) - θ) = 0 := by linear_combination -hmn
      rcases mul_eq_zero.mp h3 with h | h
      · exact_mod_cast sub_eq_zero.mp h
      · exact absurd (sub_eq_zero.mp h) hθ
    let C : ℝ := ∑ φ : F →+* ℂ, (‖φ θ‖ + ‖φ (ρ θ)‖)
    have hC : ∀ φ : F →+* ℂ, ‖φ θ‖ ≤ C ∧ ‖φ (ρ θ)‖ ≤ C := by
      intro φ
      have := Finset.single_le_sum (f := fun φ : F →+* ℂ => ‖φ θ‖ + ‖φ (ρ θ)‖)
        (fun _ _ => by positivity) (Finset.mem_univ φ)
      constructor <;> linarith [norm_nonneg (φ θ), norm_nonneg (φ (ρ θ))]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * C)
    have hbound : ∀ n, N₀ ≤ n → ∀ φ : F →+* ℂ, ‖φ (w n)‖ ≤ 2 := by
      intro n hn φ
      have hn' : 3 * C < n := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC φ).1
      have h1 : ‖φ (ρ θ) + n‖ ≤ C + n := by
        calc _ ≤ ‖φ (ρ θ)‖ + ‖(n : ℂ)‖ := norm_add_le _ _
          _ ≤ C + n := by rw [Complex.norm_natCast]; linarith [(hC φ).2]
      have h2 : (n : ℝ) ≤ ‖φ θ + n‖ + C := by
        have := norm_sub_le (φ θ + n) (φ θ)
        rw [add_sub_cancel_left, Complex.norm_natCast] at this
        linarith [(hC φ).1]
      simp only [hw, map_div₀, map_add, map_natCast, norm_div]
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact Set.infinite_of_injective_forall_mem
      (s := {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 2}) (f := fun n : ℕ => w (n + N₀))
      (fun a b hab => by simpa using hw_inj hab)
      (fun n => ⟨hw_int _, hbound _ (by omega)⟩) (NumberField.Embeddings.finite_of_norm_le F ℂ 2)
  -- an element `a ∈ P \ P ^ 2` with `ρ a ∉ P`
  set Q := P.comap ρO with hQ
  have hQmax : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective ρO ρO.surjective
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hPmax (NumberField.RingOfIntegers.not_isField F)
  obtain ⟨π, hπP, hπP2⟩ : ∃ π ∈ P, π ∉ P ^ 2 := by
    have hlt : P ^ 2 < P := by
      refine lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun h => hPmax.ne_top ?_
      have h' : P * P = P * ⊤ := by rw [← sq, h, Ideal.mul_top]
      exact mul_left_cancel₀ (by simpa using hP0) h'
    exact IsConcreteLE.exists_of_lt hlt
  have hcop : P ^ 2 ⊔ Q = ⊤ := by
    have h1 : Q ⊔ P = ⊤ := Ideal.IsMaximal.coprime_of_ne hQmax hPmax hP
    rw [sup_comm]
    exact Ideal.sup_pow_eq_top h1
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top (x := (1 : 𝓞 F)))
  set a : 𝓞 F := π * q + p with ha
  have haP : a ∈ P := P.add_mem (P.mul_mem_right q hπP) (Ideal.pow_le_self two_ne_zero hp)
  have haP2 : a ∉ P ^ 2 := by
    intro h
    apply hπP2
    have he : π = a - p * (1 - π) := by rw [ha]; linear_combination (-π) * hpq
    rw [he]
    exact (P ^ 2).sub_mem h (Ideal.mul_mem_right _ _ hp)
  have haQ : ρO a ∉ P := by
    intro h
    have hm : a ∈ Q := Ideal.mem_comap.mpr h
    have he : (1 : 𝓞 F) = a - (π - 1) * q := by rw [ha]; linear_combination -hpq
    exact hQmax.ne_top ((Ideal.eq_top_iff_one _).mpr (he ▸ Q.sub_mem hm (Q.mul_mem_left _ hq)))
  -- `a * ρ a ∈ P \ P ^ 2` is not a square
  refine ⟨(a : F), fun y hy => ?_⟩
  have hyint : IsIntegral ℤ y := by
    have h4 : IsIntegral ℤ (y ^ 2) := by
      rw [← hy, ← hρO]
      exact (a * ρO a).isIntegral_coe
    exact IsIntegral.of_pow two_pos h4
  set y' : 𝓞 F := ⟨y, hyint⟩
  have hy' : a * ρO a = y' ^ 2 := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    exact hy
  have hy'P : y' ∈ P := hPmax.isPrime.mem_of_pow_mem 2 (hy' ▸ P.mul_mem_right _ haP)
  have hmem : a * ρO a ∈ P ^ 2 := by rw [hy']; exact Ideal.pow_mem_pow hy'P 2
  have hrad : (P ^ 2).radical = P := by
    rw [Ideal.radical_pow P two_ne_zero, hPmax.isPrime.radical]
  have hprim : (P ^ 2).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact hPmax)
  rcases (Ideal.isPrimary_iff.mp hprim).2 hmem with h | h
  · exact haP2 h
  · exact haQ (hrad ▸ h)

-- Every element of `F⟮β⟯` for `β ^ 2 ∈ F` is `u + v * β` with `u, v ∈ F`.
private theorem exists_eq_add_mul_of_mem_adjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    {β : E} {c : F} (hc : algebraMap F E c = β ^ 2) {z : E} (hz : z ∈ F⟮β⟯) :
    ∃ u v : F, z = algebraMap F E u + algebraMap F E v * β := by
  have hint : IsIntegral F β := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.monic_X_pow_sub_C c two_ne_zero, ?_⟩
    simp [hc]
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    refine ⟨u * u' + v * v' * c, u * v' + v * u', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (-(algebraMap F E v * algebraMap F E v')) * hc

-- Kummer step: for a ring automorphism `τ` of a separable closure `K'` of a field `K` of
-- characteristic zero that commutes with `Gal(K'/K)`, and every `a` in an intermediate field `N`,
-- the product `a * τ a` is a square in `N`.
private theorem exists_sq_eq_mul_apply_of_commute {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] [IsSepClosure K K'] [CharZero K] {τ : K' ≃+* K'}
    (hτ : ∀ (g : Gal(K'/K)) (x : K'), τ (g x) = g (τ x)) (N : IntermediateField K K')
    {a : K'} (ha : a ∈ N) : ∃ y ∈ N, a * τ a = y ^ 2 := by
  have hτ' : ∀ (g : Gal(K'/K)) (x : K'), τ.symm (g x) = g (τ.symm x) := by
    intro g x
    apply τ.injective
    rw [hτ g, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have : IsAlgClosed K' := IsAlgClosure.isAlgClosed K
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  -- `τ β` is fixed by every automorphism fixing `N⟮β⟯`
  have hγ : τ β ∈ (IntermediateField.adjoin N {β}).restrictScalars K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup
      ((IntermediateField.adjoin N {β}).restrictScalars K), IntermediateField.mem_fixedField_iff]
    intro g hg
    have hgβ : g β = β := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg β
      ((IntermediateField.mem_restrictScalars K).mpr (IntermediateField.mem_adjoin_simple_self N β))
    rw [← hτ g β, hgβ]
  rw [IntermediateField.mem_restrictScalars] at hγ
  obtain ⟨u, v, huv⟩ := exists_eq_add_mul_of_mem_adjoin (c := ⟨a, ha⟩) hβ.symm hγ
  have hτa : τ a = (τ β) ^ 2 := by rw [← hβ, map_pow]
  by_cases hβN : β ∈ N
  · exact ⟨β * τ β, N.mul_mem hβN (apply_mem_of_commute hτ hβN), by rw [hτa, ← hβ]; ring⟩
  set U : K' := algebraMap N K' u
  set V : K' := algebraMap N K' v
  have hU : U ∈ N := u.2
  have hV : V ∈ N := v.2
  have hexp : τ a = U ^ 2 + V ^ 2 * a + 2 * U * V * β := by
    rw [hτa, huv, ← hβ]; ring
  by_cases hUV : U * V = 0
  · rcases mul_eq_zero.mp hUV with hU0 | hV0
    · refine ⟨V * a, N.mul_mem hV ha, ?_⟩
      rw [hτa, huv, hU0, ← hβ]; ring
    · exfalso
      apply hβN
      have h1 : τ β = U := by rw [huv, hV0]; ring
      have h2 : β = τ.symm U := by rw [← h1, RingEquiv.symm_apply_apply]
      rw [h2]
      exact apply_mem_of_commute hτ' hU
  · exfalso
    apply hβN
    have h2 : (2 : K') * U * V ≠ 0 := by
      rw [mul_assoc]
      exact mul_ne_zero two_ne_zero hUV
    have h3 : β = (τ a - U ^ 2 - V ^ 2 * a) / (2 * U * V) := by
      rw [eq_div_iff h2]
      linear_combination -hexp
    have h4 : (2 : K') ∈ N := by simp
    rw [h3]
    exact N.div_mem (N.sub_mem (N.sub_mem (apply_mem_of_commute hτ ha) (pow_mem hU 2))
      (N.mul_mem (pow_mem hV 2) ha)) (N.mul_mem (N.mul_mem h4 hU) hV)

-- The centraliser of the absolute Galois group of a number field `K` in the group of ring
-- automorphisms of a separable closure `K'` is trivial.
private theorem eq_refl_of_commute {K K' : Type*} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [IsSepClosure K K'] (τ : K' ≃+* K')
    (hτ : ∀ (g : Gal(K'/K)) (x : K'), τ (g x) = g (τ x)) : τ = RingEquiv.refl K' := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
    by_contra! h
    exact hne (RingEquiv.ext h)
  have hτ' : ∀ (g : Gal(K'/K)) (x : K'), τ.symm (g x) = g (τ.symm x) := by
    intro g x
    apply τ.injective
    rw [hτ g, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let N : IntermediateField K K' := K⟮x⟯
  have : FiniteDimensional K N :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField N := NumberField.of_module_finite K N
  let ρ : N ≃+* N :=
    { toFun := fun z => ⟨τ z, apply_mem_of_commute hτ z.2⟩
      invFun := fun z => ⟨τ.symm z, apply_mem_of_commute hτ' z.2⟩
      left_inv := fun z => Subtype.ext (τ.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (τ.apply_symm_apply z)
      map_mul' := fun z z' => Subtype.ext (map_mul τ (z : K') z')
      map_add' := fun z z' => Subtype.ext (map_add τ (z : K') z') }
  have hxN : x ∈ N := IntermediateField.mem_adjoin_simple_self K x
  obtain ⟨a, ha⟩ := exists_not_sq_mul_apply ρ
    ⟨⟨x, hxN⟩, fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨y, hyN, hy⟩ := exists_sq_eq_mul_apply_of_commute hτ N a.2
  exact ha ⟨y, hyN⟩ (Subtype.ext hy)

end Uniqueness

section Existence

variable {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
  [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']

-- A nontrivial valuation subring of a field algebraic over `ℚ` lies over a rational prime.
private theorem exists_liesOverPrime {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {A : ValuationSubring L} (hA : A ≠ ⊤) :
    ∃ q : ℕ, q.Prime ∧ A.LiesOverPrime q := by
  classical
  -- some rational number does not lie in `A`
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : L) ∉ A := by
    by_contra! h
    apply hA
    rw [eq_top_iff]
    intro x _
    let fQ : ℚ →+* A :=
      { toFun := fun r => ⟨r, h r⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp) }
    have hx : IsIntegral A x :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map_of_comp_eq fQ (RingHom.id L)
        (by ext r; simp [fQ])
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).mp hx
    rw [← hy]
    exact y.2
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (by simp)
  set s : ℚ := r⁻¹
  have hs : A.valuation (s : L) < 1 := by
    rcases A.mem_or_inv_mem (r : L) with h | h
    · exact absurd h hr
    · have hsA : (s : L) ∈ A := by simpa [s] using h
      refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr hsA) fun h1 => hr ?_
      have hr' : (r : L) = ((s : L))⁻¹ := by simp [s]
      rw [hr']
      have : A.valuation ((s : L)⁻¹) = 1 := by rw [map_inv₀, h1, inv_one]
      exact (A.valuation_le_one_iff _).mp this.le
  -- the numerator of `s` has valuation `< 1`
  have hnum : A.valuation ((s.num.natAbs : ℕ) : L) < 1 := by
    have h1 : ((s.num : ℤ) : L) = (s : L) * (s.den : L) := by
      rw [Rat.cast_def, div_mul_cancel₀]
      exact_mod_cast s.den_nz
    have h2 : A.valuation ((s.num : ℤ) : L) < 1 := by
      rw [h1, map_mul]
      calc A.valuation (s : L) * A.valuation (s.den : L) ≤ A.valuation (s : L) * 1 := by
            gcongr
            exact (A.valuation_le_one_iff _).mpr (by simp)
        _ < 1 := by rw [mul_one]; exact hs
    have h3 : A.valuation ((s.num.natAbs : ℕ) : L) = A.valuation ((s.num : ℤ) : L) := by
      rcases Int.natAbs_eq s.num with h | h
      · conv_rhs => rw [h]
        simp
      · conv_rhs => rw [h]
        simp [Valuation.map_neg]
    rw [h3]
    exact h2
  have hn0 : s.num.natAbs ≠ 0 := by
    simp [s, hr0]
  -- some prime factor of the numerator has valuation `< 1`
  by_contra! hcon
  have hall : ∀ p ∈ (s.num.natAbs).primeFactorsList, A.valuation ((p : ℕ) : L) = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hle : A.valuation ((p : ℕ) : L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by simp)
    refine le_antisymm hle (not_lt.mp fun hlt => hcon p hpp ?_)
    rw [ValuationSubring.LiesOverPrime, ValuationSubring.mem_nonunits_iff]
    exact hlt
  have hprod : A.valuation ((s.num.natAbs : ℕ) : L) = 1 := by
    rw [← Nat.prod_primeFactorsList hn0, Nat.cast_list_prod, map_list_prod]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact hall p' hp'
  exact (lt_irrefl _ (hprod ▸ hnum))

section Archimedean

-- An integer has valuation `< 1` at a valuation subring lying over the prime `q` exactly when
-- `q` divides it.
private theorem valuation_intCast_lt_one_iff {L : Type*} [Field L] {A : ValuationSubring L}
    {q : ℕ} (hq : q.Prime) (hA : A.LiesOverPrime q) (m : ℤ) :
    A.valuation (m : L) < 1 ↔ (q : ℤ) ∣ m := by
  have hq1 : A.valuation (q : L) < 1 := (A.mem_nonunits_iff).mp hA
  constructor
  · intro hm
    by_contra hdvd
    have hcop : IsCoprime (q : ℤ) m :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq).irreducible).mpr hdvd
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : ((a * q + b * m : ℤ) : L) = 1 := by rw [hab]; simp
    have ha : A.valuation (a : L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by simp)
    have hb : A.valuation (b : L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by simp)
    have h2 : A.valuation ((a * q + b * m : ℤ) : L) < 1 := by
      push_cast
      refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc A.valuation (a : L) * A.valuation (q : L) ≤ 1 * A.valuation (q : L) := by gcongr
          _ < 1 := by rw [one_mul]; exact_mod_cast hq1
      · rw [map_mul]
        calc A.valuation (b : L) * A.valuation (m : L) ≤ 1 * A.valuation (m : L) := by gcongr
          _ < 1 := by rw [one_mul]; exact hm
    rw [h1, map_one] at h2
    exact lt_irrefl _ h2
  · rintro ⟨k, rfl⟩
    push_cast
    rw [map_mul]
    calc A.valuation (q : L) * A.valuation (k : L) ≤ A.valuation (q : L) * 1 := by
          gcongr
          exact (A.valuation_le_one_iff _).mpr (by simp)
      _ < 1 := by rw [mul_one]; exact hq1

-- A rational number of valuation `< 1` has valuation at most that of `q`.
private theorem valuation_ratCast_le {L : Type*} [Field L] [CharZero L] {A : ValuationSubring L}
    {q : ℕ} (hq : q.Prime) (hA : A.LiesOverPrime q)
    {r : ℚ} (hr : A.valuation (r : L) < 1) : A.valuation (r : L) ≤ A.valuation (q : L) := by
  have hden0 : (r.den : L) ≠ 0 := by exact_mod_cast r.den_nz
  have hvden0 : A.valuation (r.den : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hden0
  have hvden : A.valuation (r.den : L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by simp)
  have hvnum : A.valuation (r.num : L) ≤ 1 := (A.valuation_le_one_iff _).mpr (by simp)
  have hrv : A.valuation (r : L) * A.valuation (r.den : L) = A.valuation (r.num : L) := by
    rw [← map_mul, Rat.cast_def, div_mul_cancel₀ _ hden0]
  have hden : ¬ (q : ℤ) ∣ (r.den : ℤ) := by
    intro hd
    have hnum : ¬ (q : ℤ) ∣ r.num := by
      intro hn
      have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
      have h2 : q ∣ r.den := Int.natCast_dvd_natCast.mp hd
      exact hq.one_lt.ne' (Nat.eq_one_of_dvd_one (r.reduced ▸ Nat.dvd_gcd h1 h2))
    have h3 : A.valuation (r.num : L) = 1 :=
      le_antisymm hvnum (not_lt.mp ((valuation_intCast_lt_one_iff hq hA _).not.mpr hnum))
    rw [h3] at hrv
    have : A.valuation (r : L) * A.valuation (r.den : L) < 1 := by
      calc A.valuation (r : L) * A.valuation (r.den : L) ≤ A.valuation (r : L) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hr
    rw [hrv] at this
    exact lt_irrefl _ this
  have h4 : A.valuation (r.den : L) = 1 := by
    refine le_antisymm hvden (not_lt.mp fun h => hden ?_)
    exact (valuation_intCast_lt_one_iff hq hA _).mp (by exact_mod_cast h)
  rw [h4, mul_one] at hrv
  rw [hrv] at hr ⊢
  obtain ⟨k, hk⟩ := (valuation_intCast_lt_one_iff hq hA _).mp hr
  rw [hk]
  push_cast
  rw [map_mul]
  calc A.valuation (q : L) * A.valuation (k : L) ≤ A.valuation (q : L) * 1 := by
        gcongr
        exact (A.valuation_le_one_iff _).mpr (by simp)
    _ = A.valuation (q : L) := mul_one _

-- Archimedean property: for `v t < 1`, some power of `v t` is at most `v q`.
private theorem exists_pow_le_of_lt_one {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {A : ValuationSubring L} {q : ℕ} (hq : q.Prime)
    (hA : A.LiesOverPrime q) {t : L} (ht : A.valuation t < 1) :
    ∃ k : ℕ, 0 < k ∧ A.valuation t ^ k ≤ A.valuation (q : L) := by
  classical
  by_contra! H
  have ht0 : t ≠ 0 := by
    rintro rfl
    have := H 1 one_pos
    rw [map_zero, pow_one] at this
    exact (lt_irrefl _ (lt_of_le_of_lt zero_le this))
  have hvt0 : A.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  set P := minpoly ℚ t
  have hint : IsIntegral ℚ t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have hP : Polynomial.aeval t P = 0 := minpoly.aeval ℚ t
  rw [Polynomial.aeval_eq_sum_range] at hP
  simp only [Rat.smul_def] at hP
  set f : ℕ → L := fun i => (P.coeff i : L) * t ^ i
  have hlead : P.coeff P.natDegree ≠ 0 := by
    rw [(minpoly.monic hint).coeff_natDegree]; exact one_ne_zero
  have hvf : ∀ i, A.valuation (f i) = A.valuation (P.coeff i : L) * A.valuation t ^ i := by
    intro i; simp only [f, map_mul, map_pow]
  have hk : A.valuation (f P.natDegree) ≠ 0 := by
    rw [hvf]
    refine mul_ne_zero ?_ (pow_ne_zero _ hvt0)
    rw [Valuation.ne_zero_iff]
    exact_mod_cast hlead
  obtain ⟨i, hi, j, hj, hij, hi0, hj0, hvij⟩ := A.valuation.exists_map_eq_of_map_sum_eq_zero
    (Finset.self_mem_range_succ P.natDegree) hk (by rw [hP, map_zero])
  have hci : (P.coeff i : L) ≠ 0 := by
    intro h; apply hi0; rw [hvf, h, map_zero, zero_mul]
  have hcj : (P.coeff j : L) ≠ 0 := by
    intro h; apply hj0; rw [hvf, h, map_zero, zero_mul]
  have hvi := hvf i
  have hvj := hvf j
  -- WLOG `i < j`
  have key : ∀ a b : ℕ, a < b → (P.coeff a : L) ≠ 0 → (P.coeff b : L) ≠ 0 →
      A.valuation (P.coeff a : L) * A.valuation t ^ a =
        A.valuation (P.coeff b : L) * A.valuation t ^ b → False := by
    intro a b hab ha hb he
    set r : ℚ := P.coeff a / P.coeff b
    have hrv : A.valuation (r : L) = A.valuation t ^ (b - a) := by
      have hvb : A.valuation (P.coeff b : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
      have hpa : A.valuation t ^ a ≠ 0 := pow_ne_zero _ hvt0
      have h1 : A.valuation t ^ b = A.valuation t ^ a * A.valuation t ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le]
      simp only [r, Rat.cast_div, map_div₀]
      rw [div_eq_iff hvb]
      rw [h1] at he
      apply mul_right_cancel₀ hpa
      calc A.valuation (P.coeff a : L) * A.valuation t ^ a
          = A.valuation (P.coeff b : L) * (A.valuation t ^ a * A.valuation t ^ (b - a)) := he
        _ = A.valuation t ^ (b - a) * A.valuation (P.coeff b : L) * A.valuation t ^ a := by
          ac_rfl
    have hlt : A.valuation (r : L) < 1 := by
      rw [hrv]; exact pow_lt_one₀ zero_le ht (Nat.sub_pos_of_lt hab).ne'
    have := valuation_ratCast_le hq hA hlt
    rw [hrv] at this
    exact absurd this (not_le.mpr (H _ (Nat.sub_pos_of_lt hab)))
  rw [hvi, hvj] at hvij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hci hcj hvij
  · exact key j i h hcj hci hvij.symm

-- For `v t < 1` and `z ≠ 0`, some power of `v t` is smaller than `v z`.
private theorem exists_pow_lt_valuation {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {A : ValuationSubring L} {q : ℕ} (hq : q.Prime)
    (hA : A.LiesOverPrime q) {t z : L} (ht : A.valuation t < 1) (hz : z ≠ 0) :
    ∃ k : ℕ, A.valuation t ^ k < A.valuation z := by
  have hq1 : A.valuation (q : L) < 1 := (A.mem_nonunits_iff).mp hA
  have hq0 : A.valuation (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq.ne_zero)
  -- a power of `v q` is below `v z`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, A.valuation (q : L) ^ N < A.valuation z := by
    have halg : IsAlgebraic ℤ z⁻¹ :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic z⁻¹)
    obtain ⟨y, hy0, hyint⟩ := halg.exists_integral_multiple
    have hyA : (y : L) * z⁻¹ ∈ A := by
      let fZ : ℤ →+* A := Int.castRingHom A
      have h1 : IsIntegral A (y • z⁻¹) := hyint.map_of_comp_eq fZ (RingHom.id L)
        (by ext m; simp [fZ])
      obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).mp h1
      rw [← zsmul_eq_mul, ← hw]
      exact w.2
    have hyz : A.valuation (y : L) ≤ A.valuation z := by
      have h2 := (A.valuation_le_one_iff _).mpr hyA
      rw [map_mul, map_inv₀] at h2
      have hz0 : A.valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      calc A.valuation (y : L) = A.valuation (y : L) * (A.valuation z)⁻¹ * A.valuation z := by
            rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
        _ ≤ 1 * A.valuation z := by gcongr
        _ = A.valuation z := one_mul _
    obtain ⟨a, w, hw, hyw⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
      hq.one_lt.ne'
    have hvw : A.valuation (w : L) = 1 := by
      refine le_antisymm ((A.valuation_le_one_iff _).mpr (by simp)) (not_lt.mp fun h => hw ?_)
      have := (valuation_intCast_lt_one_iff hq hA (w : ℤ)).mp (by exact_mod_cast h)
      exact_mod_cast this
    have hvy : A.valuation (y : L) = A.valuation (q : L) ^ a := by
      have h3 : A.valuation (y : L) = A.valuation ((y.natAbs : ℕ) : L) := by
        rcases Int.natAbs_eq y with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp [Valuation.map_neg]
      rw [h3, hyw]
      push_cast
      rw [map_mul, map_pow, hvw, mul_one]
    refine ⟨a + 1, lt_of_lt_of_le ?_ (hvy ▸ hyz)⟩
    rw [pow_succ]
    calc A.valuation (q : L) ^ a * A.valuation (q : L) < A.valuation (q : L) ^ a * 1 :=
          mul_lt_mul_of_pos_left hq1 (pow_pos (zero_lt_iff.mpr hq0) a)
      _ = A.valuation (q : L) ^ a := mul_one _
  obtain ⟨k, -, hk⟩ := exists_pow_le_of_lt_one hq hA ht
  refine ⟨k * N, lt_of_le_of_lt ?_ hN⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le hk N

end Archimedean

-- Square-class colours satisfying the binary norm constraint.
private structure RigidColour {F G : Type*} [Field F] [CommGroup G] (c : F → G) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  neg (x : F) : c (-x) = c x
  mul {x y : F} : x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y
  inv (x : F) : c x⁻¹ = c x
  sq (x : F) : c x * c x = 1
  rigid {x : F} : c x ≠ 1 → c (1 + x) = 1 ∨ c (1 + x) = c x
  square {x : F} : c x = 1 → IsSquare x
  many : ∃ x y : F, c x ≠ 1 ∧ c y ≠ 1 ∧ c x ≠ c y

namespace RigidColour
variable {F G : Type*} [Field F] [CommGroup G] {c : F → G}

-- Among the nontrivial colours call x small if adding x does not change the colour of 1.
private def Small (c : F → G) (x : F) : Prop := c x ≠ 1 ∧ c (1 + x) = 1

-- At most one colour can dominate small elements of every other colour.
private def Dominant (c : F → G) (x : F) : Prop :=
  Small c x ∧ ∀ y, Small c y → c x ≠ c y → Small c (y / x)

variable (h : RigidColour c) {x y z : F}
include h

private theorem nz (hx : c x ≠ 1) : x ≠ 0 := fun he => hx (he.symm ▸ h.zero)

private theorem nsum (hx : c x ≠ 1) : 1 + x ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_right he, h.neg, h.one] at hx
  exact hx rfl

private theorem div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : c (a / b) = c a * c b := by
  rw [div_eq_mul_inv, h.mul ha (inv_ne_zero hb), h.inv]

private theorem prod_one (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = 1 ↔ c x = c y := by
  rw [h.mul hx hy, ← h.sq y, mul_left_inj]

private theorem inv_small (hx : c x ≠ 1) : Small c x⁻¹ ↔ ¬Small c x := by
  have hx0 := h.nz hx
  have he : 1 + x⁻¹ = (1 + x) / x := by field_simp; ring
  rw [Small, Small, he, h.div (h.nsum hx) hx0, h.inv]
  rcases h.rigid hx with he | he <;> simp [he, h.sq, hx]

private theorem small_prod (hx : Small c x) (hy : Small c y) (hne : c x ≠ c y) :
    Small c (x * y) := by
  have hx0 := h.nz hx.1
  have hy0 := h.nz hy.1
  have hxy : c (x * y) ≠ 1 := (h.prod_one hx0 hy0).not.mpr hne
  refine ⟨hxy, (h.rigid hxy).resolve_right ?_⟩
  intro he
  have hr (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : c a ≠ c b) :
      c (a + b) = c a ∨ c (a + b) = c b := by
    have hv : c (b / a) ≠ 1 := by
      rw [h.div hb ha, ← h.sq a, Ne, mul_left_inj]; exact Ne.symm hab
    have hsum : a + b = a * (1 + b / a) := by field_simp
    rw [hsum, h.mul ha (h.nsum hv)]
    rcases h.rigid hv with h1 | h1
    · left; rw [h1, mul_one]
    · right; rw [h1, h.div hb ha, mul_comm (c b), ← mul_assoc, h.sq, one_mul]
  have h1 : c (1 + x + x * y) = 1 := by
    have hc : c (x * (1 + y)) = c x := by rw [h.mul hx0 (h.nsum hy.1), hy.2, mul_one]
    have h2 := hr (1 + x) (x * y) (h.nsum hx.1) (mul_ne_zero hx0 hy0)
      (by rw [hx.2]; exact Ne.symm hxy)
    have h3 := h.rigid (hc.trans_ne hx.1)
    rw [hc, mul_add, mul_one, ← add_assoc] at h3
    rw [hx.2, h.mul hx0 hy0] at h2
    rcases h2 with h2 | h2
    · simpa [add_assoc] using h2
    · rcases h3 with h3 | h3
      · simpa [add_assoc] using h3
      · exact False.elim (hy.1 (mul_left_cancel (h2.symm.trans (h3.trans (mul_one _).symm))))
  have h2 := hr (1 + x * y) x (h.nsum hxy) hx0 (by
    rw [he, h.mul hx0 hy0]; exact fun h1 => hy.1 (mul_left_cancel (h1.trans (mul_one _).symm)))
  rw [add_right_comm, h1, he] at h2
  exact h2.elim (Ne.symm hxy) (Ne.symm hx.1)

private theorem dominant_unique (hx : Dominant c x) (hy : Dominant c y) : c x = c y := by
  by_contra he
  have h1 := hx.2 y hy.1 he
  exact (h.inv_small h1.1).mp (by rw [inv_div]; exact hy.2 x hx.1 (Ne.symm he)) h1

private theorem dominant_of_four {a b d : F} (hx : Small c x) (ha : Small c a)
    (hb : Small c b) (hd : Small c d) (hxa : c x = c a) (hxb : c x = c b)
    (hxd : c x = c d) (he : x * a * b * d = 1) : Dominant c x := by
  refine ⟨hx, fun y hy hxy => ?_⟩
  have h1 := h.small_prod hy ha (by rw [← hxa]; exact Ne.symm hxy)
  have h2 := h.small_prod h1 hb (by
    rw [h.mul (h.nz hy.1) (h.nz ha.1), ← hxa, ← hxb]
    exact fun h1 => hy.1 (mul_right_cancel (h1.trans (one_mul _).symm)))
  have h3 := h.small_prod h2 hd (by
    rw [mul_assoc, h.mul (h.nz hy.1) (mul_ne_zero (h.nz ha.1) (h.nz hb.1)),
      (h.prod_one (h.nz ha.1) (h.nz hb.1)).mpr (hxa.symm.trans hxb), mul_one, ← hxd]
    exact Ne.symm hxy)
  have eq : y / x = y * a * b * d := by
    rw [div_eq_iff (h.nz hx.1)]
    calc y = y * (x * a * b * d) := by rw [he, mul_one]
      _ = _ := by ring
  exact eq.symm ▸ h3

private theorem neg_small_of_not_dom (hx : Small c x) (hd : ¬ Dominant c x) : Small c (-x) := by
  by_contra hn
  have h1 := (h.inv_small (x := -x) (by rw [h.neg]; exact hx.1)).mpr hn
  have he : c x = c (-x)⁻¹ := by rw [h.inv, h.neg]
  exact hd (h.dominant_of_four hx h1 hx h1 he rfl he (by
    have hx0 := h.nz hx.1
    field_simp))

private theorem mix (hx : Small c x) (hy : Small c y) (hc : c x ≠ c y) :
    Small c ((1 + x) * y) := by
  have ht : c ((1 + x) * y) = c y := by
    rw [h.mul (h.nsum hx.1) (h.nz hy.1), hx.2, one_mul]
  have hs := h.small_prod hx hy hc
  have hh := h.rigid (x := (x * y) / (1 + y)) (by
    rw [h.div (mul_ne_zero (h.nz hx.1) (h.nz hy.1)) (h.nsum hy.1), hy.2, mul_one]
    exact hs.1)
  have eq : 1 + (1 + x) * y = (1 + y) * (1 + (x * y) / (1 + y)) := by
    have hny := h.nsum hy.1
    field_simp; ring
  refine ⟨ht.trans_ne hy.1, (h.rigid (ht.trans_ne hy.1)).resolve_right ?_⟩
  rw [ht, eq, h.mul (h.nsum hy.1) (h.nsum (by
    rw [h.div (mul_ne_zero (h.nz hx.1) (h.nz hy.1)) (h.nsum hy.1), hy.2, mul_one]; exact hs.1)),
    hy.2, one_mul]
  rcases hh with hh | hh
  · rw [hh]; exact Ne.symm hy.1
  · rw [hh, h.div (mul_ne_zero (h.nz hx.1) (h.nz hy.1)) (h.nsum hy.1), hy.2, mul_one,
      h.mul (h.nz hx.1) (h.nz hy.1)]
    exact fun he => hx.1 (mul_right_cancel (he.trans (one_mul _).symm))

private theorem smaller (hx : Small c x) (hd : ¬ Dominant c x) :
    ∃ z : F, Small c z ∧ c z ≠ c x ∧ c (x - z) = c z := by
  have ht : ¬ ∀ y, Small c y → c x ≠ c y → Small c (y / x) := fun ht => hd ⟨hx, ht⟩
  push Not at ht
  obtain ⟨y, hy, hne, hnx⟩ := ht
  have hx0 := h.nz hx.1
  have hy0 := h.nz hy.1
  have hxy : c (y / x) ≠ 1 := by
    rw [h.div hy0 hx0, ← h.sq x, Ne, mul_left_inj]; exact Ne.symm hne
  have hs := (h.inv_small hxy).mpr hnx
  rw [inv_div] at hs
  by_cases hd' : Dominant c y
  · have hnot : ¬ Dominant c (x / y) := by
      intro hdom
      have he := h.dominant_unique hdom hd'
      rw [h.div hx0 hy0] at he
      exact hx.1 (mul_right_cancel (he.trans (one_mul _).symm))
    have hn := h.neg_small_of_not_dom hs hnot
    have he : x - y = (-y) * (1 + -(x / y)) := by field_simp; ring
    exact ⟨y, hy, Ne.symm hne, by rw [he, h.mul (neg_ne_zero.mpr hy0) (h.nsum hn.1),
      hn.2, mul_one, h.neg]⟩
  · have he : x - -y = y * (1 + x / y) := by field_simp; ring
    exact ⟨-y, h.neg_small_of_not_dom hy hd', by rw [h.neg]; exact Ne.symm hne,
      by rw [he, h.mul hy0 (h.nsum hs.1), hs.2, mul_one, h.neg]⟩

private theorem act (hx : Small c x) (hd : ¬ Dominant c x) (hy : Small c y) :
    Small c ((1 + x) * y) := by
  by_cases hc : c x = c y
  · obtain ⟨z, hz, hne, he⟩ := h.smaller hx hd
    have hn : x - z ≠ 0 := h.nz (he.trans_ne hz.1)
    have h1 := h.nsum hz.1
    have ht : c ((x - z) / (1 + z)) = c z := by rw [h.div hn h1, hz.2, mul_one, he]
    have hh : 1 + (x - z) / (1 + z) = (1 + x) / (1 + z) := by field_simp; ring
    have hv : Small c ((x - z)/(1 + z)) :=
      ⟨ht.trans_ne hz.1, by rw [hh, h.div (h.nsum hx.1) h1, hx.2, hz.2, one_mul]⟩
    have hm := h.mix hv hy (by rw [ht, ← hc]; exact hne)
    have hu := h.mix hz hm (by
      rw [h.mul (h.nsum hv.1) (h.nz hy.1), hv.2, one_mul, ← hc]; exact hne)
    rwa [hh, ← mul_assoc, mul_div_cancel₀ _ h1] at hu
  · exact h.mix hx hy hc

-- Exclude the possible dominant colour d. These small elements lie in the maximal ideal.
private def Good (c : F → G) (d : G) (x : F) : Prop := Small c x ∧ c x ≠ d
private def UnitColour (c : F → G) (d : G) (x : F) : Prop := c x = 1 ∨ c x = d
-- For the two excluded colours, test integrality by multiplication on the remaining small elements.
private def Integral (c : F → G) (d : G) (x : F) : Prop :=
  x = 0 ∨ Good c d x ∨ (UnitColour c d x ∧ ∀ y, Good c d y → Good c d (x * y))

variable {d : G} (hd : ∀ u, Dominant c u → c u = d) (hd2 : d * d = 1)

omit h in
private theorem good_not_unit (hx : Good c d x) : ¬ UnitColour c d x :=
    fun hu => hu.elim hx.1.1 hx.2

include hd in
private theorem good_neg (hx : Good c d x) : Good c d (-x) :=
  ⟨h.neg_small_of_not_dom hx.1 (fun hh => hx.2 (hd _ hh)), by rw [h.neg]; exact hx.2⟩

include hd in
private theorem act_good (hx : Good c d x) (hy : Good c d y) : Good c d ((1 + x) * y) := by
  refine ⟨h.act hx.1 (fun h' => hx.2 (hd _ h')) hy.1, ?_⟩
  rw [h.mul (h.nsum hx.1.1) (h.nz hy.1.1), hx.1.2, one_mul]; exact hy.2

include hd in
private theorem inv_act_good (hx : Good c d x) (hy : Good c d y) : Good c d (y / (1 + x)) := by
  have hnx := h.nz hx.1.1
  have hn := h.nsum hx.1.1
  have he : 1 + (-x) / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
  have hc : c ((-x) / (1 + x)) = c x := by
    rw [h.div (neg_ne_zero.mpr hnx) hn, h.neg, hx.1.2, mul_one]
  have ht : Good c d ((-x) / (1 + x)) :=
    ⟨⟨hc.trans_ne hx.1.1, by rw [he, h.inv, hx.1.2]⟩, hc.trans_ne hx.2⟩
  have hm := h.act_good hd ht hy
  rwa [he, mul_comm, ← div_eq_mul_inv] at hm

include hd in
private theorem mul_good (hx : Good c d x) (hy : Good c d y) : Integral c d (x * y) := by
  have hx0 := h.nz hx.1.1
  have hy0 := h.nz hy.1.1
  by_cases he : UnitColour c d (x * y)
  · refine Or.inr (Or.inr ⟨he, fun z hz => ?_⟩)
    have hz0 := h.nz hz.1.1
    have hc : c (x * y) ≠ c z := fun hh => good_not_unit hz (by unfold UnitColour at *; rwa [← hh])
    have hh : c (x * y * z) ≠ d := by
      rw [h.mul (mul_ne_zero hx0 hy0) hz0]
      rcases he with h1|h1
      · rw [h1, one_mul]; exact hz.2
      · rw [h1]; exact fun hv => hz.1.1 (mul_left_cancel (hv.trans (mul_one _).symm))
    refine ⟨?_, hh⟩
    by_cases hxy : c x = c y
    · have h0 : c (x * y) = 1 := (h.prod_one hx0 hy0).mpr hxy
      by_cases hxz : c x = c z
      · have h1 : c (x * y * z) = c z := by rw [h.mul (mul_ne_zero hx0 hy0) hz0, h0, one_mul]
        by_contra hns
        have ht := (h.inv_small (h1.trans_ne hz.1.1)).mpr hns
        exact hx.2 (hd _ (h.dominant_of_four hx.1 hy.1 hz.1 ht hxy hxz
          (by rw [h.inv, h1, hxz]) (mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hx0 hy0) hz0))))
      · rw [mul_right_comm]
        refine h.small_prod (h.small_prod hx.1 hz.1 hxz) hy.1 ?_
        rw [h.mul hx0 hz0, ← hxy]
        exact fun hv => hz.1.1 (mul_left_cancel (hv.trans (mul_one _).symm))
    · exact h.small_prod (h.small_prod hx.1 hy.1 hxy) hz.1 hc
  · have hu : c x ≠ c y := fun hxy => he (.inl ((h.prod_one hx0 hy0).mpr hxy))
    exact Or.inr (Or.inl ⟨h.small_prod hx.1 hy.1 hu, fun e => he (.inr e)⟩)

include hd2 in
private theorem unit_mul_good (hu : UnitColour c d x) (hx : x ≠ 0) (hy : Good c d y) :
    ¬ UnitColour c d (x * y) := by
  unfold UnitColour
  rw [h.mul hx (h.nz hy.1.1)]
  rcases hu with he|he
  · rw [he, one_mul]; exact good_not_unit hy
  · rw [he]
    rintro (hh|hh)
    · exact hy.2 (mul_left_cancel (hh.trans hd2.symm))
    · exact hy.1.1 (mul_left_cancel (hh.trans (mul_one _).symm))

private theorem of_not_good (hu : ¬ UnitColour c d x) (hx : ¬ Good c d x) : Good c d x⁻¹ := by
  unfold UnitColour at hu
  push Not at hu
  exact ⟨(h.inv_small hu.1).mpr (fun he => hx ⟨he, hu.2⟩), by rw [h.inv]; exact hu.2⟩

include hd2 in
private theorem factors (hu : UnitColour c d x) (hx : ¬ Integral c d x⁻¹) :
    ∃ y z, Good c d y ∧ Good c d z ∧ x = y * z := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hx; exact .inl inv_zero
  have h1 : UnitColour c d x⁻¹ := by unfold UnitColour; rw [h.inv]; exact hu
  have he : ¬ ∀ y, Good c d y → Good c d (x⁻¹ * y) := fun he => hx (.inr (.inr ⟨h1, he⟩))
  push Not at he
  obtain ⟨y, hy, hny⟩ := he
  have hz := h.of_not_good (h.unit_mul_good hd2 h1 (inv_ne_zero hx0) hy) hny
  refine ⟨y, _, hy, hz, ?_⟩
  have hy0 := h.nz hy.1.1
  field_simp

include hd hd2 in
private theorem total (x : F) : Integral c d x ∨ Integral c d x⁻¹ := by
  by_cases he : Integral c d x⁻¹
  · exact .inr he
  left
  by_cases hu : UnitColour c d x
  · obtain ⟨y, z, hy, hz, rfl⟩ := h.factors hd2 hu he
    exact h.mul_good hd hy hz
  by_cases hx : Good c d x
  · exact .inr (.inl hx)
  exact False.elim (he (.inr (.inl (h.of_not_good hu hx))))

include hd hd2 in
private theorem mul_closed (hx : Integral c d x) (hy : Integral c d y) : Integral c d (x * y) := by
  rcases hx with h0|hx|⟨h1, hx⟩ <;> rcases hy with h0'|hy|⟨h2, hy⟩
  all_goals try exact Or.inl (mul_eq_zero.mpr (.inl h0))
  all_goals try exact Or.inl (mul_eq_zero.mpr (.inr h0'))
  · exact h.mul_good hd hx hy
  · rw [mul_comm]; exact .inr (.inl (hy x hx))
  · exact .inr (.inl (hx y hy))
  · by_cases h0 : x * y = 0
    · exact .inl h0
    refine .inr (.inr ⟨?_, fun z hz => ?_⟩)
    · unfold UnitColour
      rw [h.mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1, h2, hd2]
    · rw [mul_assoc]; exact hx _ (hy _ hz)

include hd hd2 in
private theorem add_one (hx : Integral c d x) : Integral c d (1 + x) := by
  rcases hx with h0|hg|⟨hu, hm⟩
  · subst x
    rw [add_zero]
    exact .inr (.inr ⟨.inl h.one, fun y hy => by simpa using hy⟩)
  · exact .inr (.inr ⟨.inl hg.1.2, fun y hy => h.act_good hd hg hy⟩)
  by_cases hn : 1 + x = 0
  · exact .inl hn
  by_cases hh : UnitColour c d (1 + x)
  · refine .inr (.inr ⟨hh, fun y hy => ?_⟩)
    have he := h.unit_mul_good hd2 hh hn hy
    have ht := h.inv_act_good hd hy (hm y hy)
    have heq : 1 + (1 + x) * y = (1 + y) * (1 + (x * y)/(1 + y)) := by
      have := h.nsum hy.1.1
      field_simp; ring
    exact ⟨⟨fun h1 => he (.inl h1), by rw [heq, h.mul (h.nsum hy.1.1) (h.nsum ht.1.1), hy.1.2,
      ht.1.2, one_mul]⟩, fun h1 => he (.inr h1)⟩
  refine .inr (.inl ?_)
  by_contra hnot
  have ht := h.of_not_good hh hnot
  have hneg := h.good_neg hd ht
  have he := hm _ ht
  have heq : x * (1 + x)⁻¹ = 1 + -(1 + x)⁻¹ := by field_simp; ring
  exact he.1.1 (heq ▸ hneg.1.2)

include hd hd2 in
private theorem integral_valuation : ∃ A : ValuationSubring F, A ≠ ⊤ ∧
    ∀ x ∈ A.nonunits, IsSquare (1 + x) := by
  have hone : Integral c d 1 := .inr (.inr ⟨.inl h.one, fun y hy => by simpa using hy⟩)
  have hneg : Integral c d (-1) := by
    refine .inr (.inr ⟨.inl ((h.neg 1).trans h.one), fun y hy => ?_⟩)
    rw [neg_one_mul]; exact h.good_neg hd hy
  have hadd (a b : F) (ha : Integral c d a) (hb : Integral c d b) : Integral c d (a + b) := by
    by_cases ha0 : a = 0
    · rwa [ha0, zero_add]
    by_cases hb0 : b = 0
    · rwa [hb0, add_zero]
    rcases h.total hd hd2 (b / a) with hr|hr
    · have ht := h.mul_closed hd hd2 ha (h.add_one hd hd2 hr)
      rwa [mul_add, mul_one, mul_div_cancel₀ _ ha0] at ht
    · rw [inv_div] at hr
      have ht := h.mul_closed hd hd2 hb (h.add_one hd hd2 hr)
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hb0, add_comm] at ht
  let A : ValuationSubring F :=
    { carrier := {x | Integral c d x}
      zero_mem' := Or.inl rfl
      one_mem' := hone
      mul_mem' := fun ha hb => h.mul_closed hd hd2 ha hb
      neg_mem' := fun ha => by
        simpa only [Set.mem_ofPred_eq, neg_one_mul] using h.mul_closed hd hd2 hneg ha
      add_mem' := fun ha hb => hadd _ _ ha hb
      mem_or_inv_mem' := h.total hd hd2 }
  refine ⟨A, ?_, fun x hx => ?_⟩
  · obtain ⟨x, y, hx, hy, hne⟩ := h.many
    obtain ⟨z, hz⟩ : ∃ z, ¬ UnitColour c d z := by
      by_cases he : c x = d
      · exact ⟨y, fun hu => hu.elim hy (fun e => hne (he.trans e.symm))⟩
      · exact ⟨x, fun hu => hu.elim hx he⟩
    intro ht
    have hall (x : F) : Integral c d x := show x ∈ A by rw [ht]; trivial
    have hs (y : F) (hu : ¬ UnitColour c d y) : Small c y := by
      rcases hall y with h0|h1|h2
      · exact False.elim (hu (.inl (by rw [h0, h.zero])))
      · exact h1.1
      · exact False.elim (hu h2.1)
    have hh := hs z hz
    exact (h.inv_small hh.1).mp (hs _ (by unfold UnitColour at *; rwa [h.inv])) hh
  · rcases A.mem_nonunits_iff_or.mp hx with hx0|hi
    · rw [hx0, add_zero]; exact ⟨1, by simp⟩
    change ¬Integral c d x⁻¹ at hi
    apply h.square
    by_cases hu : UnitColour c d x
    · obtain ⟨y, z, hy, hz, rfl⟩ := h.factors hd2 hu hi
      have hny := h.good_neg hd hy
      have ht := h.inv_act_good hd hny (h.act_good hd hz hy)
      have he : 1 + y * z = (1 + -y) * (1 + ((1 + z) * y) / (1 + -y)) := by
        have hne := h.nsum hny.1.1
        field_simp; ring
      rw [he, h.mul (h.nsum hny.1.1) (h.nsum ht.1.1), hny.1.2, ht.1.2, one_mul]
    · have hg : Good c d x := Classical.byContradiction fun hn =>
        hi (.inr (.inl (h.of_not_good hu hn)))
      exact hg.1.2

private theorem valuation :
    ∃ A : ValuationSubring F, A ≠ ⊤ ∧ ∀ x ∈ A.nonunits, IsSquare (1 + x) := by
  by_cases he : ∃ u, Dominant c u
  · obtain ⟨u, hu⟩ := he
    exact h.integral_valuation (fun _ hv => h.dominant_unique hv hu) (h.sq u)
  · exact h.integral_valuation (d := 1) (fun x hx => (he ⟨x, hx⟩).elim) (one_mul _)

end RigidColour

private theorem nonunit_comap_equiv {M N : Type*} [Field M] [Field N] (e : M ≃+* N)
    (A : ValuationSubring N) (x : M) :
    x ∈ (A.comap e.toRingHom).nonunits ↔ e x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, ← map_inv₀, map_eq_zero_iff _ e.injective]
  rfl

section LocalSquares

private def SquareOpen {F : Type*} [Field F] (V : ValuationSubring F) : Prop :=
  ∃ d : F, d ≠ 0 ∧ V.valuation d ≤ 1 ∧ ∀ x : F, V.valuation x < V.valuation d → IsSquare (1 + x)

-- Two different places with open squares would make every nonzero element a square.
private theorem le_of_square_open {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {A B : ValuationSubring F} (hA0 : A ≠ ⊤) (hA : SquareOpen A) (hB : SquareOpen B) (hB' : B ≠ ⊤)
    {a : F} (ha : ¬ IsSquare a) : A ≤ B := by
  intro x hx
  by_contra hxb
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hx0 : x ≠ 0 := fun h => hxb (h ▸ B.zero_mem)
  obtain ⟨d, hd, hd1, hsq⟩ := hA
  obtain ⟨c, hc, -, hsq'⟩ := hB
  have ha' := (Valuation.ne_zero_iff A.valuation).mpr ha0
  obtain ⟨p, hp, hAp⟩ := exists_liesOverPrime hA0
  obtain ⟨q, hq, hBq⟩ := exists_liesOverPrime hB'
  have hp' : A.valuation (p : F) < 1 := A.mem_nonunits_iff.mp hAp
  have hx' : 1 < B.valuation x := by rwa [← not_le, B.valuation_le_one_iff]
  obtain ⟨m, hm⟩ := exists_pow_lt_valuation hp hAp hp' (div_ne_zero hd ha0)
  let r := (p : F) ^ m
  have hr : r ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation hq hBq
    (show B.valuation x⁻¹ < 1 by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx')
    (mul_ne_zero hc (mul_ne_zero ha0 (pow_ne_zero 2 hr)))
  let z := r * x ^ n
  have hz : z ≠ 0 := mul_ne_zero hr (pow_ne_zero n hx0)
  have h1 : A.valuation (a * z ^ 2) < A.valuation d := by
    have hle : A.valuation z ≤ A.valuation (p : F) ^ m := by
      unfold z r
      rw [map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le ((A.valuation_le_one_iff _).mpr hx))
    have hz1 := hle.trans (pow_le_one₀ zero_le hp'.le)
    rw [map_div₀, lt_div_iff₀ (zero_lt_iff.mpr ha')] at hm
    rw [map_mul, map_pow, mul_comm]
    have ht : A.valuation z ^ 2 ≤ A.valuation (p : F) ^ m := by
      rw [sq]; exact (mul_le_of_le_one_right' hz1).trans hle
    exact lt_of_le_of_lt (by gcongr) hm
  have h2 : B.valuation (a * z ^ 2)⁻¹ < B.valuation c := by
    have hle := pow_le_one₀ zero_le (show B.valuation x⁻¹ ≤ 1 by rw [map_inv₀]; exact
      (inv_lt_one_of_one_lt₀ hx').le) (n := n)
    have hle' : (B.valuation x⁻¹ ^ n) ^ 2 ≤ B.valuation x⁻¹ ^ n := by
      rw [sq]; exact mul_le_of_le_one_right' hle
    have hpos : 0 < B.valuation (a * r ^ 2) := zero_lt_iff.mpr
      ((Valuation.ne_zero_iff _).mpr (mul_ne_zero ha0 (pow_ne_zero _ hr)))
    have he : (a * z ^ 2)⁻¹ = (x⁻¹ ^ n) ^ 2 / (a * r ^ 2) := by
      unfold z; rw [inv_pow, inv_pow]; field_simp
    rw [he, map_div₀, div_lt_iff₀ hpos, map_pow, map_pow]
    rw [map_mul B.valuation c] at hn
    exact hle'.trans_lt hn
  have hnz : 1 + a * z ^ 2 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he, Valuation.map_neg, map_one] at h1
    exact h1.not_ge hd1
  obtain ⟨u, hu⟩ := hsq _ h1
  obtain ⟨v, hv⟩ := hsq' _ h2
  have heq : 1 + a * z ^ 2 = (1 + (a * z ^ 2)⁻¹) * (a * z ^ 2) := by
    rw [add_mul, one_mul, inv_mul_cancel₀ (mul_ne_zero ha0 (pow_ne_zero _ hz)), add_comm]
  rw [hu, hv] at heq
  have hv0 : v ≠ 0 := by intro he; apply hnz; rw [hu, heq, he]; ring
  exact ha ⟨u / (v * z), by field_simp; linear_combination -heq⟩

end LocalSquares

private def PrincipalSquares {F : Type*} [Field F] (V : ValuationSubring F) : Prop :=
  ∀ x ∈ V.nonunits, IsSquare (1 + x)

private theorem principal_open {F : Type*} [Field F] {V : ValuationSubring F}
    (h : PrincipalSquares V) : SquareOpen V :=
  ⟨1, one_ne_zero, by simp, fun x hx => h x (V.mem_nonunits_iff.mpr (by simpa using hx))⟩

private theorem valuation_invariant {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {V : ValuationSubring F} (hV : V ≠ ⊤) (hs : PrincipalSquares V) {a : F} (ha : ¬ IsSquare a)
    (e : F ≃+* F) (x : F) : x ∈ V.nonunits ↔ e x ∈ V.nonunits := by
  let W := V.comap e.toRingHom
  have hw : W ≠ ⊤ := by
    intro he
    apply hV
    rw [eq_top_iff]
    intro b _
    obtain ⟨b, rfl⟩ := e.surjective b
    change b ∈ W
    rw [he]; trivial
  have hsw : PrincipalSquares W := by
    intro b hb
    have h1 := hs _ ((nonunit_comap_equiv e V b).mp hb)
    simpa using h1.map e.symm.toRingHom
  have he : V = W := le_antisymm
    (le_of_square_open hV (principal_open hs) (principal_open hsw) hw ha)
    (le_of_square_open hw (principal_open hsw) (principal_open hs) hV ha)
  exact (congrArg (fun U : ValuationSubring F => x ∈ U.nonunits) he).to_iff.trans
    (nonunit_comap_equiv e V x)

-- Of two opposite square roots of a sufficiently small perturbation of 1, one is close to 1.
private theorem descends_root {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {V : ValuationSubring F} (hV : V ≠ ⊤) (hs : PrincipalSquares V) {a : F} (ha : ¬ IsSquare a)
    (e : F ≃+* F) {x : F} (hx : V.valuation (x ^ 2 - 1) < V.valuation 4)
    (he : e (x ^ 2) = x ^ 2) : e x = x := by
  rw [map_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact he
  have h2 : 0 < V.valuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hiff : V.valuation (x - 1) < V.valuation 2 ↔ V.valuation (x + 1) < V.valuation 2 := by
    have h := valuation_invariant hV hs ha e ((x - 1)/2)
    rw [V.mem_nonunits_iff, V.mem_nonunits_iff, map_div₀, map_div₀ e, map_sub e,
      map_one, map_ofNat e,
      he, show -x - 1 = -(x + 1) by ring, map_div₀, Valuation.map_neg, div_lt_one₀ h2,
      div_lt_one₀ h2] at h
    exact h
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, show (4 : F) = 2 * 2 by norm_num, map_mul,
    map_mul] at hx
  by_cases h : V.valuation (x - 1) < V.valuation 2
  · have hlt := (V.valuation.map_sub _ _).trans_lt (max_lt (hiff.mp h) h)
    rw [show x + 1-(x - 1) = 2 by ring] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hn := not_lt.mp h
    have hn' := not_lt.mp (hiff.not.mp h)
    exact (hx.not_ge (by gcongr)).elim

private theorem open_of_descent {F L : Type*} [Field F] [Field L] [CharZero L] [CharZero F]
    [Algebra.IsAlgebraic ℚ L] (i : F →+* L) {V : ValuationSubring L} (hV : V ≠ ⊤)
    (hs : PrincipalSquares V) {a : L} (ha : ¬ IsSquare a)
    (hd : ∀ x : L, (∀ e : L ≃+* L, (∀ y : F, e (i y) = i y) → e x = x) → ∃ y, i y = x) :
    SquareOpen (V.comap i) := by
  let U := V.comap i
  have hmem (x : F) : x ∈ U.nonunits ↔ i x ∈ V.nonunits := by
    rw [U.mem_nonunits_iff_or, V.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀,
      map_eq_zero_iff _ i.injective]
  have hn : (4 : F) ≠ 0 := by norm_num
  have hn' : (4 : L) ≠ 0 := by norm_num
  have hu : U.valuation 4 ≤ 1 := (U.valuation_le_one_iff _).mpr (by norm_num)
  refine ⟨4, hn, hu, fun x hx => ?_⟩
  have hl : V.valuation (i x) < V.valuation 4 := by
    have h := (hmem (x/4)).mp (U.mem_nonunits_iff.mpr (by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hn))]; exact hx))
    rwa [V.mem_nonunits_iff, map_div₀ i, map_ofNat, map_div₀,
      div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hn'))] at h
  obtain ⟨z, hz⟩ := hs _ ((hmem x).mp (U.mem_nonunits_iff.mpr (hx.trans_le hu)))
  rw [← sq] at hz
  obtain ⟨y, rfl⟩ := hd z (fun e he => descends_root hV hs ha e (by rwa [← hz, add_sub_cancel_left])
    (by rw [← hz, map_add, map_one, he]))
  exact ⟨y, i.injective (by rw [map_add, map_one, map_mul, ← sq, hz])⟩

section FixedValuation
open IntermediateField
variable {K E : Type*} [Field K] [Field E] [NumberField K] [Algebra K E] [IsSepClosure K E]

omit [NumberField K] [IsSepClosure K E] in
private theorem fixed_equiv {J : Subgroup Gal(E/K)} {g : Gal(E/K)}
    (hg : g ∈ Subgroup.normalizer J) :
    ∃ e : IntermediateField.fixedField J ≃+* IntermediateField.fixedField J,
      ∀ x, (e x : E) = g x := by
  let F := IntermediateField.fixedField J
  have hmem (k : Gal(E/K)) (hk : k ∈ Subgroup.normalizer J) (x : F) : k x ∈ F := by
    unfold F
    rw [IntermediateField.mem_fixedField_iff]
    intro u hu
    have hk' : k⁻¹ * u * k ∈ J := by
      simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hk) u).mp hu
    have h := (IntermediateField.mem_fixedField_iff _ _).mp x.2 _ hk'
    have ht := congrArg k h
    rwa [← AlgEquiv.mul_apply, show k * (k⁻¹ * u * k) = u * k by group, AlgEquiv.mul_apply] at ht
  let e : F ≃+* F :=
    { toFun := fun x => ⟨g x, hmem g hg x⟩
      invFun := fun x => ⟨g⁻¹ x, hmem _ (Subgroup.inv_mem _ hg) x⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul g (x : E) y)
      map_add' := fun x y => Subtype.ext (map_add g (x : E) y) }
  exact ⟨e, fun _ => rfl⟩

private theorem val_stable {J : Subgroup Gal(E/K)} {g : Gal(E/K)}
    (hg : g ∈ Subgroup.normalizer J) (V : ValuationSubring (IntermediateField.fixedField J))
    (hv : V ≠ ⊤) (hs : PrincipalSquares V) (hn : ∃ a : IntermediateField.fixedField J, ¬ IsSquare a)
    (x : IntermediateField.fixedField J) (hx : x ∈ V) :
    ∃ y : IntermediateField.fixedField J, y ∈ V ∧ (y : E) = g x := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : Algebra.IsAlgebraic ℚ (IntermediateField.fixedField J) :=
    Algebra.IsAlgebraic.trans ℚ K (IntermediateField.fixedField J)
  obtain ⟨e, he⟩ := fixed_equiv hg
  obtain ⟨a, ha⟩ := hn
  refine ⟨e x, ?_, he x⟩
  by_contra hne
  have h : (e x)⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (.inr hne)
  rw [← map_inv₀, ← valuation_invariant hv hs ha e, V.inv_mem_nonunits_iff] at h
  rcases h with h | h
  · exact hne (by rw [h, map_zero]; exact V.zero_mem)
  exact h hx

private theorem val_compatible {I J : Subgroup Gal(E/K)} (hji : J ≤ I)
    (hnorm : I ≤ Subgroup.normalizer J)
    (V : ValuationSubring (IntermediateField.fixedField I))
    (W : ValuationSubring (IntermediateField.fixedField J))
    (hv : V ≠ ⊤) (hw : W ≠ ⊤) (hsv : PrincipalSquares V) (hsw : PrincipalSquares W)
    (hnv : ∃ a : IntermediateField.fixedField I, ¬ IsSquare a)
    (hnw : ∃ a : IntermediateField.fixedField J, ¬ IsSquare a) :
    ∃ i : IntermediateField.fixedField I →+* IntermediateField.fixedField J,
      (∀ x, (i x : E) = x) ∧ V = W.comap i := by
  let F := IntermediateField.fixedField I
  let L := IntermediateField.fixedField J
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ K F
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hle : F ≤ L := fun x hx => (IntermediateField.mem_fixedField_iff _ _).mpr
    fun g hg => (IntermediateField.mem_fixedField_iff _ _).mp hx g (hji hg)
  let i := (IntermediateField.inclusion hle).toRingHom
  obtain ⟨a, ha⟩ := hnv
  obtain ⟨b, hb⟩ := hnw
  have hwi : W.comap i ≠ ⊤ := by
    obtain ⟨p, hp, hpW⟩ := exists_liesOverPrime hw
    intro h
    have hh : (p : F)⁻¹ ∈ W.comap i := by rw [h]; trivial
    rw [ValuationSubring.mem_comap, map_inv₀, map_natCast] at hh
    exact (W.mem_nonunits_iff_or.mp hpW).elim (Nat.cast_ne_zero.mpr hp.ne_zero) (fun h => h hh)
  have ho : SquareOpen (W.comap i) := by
    refine open_of_descent i hw hsw hb ?_
    intro x hx
    suffices h : (x : E) ∈ F from ⟨⟨x, h⟩, rfl⟩
    unfold F
    rw [IntermediateField.mem_fixedField_iff]
    intro u hu
    obtain ⟨e, he⟩ := fixed_equiv (hnorm hu)
    have hh (y : F) : e (i y) = i y := by
      apply Subtype.ext
      rw [he]
      exact (IntermediateField.mem_fixedField_iff _ _).mp y.2 u hu
    exact (he x).symm.trans (congrArg Subtype.val (hx e hh))
  exact ⟨i, fun _ => rfl, le_antisymm (le_of_square_open hv (principal_open hsv) ho hwi ha)
    (le_of_square_open hwi ho (principal_open hsv) hv ha)⟩
end FixedValuation

section DirectedValuations
variable {K E : Type*} [Field K] [Field E] [NumberField K] [Algebra K E] [IsSepClosure K E]

-- Compatible places on a directed family of fixed fields define one place of the union.
private theorem fixed_place_of_rigidity {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (H : Subgroup Gal(E/K)) (U : ι → Subgroup Gal(E/K)) (hanti : Antitone U)
    (hle : ∀ i, U i ≤ H) (hnorm : ∀ i, H ≤ Subgroup.normalizer (U i))
    (hcover : ∀ x : E, ∃ i, x ∈ IntermediateField.fixedField (U i))
    (hr : ∀ i, ∃ V : ValuationSubring (IntermediateField.fixedField (U i)), V ≠ ⊤ ∧
      PrincipalSquares V ∧ ∃ a : IntermediateField.fixedField (U i), ¬ IsSquare a) :
    ∃ B : ValuationSubring E, B ≠ ⊤ ∧ H ≤ B.decompositionSubgroup K := by
  classical
  let F (i : ι) := IntermediateField.fixedField (U i)
  choose V hv hs hn using hr
  have hcomp (i j : ι) (h : i ≤ j) (x : F i) :
      ∃ y : F j, (y : E) = x ∧ (x ∈ V i ↔ y ∈ V j) := by
    obtain ⟨t, ht, ht'⟩ := val_compatible (hanti h) ((hle i).trans (hnorm j)) (V i) (V j)
      (hv i) (hv j) (hs i) (hs j) (hn i) (hn j)
    exact ⟨t x, ht x, by rw [ht']; rfl⟩
  let O : Set E := {x | ∃ i, ∃ y : F i, y ∈ V i ∧ (y : E) = x}
  have hO (i : ι) (y : F i) : (y : E) ∈ O ↔ y ∈ V i := by
    constructor
    · rintro ⟨j, z, hz, he⟩
      obtain ⟨u, hu, hu'⟩ := hcomp i (i ⊔ j) le_sup_left y
      obtain ⟨w, hw, hw'⟩ := hcomp j (i ⊔ j) le_sup_right z
      have heq : u = w := Subtype.ext (hu.trans (he.symm.trans hw.symm))
      rw [hu', heq]; exact hw'.mp hz
    · exact fun h => ⟨i, y, h, rfl⟩
  have hbin {x y : E} (hx : x ∈ O) (hy : y ∈ O) : x + y ∈ O ∧ x * y ∈ O := by
    obtain ⟨i, x, hx, rfl⟩ := hx
    obtain ⟨j, y, hy, rfl⟩ := hy
    obtain ⟨u, hu, hu'⟩ := hcomp i (i ⊔ j) le_sup_left x
    obtain ⟨w, hw, hw'⟩ := hcomp j (i ⊔ j) le_sup_right y
    rw [← hu, ← hw]
    exact ⟨(hO _ (u + w)).mpr ((V (i ⊔ j)).add_mem _ _ (hu'.mp hx) (hw'.mp hy)),
      (hO _ (u * w)).mpr ((V (i ⊔ j)).mul_mem _ _ (hu'.mp hx) (hw'.mp hy))⟩
  let i₀ : ι := Classical.arbitrary _
  let B : ValuationSubring E :=
    { carrier := O
      one_mem' := (hO i₀ 1).mpr (V i₀).one_mem
      zero_mem' := (hO i₀ 0).mpr (V i₀).zero_mem
      add_mem' := fun hx hy => (hbin hx hy).1
      mul_mem' := fun hx hy => (hbin hx hy).2
      neg_mem' := by
        rintro _ ⟨i, y, hy, rfl⟩
        exact (hO i (-y)).mpr ((V i).neg_mem _ hy)
      mem_or_inv_mem' := by
        intro x
        obtain ⟨i, hi⟩ := hcover x
        let y : F i := ⟨x, hi⟩
        exact ((V i).mem_or_inv_mem y).imp (hO i y).mpr (hO i y⁻¹).mpr }
  have hm (g : Gal(E/K)) (hg : g ∈ H) (x : E) (hx : x ∈ O) : g x ∈ O := by
    obtain ⟨i, y, hy, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := val_stable (hnorm i hg) (V i) (hv i) (hs i) (hn i) y hy
    exact ⟨i, z, hz, he⟩
  refine ⟨B, fun he => hv i₀ ?_, fun g hg => MulAction.mem_stabilizer_iff.mpr ?_⟩
  · rw [eq_top_iff]
    intro y _
    apply (hO i₀ y).mp
    change (y : E) ∈ B
    rw [he]; trivial
  · ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    refine ⟨fun h => ?_, hm g⁻¹ (H.inv_mem hg) x⟩
    change x ∈ O
    simpa only [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] using hm g hg _ h
end DirectedValuations

open scoped Topology
open FrobeniusDensity Filter NumberField

section Split
variable (L : Type*) [Field L] [NumberField L]

-- The logarithmic singularity excludes a finite set of degree-one primes.
private theorem exists_degree_one_prime (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ degOneCount L p ≠ 0 := by
  by_contra! h
  obtain ⟨C, -, hC⟩ := (degOneSum_add_log_isBigO L (Finset.range (N + 1))).exists_pos
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
        ((continuousAt_id (x := (1 : ℝ))).sub_const (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
  obtain ⟨s, hs, hs'⟩ := (hC.bound.and ((Real.tendsto_log_nhdsGT_zero.comp ht).eventually
    (eventually_lt_atBot (-C)))).exists
  have hz (p : ℕ) : (if p ∈ Finset.range (N + 1) then 0 else (degOneCount L p : ℝ)) = 0 := by
    by_cases hp : p.Prime
    · split
      · rfl
      · rename_i he
        rw [Finset.mem_range] at he
        simp [h p hp (by omega)]
    · simp [degOneCount_of_not_prime L hp]
  simp only [hz, zero_mul, tsum_zero, zero_add, Real.norm_eq_abs, abs_one, mul_one] at hs
  change Real.log (s - 1) < -C at hs'
  linarith [neg_le_abs (Real.log (s - 1))]

variable [IsGalois ℚ L]

private theorem split_prime_of_degree_one {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr L) (hd : degOneCount L p ≠ 0) :
    (ratPrimeIdeal p).ramificationIdxIn (𝓞 L) = 1 ∧ (ratPrimeIdeal p).inertiaDegIn (𝓞 L) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [degOneCount_of_prime L hp] at hd
  obtain ⟨P, ⟨hP, hPp⟩, hcard⟩ := Set.nonempty_of_ncard_ne_zero hd
  have hun := (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) (Nat.prime_iff_prime_int.mp hp)).mp hdisc
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hun
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (ratPrimeIdeal p) P Gal(L/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg (ratPrimeIdeal p) P Gal(L/ℚ)]
  refine ⟨hun P hPp, ?_⟩
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P,
    Int.natAbs_natCast] at hcard
  exact Nat.pow_right_injective hp.one_lt (hcard.trans (pow_one p).symm)

private def SplitAt (p : ℕ) : Prop :=
  ∀ P ∈ (ratPrimeIdeal p).primesOver (𝓞 L), ∀ g : Gal(L/ℚ), g • P = P → g = 1

private theorem split_of_degree_one {p : ℕ} (hp : p.Prime) (hdisc : ¬ (p : ℤ) ∣ discr L)
    (hd : degOneCount L p ≠ 0) : SplitAt L p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨he, hf⟩ := split_prime_of_degree_one L hp hdisc hd
  rintro P ⟨hP, hPp⟩ g hg
  have : (ratPrimeIdeal p).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible).isPrime
  have hcard := Ideal.card_stabilizer_eq (G := Gal(L/ℚ)) (ratPrimeIdeal p) P
  rw [he, hf, mul_one] at hcard
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩ : MulAction.stabilizer Gal(L/ℚ) P) 1)

private theorem exists_split_prime (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N < p ∧ SplitAt L p := by
  obtain ⟨p, hp, hN, hd⟩ := exists_degree_one_prime L (max N (discr L).natAbs)
  have : Fact p.Prime := ⟨hp⟩
  have hdisc : ¬ (p : ℤ) ∣ discr L := fun h => not_le.mpr (max_lt_iff.mp hN).2
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) (Int.natCast_dvd.mp h))
  exact ⟨p, hp, (max_lt_iff.mp hN).1, split_of_degree_one L hp hdisc hd⟩
end Split

section Centers
variable {L E : Type*} [Field L] [NumberField L] [Field E]

private theorem mem_place (A : ValuationSubring E) {x : E} (hx : IsIntegral ℤ x) : x ∈ A := by
  have hi : IsIntegral A x := hx.map_of_comp_eq (Int.castRingHom A) (RingHom.id E)
    (by ext n; simp)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := E)).mp hi
  rw [← hy]
  exact y.2

private noncomputable def placeMap (A : ValuationSubring E) (t : L →+* E) : 𝓞 L →+* A where
  toFun a := ⟨t a, mem_place A (a.isIntegral_coe.map (t.toIntAlgHom))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

private noncomputable def placeIdeal (A : ValuationSubring E) (t : L →+* E) : Ideal (𝓞 L) :=
  Ideal.comap (placeMap A t) (IsLocalRing.maximalIdeal A)

omit [NumberField L] in
private theorem mem_placeIdeal (A : ValuationSubring E) (t : L →+* E) (a : 𝓞 L) :
    a ∈ placeIdeal A t ↔ t a ∈ A.nonunits := by
  rw [placeIdeal, Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

omit [NumberField L] in
private theorem placeIdeal_over {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) (t : L →+* E) :
      placeIdeal A t ∈ (ratPrimeIdeal p).primesOver (𝓞 L) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmax : (ratPrimeIdeal p).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hP : (placeIdeal A t).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hP, ⟨hmax.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_⟩⟩
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ placeIdeal A t
  rw [mem_placeIdeal]
  simpa using (show (p : E) ∈ A.nonunits from ha)

private theorem placeIdeal_injective [CharZero E] [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (hs : SplitAt L p) {A : ValuationSubring E} (ha : A.LiesOverPrime p) :
    Function.Injective (placeIdeal (L := L) A) := by
  intro t u h
  let : Algebra L E := u.toAlgebra
  let g := Normal.algHomEquivAut ℚ E L t.toRatAlgHom
  have hgu (a : L) : u (g a) = t a := by
    change algebraMap L E (g a) = t.toRatAlgHom a
    exact DFunLike.congr_fun ((Normal.algHomEquivAut ℚ E L).symm_apply_apply t.toRatAlgHom) a
  have hg : g • placeIdeal A u = placeIdeal A u := by
    ext a
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    nth_rw 1 [← h]
    rw [mem_placeIdeal, mem_placeIdeal, ← hgu]
    change u (g (g⁻¹ (a : L))) ∈ A.nonunits ↔ _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h1 := hs _ (placeIdeal_over hp ha u) g hg
  ext a
  rw [← hgu, h1]
  rfl

private theorem fixes_of_split [CharZero E] [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (hs : SplitAt L p) {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    {K : Type*} [Field K] [Algebra K E] {z : Gal(E/K)} (hz : z ∈ A.decompositionSubgroup K)
    (t : L →+* E) (a : L) : z (t a) = t a := by
  have h : placeIdeal A (z.toRingEquiv.toRingHom.comp t) = placeIdeal A t := by
    ext r
    rw [mem_placeIdeal, mem_placeIdeal, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_nonunits_iff_or]
    change z (t r) = 0 ∨ (z (t r))⁻¹ ∉ A ↔ _
    rw [map_eq_zero_iff _ z.injective, ← map_inv₀]
    have hA := MulAction.mem_stabilizer_iff.mp hz
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := z) (S := A) (x := (t r)⁻¹), hA,
      AlgEquiv.smul_def]
  exact DFunLike.congr_fun (placeIdeal_injective hp hs ha h) a
end Centers

section Marks
open IsLocalRing
variable {L E : Type*} [Field L] [NumberField L] [Field E]

-- Prescribe one residue at a chosen prime and 1 at all other primes in two rational fibres.
private theorem crt_mark {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P : Ideal (𝓞 L)} (hP : P ∈ (ratPrimeIdeal p).primesOver (𝓞 L)) (n : ℕ) :
    ∃ a : 𝓞 L, a - n ∈ P ∧
      (∀ Q ∈ (ratPrimeIdeal p).primesOver (𝓞 L), Q ≠ P → a - 1 ∈ Q) ∧
      ∀ Q ∈ (ratPrimeIdeal q).primesOver (𝓞 L), a - 1 ∈ Q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpM : (ratPrimeIdeal p).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hqM : (ratPrimeIdeal q).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  let U := (ratPrimeIdeal p).primesOver (𝓞 L) ∪ (ratPrimeIdeal q).primesOver (𝓞 L)
  have hfin : U.Finite := (Set.toFinite _).union (Set.toFinite _)
  have := hfin.to_subtype
  have hmax (Q : U) : Q.val.IsMaximal := by
    rcases Q.property with h | h
    · exact Ideal.primesOver.isMaximal (⟨Q.val, h⟩ : (ratPrimeIdeal p).primesOver (𝓞 L))
    · exact Ideal.primesOver.isMaximal (⟨Q.val, h⟩ : (ratPrimeIdeal q).primesOver (𝓞 L))
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := fun Q : U => Q.val)
    (fun i j hij => Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h)))
    (fun Q => Ideal.Quotient.mk Q.val (if Q.val = P then (n : 𝓞 L) else 1))
  have he (Q : Ideal (𝓞 L)) (hQ : Q ∈ U) : a - (if Q = P then (n : 𝓞 L) else 1) ∈ Q :=
    Ideal.Quotient.eq.mp (ha ⟨Q, hQ⟩)
  refine ⟨a, by simpa using he P (Or.inl hP), fun Q hQ hn => by
    simpa [hn] using he Q (Or.inl hQ), fun Q hQ => ?_⟩
  have hn : Q ≠ P := by
    rintro rfl
    have heq : ratPrimeIdeal p = ratPrimeIdeal q := hP.2.over.trans hQ.2.over.symm
    have hd : (p : ℤ) ∣ q := by
      apply Ideal.mem_span_singleton.mp
      change (q : ℤ) ∈ ratPrimeIdeal p
      rw [heq]; exact Ideal.mem_span_singleton_self _
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hd))
  simpa [hn] using he Q (Or.inr hQ)

private theorem fixed_root_of_residue_one {K : Type*} [Field K] [Algebra K E]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    {z : Gal(E/K)} (hz : z ∈ A.decompositionSubgroup K) {x : E}
    (hfix : z (x ^ 2) = x ^ 2) (hx : x ^ 2 - 1 ∈ A.nonunits) : z x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  have hm : x ∈ A := by
    rw [← A.valuation_le_one_iff]
    have h := A.mem_nonunits_iff.mp hx
    have h1 : A.valuation (x ^ 2) ≤ 1 := by
      simpa using (A.valuation.map_add (x ^ 2 - 1) 1).trans (max_le h.le (by simp))
    rw [map_pow] at h1
    exact le_of_not_gt fun h => (one_lt_pow₀ h two_ne_zero).not_ge h1
  let a : A := ⟨x, hm⟩
  have hres : residue A a ^ 2 = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (residue A), ← map_sub, residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    exact hx
  have hres' : (⟨z, hz⟩ : A.decompositionSubgroup K) • residue A a = residue A a := by
    rcases sq_eq_one_iff.mp hres with h | h <;> simp [h]
  rw [map_pow] at hfix
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfix with h | h
  · exact h
  · have hneg : (⟨z, hz⟩ : A.decompositionSubgroup K) • a = -a := Subtype.ext h
    have he : residue A (-a) = residue A a := by rw [← hneg]; exact hres'
    rw [map_neg] at he
    have hh : (2 : ResidueField A) * residue A a = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact he
    have ht : (2 : ResidueField A) ≠ 0 := by
      have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt two_pos hp2
      exact_mod_cast (CharP.cast_eq_zero_iff (ResidueField A) p 2).not.mpr this
    rw [(mul_eq_zero.mp hh).resolve_left ht] at hres
    simp at hres

private theorem nonfixed_root_of_frob {p : ℕ} (hp : p.Prime)
    {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    {K : Type*} [Field K] [Algebra K E] {z : Gal(E/K)} (hz : A.IsFrobeniusAt z p)
    {x : E} (hm : x ∈ A) {n : ℕ} (hn : ¬ IsSquare (n : ZMod p)) (hx : x ^ 2 - n ∈ A.nonunits) :
    z x ≠ x := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  let a : A := ⟨x, hm⟩
  have hres : residue A a ^ 2 = n := by
    rw [← map_pow, ← sub_eq_zero, ← map_natCast (residue A), ← map_sub, residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    exact hx
  obtain ⟨hz, hz'⟩ := hz
  have hfix : (⟨z, hz⟩ : A.decompositionSubgroup K) • a = a := Subtype.ext h
  have hpow : residue A a ^ p = residue A a := by
    rw [← hz', ← hfix]
    exact congrArg (fun v : A => residue A v) (congrArg (fun v : A =>
      (⟨z, hz⟩ : A.decompositionSubgroup K) • v) hfix)
  let f := ZMod.castHom (dvd_refl p) (ResidueField A)
  have hr : residue A a ∈ f.fieldRange := by
    rw [show f = ZMod.castHom (dvd_refl p) (ResidueField A) from rfl,
      ZMod.fieldRange_castHom_eq_bot p]
    exact (Subfield.mem_bot_iff_pow_eq_self _ p).mpr hpow
  obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp hr
  apply hn
  refine ⟨c, f.injective ?_⟩
  rw [map_mul, hc, map_natCast, ← sq, hres]
end Marks

section SplitFrobenius

private theorem pullback_split_frob {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    (L : IntermediateField ℚ E) [NumberField L] [IsGalois ℚ L]
    (hL : ∀ a : K, algebraMap K E a ∈ L) {p : ℕ} (hp : p.Prime) (hs : SplitAt L p)
    {B : ValuationSubring (AlgebraicClosure ℚ)} (hb : B.LiesOverPrime p)
    {f : Gal(AlgebraicClosure ℚ/ℚ)} (hf : B.IsFrobeniusAt f p) (e : E ≃+* AlgebraicClosure ℚ) :
    let A := B.comap e.toRingHom
    ∃ z : Gal(E/K), A ≠ ⊤ ∧ A.LiesOverPrime p ∧ z ∈ A.decompositionSubgroup K ∧
      ∀ x : E, e (z x) = f (e x) := by
  let A := B.comap e.toRingHom
  have ha : A.LiesOverPrime p := (nonunit_comap_equiv e B _).mpr (by
    rw [map_natCast]; exact hb)
  have hA : A ≠ ⊤ := by
    intro h
    have hn := (A.mem_nonunits_iff_or).mp ha
    rw [h] at hn
    exact hn.elim (Nat.cast_ne_zero.mpr hp.ne_zero) (fun h => h (by simp))
  let r := (e.trans f.toRingEquiv).trans e.symm
  have hr (x : E) : e (r x) = f (e x) := e.apply_symm_apply _
  let z : Gal(E/K) := AlgEquiv.ofRingEquiv (f := r) (by
    intro a
    apply e.injective
    rw [hr]
    exact fixes_of_split hp hs hb hf.mem_decompositionSubgroup
      (e.toRingHom.comp (algebraMap L E)) ⟨algebraMap K E a, hL a⟩)
  have he (x : E) : e (z x) = f (e x) := hr x
  have hz : z ∈ A.decompositionSubgroup K := by
    have hB := MulAction.mem_stabilizer_iff.mp hf.mem_decompositionSubgroup
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change e (z⁻¹ x) ∈ B ↔ e x ∈ B
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := f), hB, AlgEquiv.smul_def,
      ← he, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  exact ⟨z, hA, ha, hz, he⟩

private theorem exists_split_frob {K E : Type*} [Field K] [Field E] [NumberField K]
    [Algebra K E] [IsSepClosure K E] [CharZero E]
    (L : IntermediateField ℚ E) [NumberField L] [IsGalois ℚ L]
    (hL : ∀ a : K, algebraMap K E a ∈ L) {p : ℕ} (hp : p.Prime) (hs : SplitAt L p) :
    ∃ (A : ValuationSubring E) (z : Gal(E/K)), A ≠ ⊤ ∧ A.LiesOverPrime p ∧
      z ∈ A.decompositionSubgroup K ∧ ∀ x : E, IsIntegral ℤ x → ∀ n : ℕ,
        ¬ IsSquare (n : ZMod p) → x ^ 2 - n ∈ A.nonunits → z x ≠ x := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  let e := (IsAlgClosure.equiv ℚ E (AlgebraicClosure ℚ)).toRingEquiv
  obtain ⟨B, hb, f, hf⟩ := ValuationSubring.exists_isFrobeniusAt_rat p hp
  let A := B.comap e.toRingHom
  obtain ⟨z, hA, ha, hz, he⟩ := pullback_split_frob L hL hp hs hb hf e
  refine ⟨A, z, hA, ha, hz, fun x hx n hn hxn hm => ?_⟩
  have hm' : e x ∈ B := mem_place B (hx.map e.toRingHom.toIntAlgHom)
  have hx' := (nonunit_comap_equiv e B _).mp hxn
  rw [map_sub, map_pow, map_natCast] at hx'
  exact nonfixed_root_of_frob hp hb hf hm' hn hx' ((he x).symm.trans (congrArg e hm))

end SplitFrobenius

section SingleMarker
variable {F M K : Type*} [Field F] [Field M] [Field K] [NumberField F] [IsGalois ℚ F]
  [Algebra K M] [CharZero M]

private theorem marker_fixed {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : SplitAt F p)
    {A : ValuationSubring M} (ha : A.LiesOverPrime p) {z : Gal(M/K)}
    (hz : z ∈ A.decompositionSubgroup K) (t : F →+* M) {a : 𝓞 F} {x : M}
    (hx : x ^ 2 = t (a : F)) (h : a - 1 ∈ placeIdeal A t) : z x = x := by
  refine fixed_root_of_residue_one hp hp2 ha hz ?_ ?_
  · rw [hx]; exact fixes_of_split hp hs ha hz t a
  · rw [hx]
    rw [mem_placeIdeal] at h
    simpa using h

open scoped Classical in
private theorem exists_marker {E : Type*} [Field E] [CharZero E] [IsAlgClosed M]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    (hs : SplitAt F p) (hs' : SplitAt F q) (i : F →+* M)
    {A : ValuationSubring M} (ha : A.LiesOverPrime p) {z : Gal(M/K)}
    (hz : z ∈ A.decompositionSubgroup K) (hf : ∀ x : M, IsIntegral ℤ x → ∀ n : ℕ,
      ¬ IsSquare (n : ZMod p) → x ^ 2 - n ∈ A.nonunits → z x ≠ x) :
    ∃ x : M, z x ≠ x ∧
      (∀ t : M ≃+* M, z (t x) = if t.toRingHom.comp i = i then -(t x) else t x) ∧
      (∀ (C : ValuationSubring M), C.LiesOverPrime q → ∀ y ∈ C.decompositionSubgroup K,
        ∀ t : M ≃+* M, y (t x) = t x) ∧
      ∀ (B : ValuationSubring E), B.LiesOverPrime p → ∀ w : E ≃+* E,
        (∀ b : E, b ∈ B ↔ w b ∈ B) → ∀ t u : M ≃+* E, w (t x) ≠ t x → w (u x) ≠ u x →
        t.toRingHom.comp i = u.toRingHom.comp i := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨a, ha₀, ha₁, ha₂⟩ := crt_mark hp hq hpq (placeIdeal_over hp ha i) c.val
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (i (a : F)) two_pos
  have hi : IsIntegral ℤ x := IsIntegral.of_pow two_pos (hx.symm ▸
    (show IsIntegral ℤ (i (a : F)) from a.isIntegral_coe.map i.toIntAlgHom))
  have hm : z x ≠ x := by
    refine hf x hi c.val (by simpa using hc) ?_
    rw [hx]
    rw [mem_placeIdeal] at ha₀
    change i ((a - (c.val : 𝓞 F) : 𝓞 F) : F) ∈ A.nonunits at ha₀
    push_cast at ha₀
    rw [map_sub, map_natCast] at ha₀
    exact ha₀
  have hneg : z x = -x := by
    have h : z (x ^ 2) = x ^ 2 := by rw [hx]; exact fixes_of_split hp hs ha hz i a
    rw [map_pow] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hm
  refine ⟨x, hm, fun t => ?_, fun C hC y hy t => ?_, fun B hB w hw t u ht hu => ?_⟩
  · split
    next h =>
      have he : (t x) ^ 2 = x ^ 2 := by
        rw [← map_pow, hx]; exact DFunLike.congr_fun h (a : F)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> simp [h, hneg]
    next h =>
      apply marker_fixed hp hp2 hs ha hz (t.toRingHom.comp i) (a := a) (by rw [← map_pow, hx]; rfl)
      exact ha₁ _ (placeIdeal_over hp ha _) (fun he => h (placeIdeal_injective hp hs ha he))
  · exact marker_fixed hq hq2 hs' hC hy (t.toRingHom.comp i) (a := a)
      (by rw [← map_pow, hx]; rfl) (ha₂ _ (placeIdeal_over hq hC _))
  · let w' := w.toRatAlgEquiv
    have hw' : w' ∈ B.decompositionSubgroup ℚ := by
      refine MulAction.mem_stabilizer_iff.mpr ?_
      ext b
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
      change w.symm b ∈ B ↔ b ∈ B
      rw [hw (w.symm b), RingEquiv.apply_symm_apply]
    have hd (v : M ≃+* E) (hv : w (v x) ≠ v x) :
      placeIdeal B (v.toRingHom.comp i) = placeIdeal A i := by
      by_contra h
      exact hv (marker_fixed hp hp2 hs hB hw' (v.toRingHom.comp i) (a := a)
        (by rw [← map_pow, hx]; rfl) (ha₁ _ (placeIdeal_over hp hB _) h))
    exact placeIdeal_injective hp hs hB ((hd t ht).trans (hd u hu).symm)
end SingleMarker

section NormalFields

private theorem conjugate_fixes_iff {E : Type*} [Field E] [CharZero E]
    (L : IntermediateField ℚ E) [Normal ℚ L] (g t : E ≃+* E) :
    ((g.trans t).trans g.symm).toRingHom.comp (algebraMap L E) = algebraMap L E ↔
      t.toRingHom.comp (algebraMap L E) = algebraMap L E := by
  have mem (v : E ≃+* E) (a : L) : v a ∈ L := by
    exact (AlgEquiv.restrictNormal_apply L v.toRatAlgEquiv a) ▸
      (v.toRatAlgEquiv.restrictNormal L a).2
  constructor
  · intro h
    ext a
    have hh : g.symm (t (g (g.symm a))) = g.symm a :=
      DFunLike.congr_fun h (⟨g.symm a, mem g.symm a⟩ : L)
    rw [RingEquiv.apply_symm_apply] at hh
    exact g.symm.injective hh
  · intro h
    ext a
    have hh : t (g a) = g a := DFunLike.congr_fun h (⟨g a, mem g a⟩ : L)
    change g.symm (t (g a)) = a
    rw [hh, RingEquiv.symm_apply_apply]

private theorem exists_normal_field_over_base {K E : Type*} [Field K] [Field E] [NumberField K]
    [Algebra K E] [IsSepClosure K E] [CharZero E] (S : Finset E) :
    ∃ L : IntermediateField ℚ E, NumberField L ∧ IsGalois ℚ L ∧
      (∀ a : K, algebraMap K E a ∈ L) ∧ ∀ a ∈ S, a ∈ L := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  let M := IntermediateField.adjoin K (S : Set E)
  have hM : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let F := M.restrictScalars ℚ
  have : NumberField M := NumberField.of_module_finite K M
  have : FiniteDimensional ℚ F := inferInstanceAs (FiniteDimensional ℚ M)
  let L := IntermediateField.normalClosure ℚ F E
  have : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ F E
  exact ⟨L, NumberField.of_module_finite ℚ L, IsGalois.normalClosure ℚ F E,
    fun a => F.le_normalClosure (M.algebraMap_mem a),
    fun a ha => F.le_normalClosure (IntermediateField.subset_adjoin K (S : Set E) ha)⟩

end NormalFields

section Distinguish
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

private theorem deg_one_full {p : ℕ} (hp : p.Prime) (hdisc : ¬ (p : ℤ) ∣ discr L)
    (hd : degOneCount L p ≠ 0) : degOneCount L p = Module.finrank ℚ L := by
  have : Fact p.Prime := ⟨hp⟩
  have : (ratPrimeIdeal p).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible).isPrime
  obtain ⟨he, hf⟩ := split_prime_of_degree_one L hp hdisc hd
  rw [degOneCount_of_prime L hp]
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (ratPrimeIdeal p)
    (𝓞 L) Gal(L/ℚ)
  rw [he, hf, mul_one, mul_one, IsGalois.card_aut_eq_finrank] at hcount
  refine Eq.trans (congrArg Set.ncard ?_) hcount
  ext P
  constructor
  · exact fun h => h.1
  · rintro ⟨hP, hPp⟩
    refine ⟨⟨hP, hPp⟩, ?_⟩
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P,
      Int.natAbs_natCast, ← Ideal.inertiaDegIn_eq_inertiaDeg (ratPrimeIdeal p) P Gal(L/ℚ),
        hf, pow_one]

private noncomputable def countTerm (S : Finset ℕ) (T : Type*) [Field T]
    (s : ℝ) (p : ℕ) :=
  (if p ∈ S then 0 else (degOneCount T p : ℝ)) * (p : ℝ) ^ (-s)

-- A larger Galois field cannot have degree-one primes at every odd split prime of a smaller one.
private theorem deg_one_strict (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    (hdeg : Module.finrank ℚ L < Module.finrank ℚ M) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ SplitAt L p ∧ degOneCount M p = 0 := by
  by_contra! h
  let N := max (max (discr L).natAbs (discr M).natAbs) 2
  let S := Finset.range (N + 1)
  have hterm (s : ℝ) (p : ℕ) : (Module.finrank ℚ M : ℝ) * countTerm S L s p ≤
      (Module.finrank ℚ L : ℝ) * countTerm S M s p := by
    by_cases hpS : p ∈ S
    · simp [countTerm, hpS]
    by_cases hd : degOneCount L p = 0
    · simp only [countTerm, hd, ite_eq_right hpS, Nat.cast_zero, zero_mul, mul_zero]; positivity
    have hp : p.Prime := Classical.byContradiction fun hn => hd (degOneCount_of_not_prime L hn)
    have hnN : N < p := by simp [S] at hpS; omega
    have ⟨hn, hp2⟩ := max_lt_iff.mp hnN
    have h1 : ¬ (p : ℤ) ∣ discr L := fun hdv => not_le.mpr (max_lt_iff.mp hn).1
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) (Int.natCast_dvd.mp hdv))
    have h2 : ¬ (p : ℤ) ∣ discr M := fun hdv => not_le.mpr (max_lt_iff.mp hn).2
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero M)) (Int.natCast_dvd.mp hdv))
    have hs : SplitAt L p := split_of_degree_one L hp h1 hd
    simp only [countTerm, ite_eq_right hpS, deg_one_full L hp h1 hd,
      deg_one_full M hp h2 (h p hp hp2 hs)]
    exact (mul_left_comm _ _ _).le
  let l : ℝ := Module.finrank ℚ L
  let m : ℝ := Module.finrank ℚ M
  have hlt : l < m := by unfold l m; exact_mod_cast hdeg
  obtain ⟨C, -, hc⟩ := (degOneSum_add_log_isBigO L S).exists_pos
  obtain ⟨D, -, hd⟩ := (degOneSum_add_log_isBigO M S).exists_pos
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
        ((continuousAt_id (x := (1 : ℝ))).sub_const (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
  obtain ⟨s, hs, hC, hD, hlog⟩ :=
    ((show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin).and (hc.bound.and (hd.bound.and
      ((Real.tendsto_log_nhdsGT_zero.comp ht).eventually
      (eventually_lt_atBot (-(m * C + l * D) / (m - l))))))).exists
  change 1 < s at hs
  change Real.log (s - 1) < _ at hlog
  rw [lt_div_iff₀ (sub_pos.mpr hlt)] at hlog
  simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le] at hC hD
  have hi : m * (∑' p, countTerm S L s p) ≤ l * (∑' p, countTerm S M s p) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact (Summable.mul_left m (summable_degOne_term L S hs)).tsum_le_tsum (hterm s)
      (Summable.mul_left l (summable_degOne_term M S hs))
  have hlow : -C ≤ (∑' p, countTerm S L s p) + Real.log (s - 1) := hC.1
  have hupp : (∑' p, countTerm S M s p) + Real.log (s - 1) ≤ D := hD.2
  have hl : 0 ≤ l := Nat.cast_nonneg _
  linarith only [hi, hlog, mul_le_mul_of_nonneg_left hlow (hl.trans hlt.le),
    mul_le_mul_of_nonneg_left hupp hl]
end Distinguish

section SplitDetection

private theorem degree_one_of_frob {L N : Type*} [Field L] [NumberField L] [Field N]
    [CharZero N] {p : ℕ} (hp : p.Prime) {A : ValuationSubring N} (ha : A.LiesOverPrime p)
    {f : Gal(N/ℚ)} (hf : A.IsFrobeniusAt f p) (i : L →+* N) (h : ∀ a, f (i a) = i a) :
    degOneCount L p ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (ratPrimeIdeal p).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have : CharP (IsLocalRing.ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  let P := placeIdeal A i
  have hP := placeIdeal_over hp ha i
  let r := (IsLocalRing.residue A).comp (placeMap A i)
  let j := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField A)
  have hr : ∀ a : 𝓞 L, r a ∈ j.fieldRange := by
    intro a
    rw [show j = ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField A) from rfl,
      ZMod.fieldRange_castHom_eq_bot p, Subfield.mem_bot_iff_pow_eq_self _ p]
    obtain ⟨hf, hf'⟩ := hf
    have he : (⟨f, hf⟩ : A.decompositionSubgroup ℚ) • placeMap A i a = placeMap A i a :=
      Subtype.ext (h a)
    rw [← hf']
    exact congrArg (IsLocalRing.residue A) he
  let v : 𝓞 L →+* ZMod p := (RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ he => j.injective (congrArg Subtype.val he),
      RingHom.rangeRestrict_surjective _⟩).symm.toRingHom.comp
      (r.codRestrict _ hr)
  have hv : Function.Surjective v := fun a => ⟨a.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hker : RingHom.ker v = P := by
    ext a
    rw [RingHom.mem_ker]
    simp only [v, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      EmbeddingLike.map_eq_zero_iff, Subtype.ext_iff]
    change IsLocalRing.residue A (placeMap A i a) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff]
    rfl
  have hcard : Nat.card (𝓞 L ⧸ P) = p := by
    rw [← hker, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hv).toEquiv, Nat.card_zmod]
  rw [degOneCount_of_prime L hp]
  have hfin := (Set.toFinite ((ratPrimeIdeal p).primesOver (𝓞 L))).subset
    (Set.sep_subset _ (fun Q => Nat.card (𝓞 L ⧸ Q) = p))
  exact (Set.ncard_pos hfin |>.mpr ⟨P, hP, hcard⟩).ne'

end SplitDetection

section PrimeWitness
open IntermediateField

private def agreeOn {E N : Type*} [Field E] [Field N] [CharZero E] [CharZero N]
    (f g : E →+* N) : IntermediateField ℚ E where
  carrier := {a | f a = g a}
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb]
  mul_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb]
  zero_mem' := by simp
  one_mem' := by simp
  inv_mem' := by intro a ha; simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [ha]
  algebraMap_mem' := by intro r; simp

-- A conjugate of an element outside L is moved at a split prime of L.
private theorem exists_moving_frobenius {E : Type*} [Field E] [CharZero E] [IsAlgClosure ℚ E]
    (L : IntermediateField ℚ E) [NumberField L] [IsGalois ℚ L] {x : E} (hx : x ∉ L) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ SplitAt L p ∧ ∃ A : ValuationSubring (AlgebraicClosure ℚ),
      A.LiesOverPrime p ∧ ∃ f : Gal(AlgebraicClosure ℚ/ℚ), A.IsFrobeniusAt f p ∧
        ∃ t : E ≃+* AlgebraicClosure ℚ, f (t x) ≠ t x := by
  let U := L ⊔ ℚ⟮x⟯
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional ℚ U :=
    inferInstanceAs (FiniteDimensional ℚ (L ⊔ ℚ⟮x⟯ : IntermediateField ℚ E))
  let M := IntermediateField.normalClosure ℚ U E
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ U E
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := IsGalois.normalClosure ℚ U E
  have hle : L ≤ M := le_trans le_sup_left U.le_normalClosure
  have hdeg : Module.finrank ℚ L < Module.finrank ℚ M := by
    by_contra! h
    have hEq := IntermediateField.eq_of_le_of_finrank_le hle h
    exact hx (hEq.symm ▸ (show x ∈ M from U.le_normalClosure
      ((show ℚ⟮x⟯ ≤ U from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ x))))
  obtain ⟨p, hp, hp2, hs, hd⟩ := deg_one_strict L M hdeg
  obtain ⟨A, ha, f, hf⟩ := ValuationSubring.exists_isFrobeniusAt_rat p hp
  refine ⟨p, hp, hp2, hs, A, ha, f, hf, ?_⟩
  by_contra! h
  let e := (IsAlgClosure.equiv ℚ E (AlgebraicClosure ℚ)).toRingEquiv
  let T := agreeOn (f.toRingEquiv.toRingHom.comp e.toRingHom) e.toRingHom
  have hT : M ≤ T := by
    unfold M
    rw [IntermediateField.normalClosure_def'']
    refine iSup_le fun g => IntermediateField.map_le_iff_le_comap.mpr ?_
    refine sup_le (fun a ha' => ?_) (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    · exact fixes_of_split hp hs ha hf.mem_decompositionSubgroup
        ((g.toRingEquiv.trans e).toRingHom.comp (algebraMap L E)) ⟨a, ha'⟩
    · exact h (g.toRingEquiv.trans e)
  exact degree_one_of_frob hp ha hf (e.toRingHom.comp (algebraMap M E)) (fun a => hT a.2) hd

-- The decomposition groups at the odd split primes of L generate its absolute group topologically.
private theorem mem_of_split_decomposition {K E : Type*} [Field K] [Field E] [NumberField K]
    [Algebra K E] [IsSepClosure K E] [CharZero E]
    (L : IntermediateField ℚ E) [NumberField L] [IsGalois ℚ L]
    (hL : ∀ a : K, algebraMap K E a ∈ L)
    (H : Subgroup Gal(E/K)) (hH : IsClosed (H : Set Gal(E/K)))
    (hsplit : ∀ p : ℕ, p.Prime → 2 < p → SplitAt L p → ∀ A : ValuationSubring E, A ≠ ⊤ →
      A.LiesOverPrime p → A.decompositionSubgroup K ≤ H)
    (g : Gal(E/K)) (hg : ∀ a ∈ L, g a = a) : g ∈ H := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  suffices hfix : g ∈ (IntermediateField.fixedField H).fixingSubgroup by
    have h := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup Gal(E/K))
    change (IntermediateField.fixedField H).fixingSubgroup = H at h
    rwa [h] at hfix
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply hg x
  by_contra h
  obtain ⟨p, hp, hp2, hs, B, hb, f, hf, e, hmove⟩ := exists_moving_frobenius L h
  let A := B.comap e.toRingHom
  obtain ⟨z, hA, ha, hz, he⟩ := pullback_split_frob L hL hp hs hb hf e
  have hzx := (IntermediateField.mem_fixedField_iff _ _).mp hx z (hsplit p hp hp2 hs A hA ha hz)
  exact hmove ((he x).symm.trans (congrArg e hzx))
end PrimeWitness

open scoped commutatorElement

section Wild
open IsLocalRing
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsSepClosure K E] [NumberField K]

-- The action on any finite subfield of the residue field is cyclic.
private theorem residue_commute {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) (g h : A.decompositionSubgroup K) (x : ResidueField A) :
    g • h • x = h • g • x := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  let : Algebra (ZMod p) (ResidueField A) := (ZMod.castHom (dvd_refl p) (ResidueField A)).toAlgebra
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField A) :=
    ValuationSubring.algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat E A p
  let L := (ZMod p)⟮x⟯
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite (ZMod p)
  let r (u : A.decompositionSubgroup K) : Gal(ResidueField A/ZMod p) :=
    AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingAut _ _ u) (by
      intro a
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast])
  let s (u : A.decompositionSubgroup K) := (r u).restrictNormal L
  have hc (u : A.decompositionSubgroup K) (a : L) :
    (s u a : ResidueField A) = u • (a : ResidueField A) :=
    AlgEquiv.restrictNormal_apply L (r u) a
  let a : L := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  have he : s g * s h = s h * s g := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Gal(L/ZMod p))
    obtain ⟨i, hi⟩ := hu (s g)
    obtain ⟨j, hj⟩ := hu (s h)
    exact (hi ▸ hj ▸ (Commute.refl u).zpow_zpow i j : Commute (s g) (s h)).eq
  have he' := congrArg (fun f : Gal(L/ZMod p) => (f a : ResidueField A)) he
  simp only [AlgEquiv.mul_apply, hc] at he'
  exact he'

private theorem commutator_small {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) {g h : Gal(E/K)} (hg : g ∈ A.decompositionSubgroup K)
    (hh : h ∈ A.decompositionSubgroup K) (x : E) (hx : x ∈ A) :
    A.valuation (⁅g, h⁆ x - x) < 1 := by
  let u : A.decompositionSubgroup K := ⟨g, hg⟩
  let v : A.decompositionSubgroup K := ⟨h, hh⟩
  let a : A := ⟨x, hx⟩
  have hz : ⁅u, v⁆ • residue A a = residue A a := by
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, residue_commute hp ha u v,
      smul_inv_smul, smul_inv_smul]
  have hm : ⁅u, v⁆ • a - a ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hz
  exact (ValuationSubring.valuation_lt_one_iff A _).mp hm

private theorem commutator_wild {A : ValuationSubring E} {g h : Gal(E/K)}
    (hg : g ∈ A.decompositionSubgroup K) (hh : h ∈ A.decompositionSubgroup K)
    (hg' : ∀ x ∈ A, A.valuation (g x - x) < 1)
    (hh' : ∀ x ∈ A, A.valuation (h x - x) < 1) (x : E) (hx : x ≠ 0) :
    A.valuation (⁅g, h⁆ x - x) < A.valuation x := by
  have hv (u : Gal(E/K)) (hu : u ∈ A.decompositionSubgroup K) (a : E) :=
    A.valuation_map_eq_of_mem_decompositionSubgroup hu a
  have hdiff {u v : Gal(E/K)} (hu : u ∈ A.decompositionSubgroup K)
      (hv' : v ∈ A.decompositionSubgroup K) (hu' : ∀ x ∈ A, A.valuation (u x - x) < 1)
      (a : E) (ha : a ≠ 0) : A.valuation (u (v a) - u a * v a / a) < A.valuation a := by
    have ha' : 0 < A.valuation a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
    have hm : v a / a ∈ A := by
      rw [← A.valuation_le_one_iff, map_div₀, hv v hv', div_self ha'.ne']
    have he : u (v a) - u a * v a / a = (u (v a / a) - v a / a) * u a := by
      have hua := (map_ne_zero u).mpr ha
      rw [map_div₀, sub_mul, div_mul_cancel₀ _ hua]; ring
    rw [he, map_mul, hv u hu]
    simpa only [one_mul] using mul_lt_mul_of_pos_right (hu' _ hm) ha'
  obtain ⟨a, rfl⟩ := (h * g).surjective x
  have ha : a ≠ 0 := (map_ne_zero _).mp hx
  rw [commutatorElement_def, ← AlgEquiv.mul_apply,
    show g * h * g⁻¹ * h⁻¹ * (h * g) = g * h by group,
    AlgEquiv.mul_apply, AlgEquiv.mul_apply, hv h hh, hv g hg]
  have h1 := hdiff hg hh hg' a ha
  have h2 := hdiff hh hg hh' a ha
  rw [mul_comm (h a) (g a)] at h2
  have h3 := lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt h1 h2)
  rwa [sub_sub_sub_cancel_right] at h3
end Wild

section WildPowers
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsSepClosure K E] [NumberField K]

omit [IsSepClosure K E] [NumberField K] in
private theorem wild_pow_small {A : ValuationSubring E} {g : Gal(E/K)}
    (hg : ∀ x : E, x ≠ 0 → A.valuation (g x - x) < A.valuation x) (m : ℕ)
    (x : E) (hx : x ≠ 0) : A.valuation ((g ^ m) x - x) < A.valuation x := by
  induction m with
  | zero => simpa using (zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx))
  | succ m ih =>
    have hv : A.valuation ((g ^ m) x) = A.valuation x := by
      have h := Valuation.map_add_eq_of_lt_right A.valuation ih
      rwa [sub_add_cancel] at h
    have h := hg ((g ^ m) x) ((map_ne_zero _).mpr hx)
    rw [hv] at h
    rw [pow_succ', AlgEquiv.mul_apply]
    have hl := (A.valuation.map_add _ _).trans_lt (max_lt h ih)
    rwa [sub_add_sub_cancel] at hl

omit [IsSepClosure K E] [NumberField K] in
-- Raising to the residue characteristic strictly decreases every nonzero displacement.
private theorem wild_improve {p : ℕ} {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    {g : Gal(E/K)}
    (hg : ∀ x : E, x ≠ 0 → A.valuation (g x - x) < A.valuation x) (x : E) (hx : g x ≠ x) :
    A.valuation ((g ^ p) x - x) < A.valuation (g x - x) := by
  let d := g x - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hx
  have he (m : ℕ) : A.valuation ((g ^ m) x - x - m * d) < A.valuation d := by
    induction m with
    | zero => simpa using (zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hd))
    | succ m ih =>
      have ht : (g ^ (m + 1)) x - x - ↑(m + 1) * d =
          ((g ^ m) x - x - m * d) + ((g ^ m) d - d) := by
        rw [pow_succ, AlgEquiv.mul_apply, Nat.cast_succ]
        simp only [d, map_sub]; ring
      rw [ht]
      exact (A.valuation.map_add _ _).trans_lt (max_lt ih (wild_pow_small hg m d hd))
  have hp : A.valuation ((p : E) * d) < A.valuation d := by
    rw [map_mul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right (A.mem_nonunits_iff.mp ha)
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hd))
  have h := (A.valuation.map_add _ _).trans_lt (max_lt (he p) hp)
  rwa [sub_add_cancel] at h

omit [NumberField K] in
private theorem wild_pow_fix {p : ℕ} {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    {g : Gal(E/K)}
    (hg : ∀ x : E, x ≠ 0 → A.valuation (g x - x) < A.valuation x) (x : E) :
    ∃ n : ℕ, (g ^ (p ^ n)) x = x := by
  by_contra! h
  let V (n : ℕ) := A.valuation ((g ^ (p ^ n)) x - x)
  have hs : StrictAnti V := strictAnti_nat_of_succ_lt fun n => by
    unfold V
    rw [pow_succ, pow_mul]
    exact wild_improve ha (wild_pow_small hg (p ^ n)) x (h n)
  have hinj : Function.Injective (fun n : ℕ => (g ^ (p ^ n)) x) := fun a b hab =>
    hs.injective (by simp only [V, hab])
  apply Set.infinite_of_injective_forall_mem (s := (minpoly K x).rootSet E) hinj _
    ((minpoly K x).rootSet_finite E)
  intro n
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (((g ^ (p ^ n) : Gal(E/K)) : E →ₐ[K] E) x) (minpoly K x) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

end WildPowers

section LocalWitness
open IntermediateField
local notation "Qbar" => AlgebraicClosure ℚ
local notation "GQ" => Gal(AlgebraicClosure ℚ/ℚ)

-- An orbit norm in a decomposition subgroup.
private theorem norm_of_finite_orbit {A : ValuationSubring Qbar} (H : Subgroup GQ)
    (hH : H ≤ A.decompositionSubgroup ℚ) (x : Qbar) (N : ℕ)
    (hb : ∀ S : Finset Qbar, (∀ y ∈ S, ∃ g ∈ H, g x = y) → S.card ≤ N) :
    ∃ y ∈ IntermediateField.fixedField H, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧
      A.valuation y = A.valuation x ^ n := by
  classical
  have hfin : (Set.range fun h : H => (h : GQ) x).Finite := by
    refine ((minpoly ℚ x).rootSet_finite Qbar).subset ?_
    rintro _ ⟨h, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    change Polynomial.aeval (((h : GQ) : Qbar →ₐ[ℚ] Qbar) x) (minpoly ℚ x) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let S := hfin.toFinset
  have hm (z : Qbar) : z ∈ S ↔ ∃ h : H, (h : GQ) x = z := Set.Finite.mem_toFinset _
  have hx : x ∈ S := (hm x).mpr ⟨1, rfl⟩
  refine ⟨∏ z ∈ S, z, ?_, S.card, Finset.card_pos.mpr ⟨x, hx⟩, hb S ?_, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro h hh
    rw [map_prod]
    refine Finset.prod_nbij' (fun z => h z) (fun z => h⁻¹ z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨g, rfl⟩ := (hm z).mp hz
      exact (hm _).mpr ⟨⟨h, hh⟩ * g, rfl⟩
    · intro z hz
      obtain ⟨g, rfl⟩ := (hm z).mp hz
      exact (hm _).mpr ⟨⟨h, hh⟩⁻¹ * g, rfl⟩
    · intro z _; rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · intro z _; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · intro z hz
    obtain ⟨g, rfl⟩ := (hm z).mp hz
    exact ⟨g, g.2, rfl⟩
  · have hv (z : Qbar) (hz : z ∈ S) : A.valuation z = A.valuation x := by
      obtain ⟨g, rfl⟩ := (hm z).mp hz
      exact A.valuation_map_eq_of_mem_decompositionSubgroup (hH g.2) x
    rw [map_prod, Finset.prod_congr rfl hv, Finset.prod_const]

private theorem inertia_valuation_bound {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) {x : Qbar}
      (hx : x ∈ IntermediateField.fixedField (A.inertiaSubgroupIn ℚ))
    (h : A.valuation x < 1) : A.valuation x ≤ A.valuation (p : Qbar) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := IntermediateField.fixedField (A.inertiaSubgroupIn ℚ)
  let O := A.comap (algebraMap F Qbar)
  have : IsDiscreteValuationRing O :=
    A.isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn ha
  have hirr : Irreducible (p : O) := A.irreducible_natCast_comap_fixedField_inertiaSubgroupIn ha
  let a : F := ⟨x, hx⟩
  have hO : a ∈ O := (A.valuation_le_one_iff _).mp h.le
  let b : O := ⟨a, hO⟩
  have hm : b ∈ IsLocalRing.maximalIdeal O := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    rcases A.mem_nonunits_iff_or.mp (A.mem_nonunits_iff.mpr h) with hx0 | hn
    · exact Or.inl (Subtype.ext hx0)
    · exact Or.inr hn
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr,
    Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  have hxy : x = (p : Qbar) * ((y : F) : Qbar) := by
    have ht := congrArg (fun z : O => ((z : F) : Qbar)) hy
    simpa [b, a] using ht
  rw [hxy, map_mul]
  exact mul_le_of_le_one_right' ((A.valuation_le_one_iff _).mpr y.2)

private theorem inertia_le_decomp (A : ValuationSubring Qbar) :
    A.inertiaSubgroupIn ℚ ≤ A.decompositionSubgroup ℚ := by
  rintro _ ⟨g, -, rfl⟩
  exact g.2

private theorem exists_subfield_uniformizer {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) (M : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M]
    (F : IntermediateField ℚ Qbar)
    (hle : F ≤ IntermediateField.fixedField (A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup)) :
    ∃ π ∈ F, π ≠ 0 ∧ A.valuation π < 1 ∧
      ∀ x ∈ F, A.valuation x < 1 → A.valuation x ≤ A.valuation π := by
  classical
  let J := A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup
  have : Finite (GQ ⧸ M.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ M.fixingSubgroup_isOpen
  let N := Nat.card (GQ ⧸ M.fixingSubgroup)
  have bound (x : Qbar) (hx : x ∈ F) (h : A.valuation x < 1) :
      A.valuation x ^ N ≤ A.valuation (p : Qbar) := by
    have hb (S : Finset Qbar) (hs : ∀ y ∈ S, ∃ g ∈ A.inertiaSubgroupIn ℚ, g x = y) :
      S.card ≤ N := by
      choose g hg he using fun y : S => hs y y.2
      let f (y : S) : GQ ⧸ M.fixingSubgroup := ↑(g y)
      have hi : Function.Injective f := by
        intro y z hyz
        have hm : (g y)⁻¹ * g z ∈ M.fixingSubgroup := QuotientGroup.eq.mp hyz
        have ht : (g y)⁻¹ * g z ∈ J := ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (hg y)) (hg z), hm⟩
        have hfix := (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) _ ht
        rw [AlgEquiv.mul_apply, he z] at hfix
        apply Subtype.ext
        rw [← he y, ← hfix, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      simpa [N] using Nat.card_le_card_of_injective f hi
    obtain ⟨y, hy, n, hn, hnN, he⟩ := norm_of_finite_orbit _ (inertia_le_decomp A) x N hb
    have hy' : A.valuation y < 1 := he.trans_lt (pow_lt_one₀ zero_le h hn.ne')
    exact (pow_le_pow_of_le_one zero_le h.le hnN).trans (he ▸ inertia_valuation_bound hp ha hy hy')
  have hv : A.valuation (p : Qbar) < 1 := A.mem_nonunits_iff.mp ha
  have hv0 : 0 < A.valuation (p : Qbar) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
    (Nat.cast_ne_zero.mpr hp.ne_zero))
  let P (m : ℕ) := ∃ x ∈ F, A.valuation x < 1 ∧ A.valuation (p : Qbar) ^ m ≤ A.valuation x ^ N
  have hex : ∃ m, P m := ⟨N, p, _root_.natCast_mem F p, hv, le_rfl⟩
  obtain ⟨π, hπ, ht, hmin⟩ := Nat.find_spec hex
  have hpos : 0 < A.valuation π := by
    by_contra! hz
    have hN : N ≠ 0 := Nat.card_pos.ne'
    rw [le_antisymm hz zero_le, zero_pow hN] at hmin
    exact (pow_pos hv0 _).not_ge hmin
  refine ⟨π, hπ, (Valuation.ne_zero_iff _).mp hpos.ne', ht, fun x hx h => ?_⟩
  by_contra! hgt
  have hvx := hpos.trans hgt
  have hh := bound (π / x) (F.div_mem hπ hx) (by rw [map_div₀, div_lt_one₀ hvx]; exact hgt)
  rw [map_div₀, div_pow, div_le_iff₀ (pow_pos hvx _)] at hh
  have hm : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hmin
    exact (pow_lt_one₀ zero_le ht (Nat.card_pos.ne' : N ≠ 0)).not_ge hmin
  have hsm : P (Nat.find hex - 1) := by
    refine ⟨x, hx, h, le_of_mul_le_mul_left ?_ hv0⟩
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
    exact hmin.trans hh
  exact (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm) one_pos)) hsm
-- The commutator of a Frobenius power with tame inertia moves a tame radical.
private theorem tame_rotation {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) (M : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M]
    {π : Qbar} (hπ : π ∈ IntermediateField.fixedField (A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup))
    (hπ0 : π ≠ 0) (hπ1 : A.valuation π < 1)
    (hmax : ∀ x ∈ IntermediateField.fixedField (A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup),
      A.valuation x < 1 → A.valuation x ≤ A.valuation π) :
    let D := A.decompositionSubgroup ℚ ⊓ M.fixingSubgroup
    ∃ f ∈ D, ∃ g ∈ D, ∃ (n : ℕ) (β η : Qbar), 1 < n ∧ β ^ n = π ∧
      η ^ n = 1 ∧ A.valuation (η - 1) = 1 ∧ ⁅f, g⁆ β = η * β ∧ ⁅f, g⁆ η = η ∧
      ∀ u ∈ A.inertiaSubgroupIn ℚ, u η = η := by
  classical
  obtain ⟨F, hF, hf⟩ := ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime hp A ha
  let L := M ⊔ ℚ⟮π⟯
  have : FiniteDimensional ℚ ℚ⟮π⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral π)
  have : FiniteDimensional ℚ L :=
    inferInstanceAs (FiniteDimensional ℚ (M ⊔ ℚ⟮π⟯ : IntermediateField ℚ Qbar))
  have : Finite (GQ ⧸ L.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ L.fixingSubgroup_isOpen
  obtain ⟨m, hm, -, hmL⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := L.fixingSubgroup)) F
  let f := F ^ m
  have hfπ : f π = π := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmL π
    ((show ℚ⟮π⟯ ≤ L from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ π))
  have hfm : f ∈ M.fixingSubgroup := M.fixingSubgroup_antitone (show M ≤ L from le_sup_left) hmL
  obtain ⟨n, hn, hn'⟩ := Nat.exists_infinite_primes (p ^ m + p + 1)
  have hnp : ¬ p ∣ n := by
    rw [Nat.prime_dvd_prime_iff_eq hp hn']; omega
  have hnA : (n : Qbar) ∉ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff]
    have hnv := (valuation_intCast_lt_one_iff hp ha (n : ℤ)).not.mpr (by exact_mod_cast hnp)
    simpa using hnv
  have hI (u : GQ) (hu : u ∈ A.inertiaSubgroupIn ℚ) (ζ : Qbar) (hζ : ζ ^ n = 1) : u ζ = ζ :=
    A.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn hp ha hu hnp hζ
  have hfζ (ζ : Qbar) (hζ : ζ ^ n = 1) : f ζ = ζ ^ (p ^ m) := by
    have h₀ := (show A.IsFrobeniusAt F p from ⟨hF, hf⟩).apply_of_pow_eq_one hnA hζ
    have hpow (k : ℕ) : (F ^ k) ζ = ζ ^ (p ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h₀, map_pow, ih, ← pow_mul, pow_succ]
    exact hpow m
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq π hn'.pos
  have hβ0 : β ≠ 0 := fun he => hπ0 (by rw [← hβ, he, zero_pow hn'.ne_zero])
  have hval : A.valuation β < 1 := lt_of_not_ge fun h => hπ1.not_ge
    (by rw [← hβ, map_pow]; exact one_le_pow₀ h)
  obtain ⟨g, ⟨hgI, hgM⟩, hgβ⟩ : ∃ g ∈ A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup, g β ≠ β := by
    by_contra! H
    have h := hmax β ((IntermediateField.mem_fixedField_iff _ _).mpr H) hval
    rw [← hβ, map_pow] at h
    have ht := pow_lt_one₀ zero_le hval (Nat.sub_pos_of_lt hn'.one_lt).ne'
    have hv := mul_lt_mul_of_pos_right ht
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hβ0))
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hn'.pos] at hv
    exact hv.not_ge h
  have hgπ := (IntermediateField.mem_fixedField_iff _ _).mp hπ g ⟨hgI, hgM⟩
  let ρ := g β / β
  have hr : ρ ^ n = 1 := by
    unfold ρ; rw [div_pow, ← map_pow, hβ, hgπ, div_self hπ0]
  have hr0 : ρ ≠ 0 := div_ne_zero ((map_ne_zero _).mpr hβ0) hβ0
  have hr1 : ρ ≠ 1 := fun h => hgβ ((div_eq_one_iff_eq hβ0).mp h)
  let η := f ρ / ρ
  have hη : η ^ n = 1 := by unfold η; rw [div_pow, ← map_pow, hr, map_one, div_one]
  have hη1 : η ≠ 1 := by
    intro h
    have h1 := (div_eq_one_iff_eq hr0).mp h
    rw [hfζ ρ hr] at h1
    have : Fact n.Prime := ⟨hn'⟩
    have ho : orderOf ρ = n := (orderOf_eq_prime hr hr1)
    have h2 : ρ ^ (p ^ m - 1) = 1 := by
      rw [pow_sub₀ _ hr0 (Nat.one_le_pow m p hp.pos), pow_one, h1, mul_inv_cancel₀ hr0]
    have hv := orderOf_dvd_of_pow_eq_one h2
    rw [ho] at hv
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' hp.one_lt)) hv
    omega
  have hunit : A.valuation (η - 1) = 1 := by
    have hmem : η ∈ A := mem_place A (IsIntegral.of_pow hn'.pos (by rw [hη]; exact isIntegral_one))
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (IsLocalRing.ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
    refine le_antisymm ((A.valuation_le_one_iff _).mpr (A.sub_mem hmem A.one_mem)) (not_lt.mp ?_)
    intro h
    have hne := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p n).not.mpr hnp
    apply hη1
    have he : (⟨η, hmem⟩ : A) = 1 := by
      apply (ValuationSubring.residue_injOn_pow_eq_one_and_exists_residue_eq_of_isAlgClosed
        Qbar A n hne).1
      · exact Subtype.ext hη
      · exact one_pow _
      · exact Ideal.Quotient.eq.mpr ((ValuationSubring.valuation_lt_one_iff A _).mpr h)
    exact congrArg Subtype.val he
  have hτ (ζ : Qbar) (hz : ζ ^ n = 1) : ⁅f, g⁆ ζ = ζ := by
    rw [commutatorElement_def, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hI _ (Subgroup.inv_mem _ hgI) _ hz,
      hI _ hgI _ (show (f⁻¹ ζ) ^ n = 1 by rw [← map_pow, hz, map_one]),
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨f, ⟨Subgroup.pow_mem _ hF _, hfm⟩, g, ⟨inertia_le_decomp A hgI, hgM⟩,
    n, β, η, hn'.one_lt, hβ, hη, hunit, ?_, hτ _ hη, fun u hu => hI u hu η hη⟩
  let s := f β / β
  have hs : s ^ n = 1 := by unfold s; rw [div_pow, ← map_pow, hβ, hfπ, div_self hπ0]
  have hfβ : f β = s * β := (div_mul_cancel₀ _ hβ0).symm
  have hgβ' : g β = ρ * β := (div_mul_cancel₀ _ hβ0).symm
  have he : ⁅f, g⁆ (g (f β)) = f (g β) := by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, commutatorElement_def,
      show f * g * f⁻¹ * g⁻¹ * g * f = f * g by group, AlgEquiv.mul_apply]
  rw [hfβ, map_mul g, hI _ hgI s hs, hgβ', map_mul, map_mul, hτ _ hs, hτ _ hr,
    map_mul f, hfβ] at he
  have hs0 : s ≠ 0 := div_ne_zero ((map_ne_zero _).mpr hβ0) hβ0
  apply mul_left_cancel₀ hs0
  apply mul_left_cancel₀ hr0
  rw [show ρ * (s * (η * β)) = f ρ * (s * β) by unfold η; field_simp]
  rw [← he]; ring

-- Second differences of the radical are fixed if the first commutator centralises its
-- commutator with the radical stabiliser.
private theorem fixed_difference {p : ℕ} {τ u : GQ} {β η b : Qbar}
    (hβ : τ β = η * β) (hη : u η = η) (hu : u β = β) (hb : b ^ p = 1 + β) (hb0 : b ≠ 0)
    (hτμ : ∀ ξ : Qbar, ξ ^ p = 1 → τ ξ = ξ) (huμ : ∀ ξ : Qbar, ξ ^ p = 1 → u ξ = ξ)
    (hc : ⁅τ, ⁅u, τ⁆⁆ = 1) :
    u (τ (τ b) * b / (τ b) ^ 2) = τ (τ b) * b / (τ b) ^ 2 := by
  let a := u b / b
  let c := u (τ b) / τ b
  let l := ⁅u, τ⁆
  have ha0 : a ≠ 0 := div_ne_zero ((map_ne_zero _).mpr hb0) hb0
  have htb : τ b ≠ 0 := (map_ne_zero _).mpr hb0
  have hc0 : c ≠ 0 := div_ne_zero ((map_ne_zero _).mpr htb) htb
  have ha : a ^ p = 1 := by
    unfold a
    rw [div_pow, ← map_pow, hb, map_add, map_one, hu, div_self (hb ▸ pow_ne_zero _ hb0)]
  have hc' : c ^ p = 1 := by
    have he : u ((τ b) ^ p) = (τ b) ^ p := by
      rw [← map_pow τ, hb, map_add, map_one, hβ, map_add, map_one, map_mul, hη, hu]
    unfold c
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ htb)]
  have hcomm (x : Qbar) : u (τ x) = l (τ (u x)) := by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply l, ← AlgEquiv.mul_apply (l * τ),
      show l * τ * u = u * τ by unfold l; rw [commutatorElement_def]; group]
  have hlμ (x : Qbar) (hx : x ^ p = 1) : l x = x := by
    simpa only [hτμ x hx, huμ x hx] using (hcomm x).symm
  have h1 : u b = a * b := (div_mul_cancel₀ _ hb0).symm
  have h2 : u (τ b) = c * τ b := (div_mul_cancel₀ _ htb).symm
  have hl : l (τ b) = c * τ b / a := by
    have h := (hcomm b).symm.trans h2
    rw [h1, map_mul, hτμ a ha, map_mul, hlμ a ha] at h
    rw [eq_div_iff ha0, mul_comm]; exact h
  have he : l (τ (τ b)) = τ (l (τ b)) :=
    DFunLike.congr_fun (commutatorElement_eq_one_iff_commute.mp hc).symm.eq (τ b)
  rw [map_div₀, map_mul, map_pow, hcomm (τ b), h2, map_mul, hτμ c hc', map_mul,
    hlμ c hc', he, hl, map_div₀, map_mul, hτμ c hc', hτμ a ha, h1]
  field_simp

private theorem strict_p_power {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) {x : Qbar} (hx : A.valuation (x ^ p - 1) < 1)
    (hne : x ^ p - 1 ≠ 0) : A.valuation (x - 1) < 1 ∧
      A.valuation (x ^ p - 1) < A.valuation (x - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  have hm : x ∈ A := by
    have h := (A.valuation.map_add _ _).trans (max_le hx.le (show A.valuation 1 ≤ 1 by simp))
    rw [sub_add_cancel, map_pow] at h
    rw [← ValuationSubring.valuation_le_one_iff]
    exact le_of_not_gt fun hgt => (one_lt_pow₀ hgt hp.ne_zero).not_ge h
  let a : A := ⟨x, hm⟩
  have hres : IsLocalRing.residue A a = 1 := by
    have h : IsLocalRing.residue A a ^ p = 1 := by
      rw [← map_pow, ← map_one (IsLocalRing.residue A)]
      exact Ideal.Quotient.eq.mpr ((ValuationSubring.valuation_lt_one_iff A _).mpr hx)
    have hh : (IsLocalRing.residue A a - 1) ^ p = 0 := by
      rw [sub_pow_char, h, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)
  have hs : IsLocalRing.residue A (∑ i ∈ Finset.range p, a ^ i) = 0 := by
    simp [map_sum, hres]
  have hv : A.valuation (∑ i ∈ Finset.range p, x ^ i) < 1 := by
    have hh := (ValuationSubring.valuation_lt_one_iff A _).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hs)
    simpa [a] using hh
  have ht : A.valuation (x - 1) < 1 := (ValuationSubring.valuation_lt_one_iff A (a - 1)).mp
    (Ideal.Quotient.eq.mp (hres.trans (map_one _).symm))
  have hd : x - 1 ≠ 0 := fun he => hne (by rw [sub_eq_zero.mp he, one_pow, sub_self])
  refine ⟨ht, ?_⟩
  rw [← geom_sum_mul, map_mul]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hv
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hd))

private theorem difference_valuation {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) {τ : GQ} (hτ : τ ∈ A.decompositionSubgroup ℚ)
    {β η b : Qbar} (hβ : τ β = η * β) (hη : τ η = η) (hb : b ^ p = 1 + β)
    (hv : A.valuation (η - 1) = 1) (hβ₀ : β ≠ 0) (hβ₁ : A.valuation β < 1) :
    A.valuation (τ (τ b) * b / (τ b) ^ 2 - 1) < 1 ∧
      A.valuation β < A.valuation (τ (τ b) * b / (τ b) ^ 2 - 1) := by
  let r := τ (τ b) * b / (τ b) ^ 2
  have hden : A.valuation (1 + η * β) = 1 := by
    rw [← hβ, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_one, A.valuation_map_eq_of_mem_decompositionSubgroup hτ]; exact hβ₁), map_one]
  have hd : 1 + η * β ≠ 0 := (Valuation.ne_zero_iff _).mp (hden ▸ one_ne_zero)
  have he : r ^ p - 1 = (η - 1) ^ 2 * β / (1 + η * β) ^ 2 := by
    unfold r
    rw [div_pow, mul_pow, ← map_pow, ← map_pow, pow_right_comm (τ b), ← map_pow, hb,
      map_add, map_one, hβ, map_add, map_one, map_mul, hη, hβ]
    field_simp; ring
  have hv' : A.valuation (r ^ p - 1) = A.valuation β := by
    rw [he, map_div₀, map_mul, map_pow, map_pow, hv, hden, one_pow, one_mul, div_one]
  have hne : r ^ p - 1 ≠ 0 := (Valuation.ne_zero_iff _).mp
    (hv'.trans_ne ((Valuation.ne_zero_iff _).mpr hβ₀))
  have h1 := strict_p_power hp ha (hv'.trans_lt hβ₁) hne
  exact ⟨h1.1, hv'.symm.trans_lt h1.2⟩

-- An orbit of size at most n cannot have value strictly between that of a tame radical and 1.
private theorem norm_obstruction {A : ValuationSubring Qbar} {J : Subgroup GQ}
    (hJ : J ≤ A.decompositionSubgroup ℚ) {π β r : Qbar} {n : ℕ} (hn : 1 < n)
    (hπ : π ∈ IntermediateField.fixedField J) (hβ : β ^ n = π)
    (hmax : ∀ x ∈ IntermediateField.fixedField J, A.valuation x < 1 → A.valuation x ≤ A.valuation π)
    (hr : A.valuation r < 1) (hgt : A.valuation β < A.valuation r)
    (hfix : ∀ g ∈ J, g β = β → g r = r) : False := by
  classical
  have hb (S : Finset Qbar) (hs : ∀ y ∈ S, ∃ g ∈ J, g r = y) : S.card ≤ n := by
    choose g hg he using fun y : S => hs y y.2
    let P : Polynomial Qbar := Polynomial.X ^ n - Polynomial.C π
    have hP : P ≠ 0 := (Polynomial.monic_X_pow_sub_C π (by omega : n ≠ 0)).ne_zero
    let f (y : S) : Qbar := g y β
    have hf (y : S) : f y ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero, f, ← map_pow, hβ]
      exact (IntermediateField.mem_fixedField_iff _ _).mp hπ _ (hg y)
    have hi : Function.Injective f := by
      intro y z hyz
      have hh := hfix _ (J.mul_mem (J.inv_mem (hg y)) (hg z)) (by
        change g y β = g z β at hyz
        rw [AlgEquiv.mul_apply, ← hyz, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      apply Subtype.ext
      rw [← he y, ← he z]
      have hh2 := congrArg (g y) hh.symm
      rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (g y) (g y)⁻¹, mul_inv_cancel,
        AlgEquiv.one_apply] at hh2
    have h := Finset.card_le_card_of_injOn f (fun y _ => hf y) hi.injOn
      (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_coe] at h
    exact h.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P |>.trans
      (le_of_eq (Polynomial.natDegree_X_pow_sub_C π))))
  obtain ⟨y, hy, k, hk, hkn, hv⟩ := norm_of_finite_orbit J hJ r n hb
  have h := hmax y hy (hv.trans_lt (pow_lt_one₀ zero_le hr hk.ne'))
  have ht := pow_lt_pow_left₀ hgt zero_le (by omega : n ≠ 0)
  rw [← map_pow, hβ] at ht
  exact ht.not_ge ((pow_le_pow_of_le_one zero_le hr.le hkn).trans (hv.symm.trans_le h))

private theorem nonmetabelian_over_rat {p : ℕ} (hp : p.Prime) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) (M : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M]
    (hM : ∀ ξ : Qbar, ξ ^ p = 1 → ξ ∈ M) :
    let D := A.decompositionSubgroup ℚ ⊓ M.fixingSubgroup
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ∃ d ∈ D, ⁅⁅a, b⁆, ⁅c, d⁆⁆ ≠ 1 := by
  let D := A.decompositionSubgroup ℚ ⊓ M.fixingSubgroup
  let J := A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup
  obtain ⟨π, hπ, hπ0, hπ1, hmax⟩ := exists_subfield_uniformizer hp ha M _ le_rfl
  obtain ⟨f, hf, g, hg, n, β, η, hn, hβ, _, hv, hτβ, hτη, hη⟩ :=
    tame_rotation hp ha M hπ hπ0 hπ1 hmax
  let τ := ⁅f, g⁆
  have hτ : τ ∈ D := by
    unfold τ; rw [commutatorElement_def]
    exact D.mul_mem (D.mul_mem (D.mul_mem hf hg) (D.inv_mem hf)) (D.inv_mem hg)
  have hβ₀ : β ≠ 0 := fun h => hπ0 (by rw [← hβ, h, zero_pow (by omega : n ≠ 0)])
  have hβ₁ : A.valuation β < 1 := lt_of_not_ge fun h => hπ1.not_ge
    (by rw [← hβ, map_pow]; exact one_le_pow₀ h)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 + β) hp.pos
  have hb0 : b ≠ 0 := by
    intro he
    have h := Valuation.map_add_eq_of_lt_left A.valuation (show A.valuation β < A.valuation 1 by
      rw [map_one]; exact hβ₁)
    rw [← hb, he, zero_pow hp.ne_zero, map_zero, map_one] at h
    exact zero_ne_one h
  obtain ⟨hr, hgt⟩ := difference_valuation hp ha hτ.1 hτβ hτη hb hv hβ₀ hβ₁
  have hμ (u : GQ) (hu : u ∈ D) (ξ : Qbar) (hξ : ξ ^ p = 1) : u ξ = ξ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hu.2 ξ (hM ξ hξ)
  by_contra H
  refine norm_obstruction (J := J) (fun _ h => inertia_le_decomp A h.1) hn hπ hβ hmax hr hgt ?_
  intro u hu hub
  have hud : u ∈ D := ⟨inertia_le_decomp A hu.1, hu.2⟩
  rw [map_sub, map_one, fixed_difference hτβ (hη u hu.1) hub hb hb0 (hμ τ hτ) (hμ u hud)
    (Classical.byContradiction fun hn => H ⟨f, hf, g, hg, u, hud, τ, hτ, hn⟩)]

end LocalWitness

section Characteristic
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsSepClosure K E] [NumberField K]

private theorem double_commutator_pow_fix {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) {a b c d : Gal(E/K)} (h1 : a ∈ A.decompositionSubgroup K)
    (h2 : b ∈ A.decompositionSubgroup K) (h3 : c ∈ A.decompositionSubgroup K)
    (h4 : d ∈ A.decompositionSubgroup K) (x : E) :
    ∃ n : ℕ, (⁅⁅a, b⁆, ⁅c, d⁆⁆ ^ (p ^ n)) x = x := by
  have hmem {u v : Gal(E/K)} (hu : u ∈ A.decompositionSubgroup K)
      (hv : v ∈ A.decompositionSubgroup K) : ⁅u, v⁆ ∈ A.decompositionSubgroup K := by
    rw [commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hv)
      (Subgroup.inv_mem _ hu)) (Subgroup.inv_mem _ hv)
  exact wild_pow_fix ha (commutator_wild (hmem h1 h2) (hmem h3 h4)
    (commutator_small hp ha h1 h2) (commutator_small hp ha h3 h4)) x

-- The local absolute Galois group is not metabelian.
private theorem exists_nontrivial_double_commutator {A : ValuationSubring E} (ha : A ≠ ⊤) :
    ∃ a ∈ A.decompositionSubgroup K, ∃ b ∈ A.decompositionSubgroup K,
      ∃ c ∈ A.decompositionSubgroup K, ∃ d ∈ A.decompositionSubgroup K, ⁅⁅a, b⁆, ⁅c, d⁆⁆ ≠ 1 := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  let e := (IsAlgClosure.equiv ℚ E (AlgebraicClosure ℚ)).toRingEquiv
  let B := A.comap e.symm.toRingHom
  obtain ⟨p, hp, hA⟩ := exists_liesOverPrime ha
  have hb : B.LiesOverPrime p := (nonunit_comap_equiv e.symm A _).mpr (by
    rw [map_natCast]; exact hA)
  let i := e.toRatAlgEquiv.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K E)
  have : FiniteDimensional ℚ i.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField i).toLinearEquiv
  let S := (Polynomial.X ^ p - Polynomial.C 1 : Polynomial (AlgebraicClosure ℚ)).rootSet
    (AlgebraicClosure ℚ)
  have : Finite S := (Polynomial.rootSet_finite _ _).to_subtype
  let M := i.fieldRange ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional ℚ M := by unfold M; infer_instance
  have hM (ξ : AlgebraicClosure ℚ) (hξ : ξ ^ p = 1) : ξ ∈ M := by
    refine (show IntermediateField.adjoin ℚ S ≤ M from le_sup_right)
      (IntermediateField.subset_adjoin ℚ S ?_)
    unfold S
    rw [Polynomial.mem_rootSet]
    exact ⟨(Polynomial.monic_X_pow_sub_C _ hp.ne_zero).ne_zero, by simp [hξ]⟩
  let D := B.decompositionSubgroup ℚ ⊓ M.fixingSubgroup
  let r (u : D) := (e.trans (u.val.toRingEquiv)).trans e.symm
  have hr (u : D) (x : E) : e (r u x) = u.val (e x) := e.apply_symm_apply _
  let f (u : D) : Gal(E/K) := AlgEquiv.ofRingEquiv (f := r u) (by
    intro a
    apply e.injective
    rw [hr]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp u.2.2 _
      ((show i.fieldRange ≤ M from le_sup_left) (show i a ∈ i.fieldRange from ⟨a, rfl⟩)))
  have hf (u : D) (x : E) : e (f u x) = u.val (e x) := hr u x
  let φ : D →* Gal(E/K) :=
    { toFun := f
      map_one' := by ext x; apply e.injective; rw [hf]; rfl
      map_mul' := by
        intro u v; ext x; apply e.injective; rw [hf, AlgEquiv.mul_apply, hf, hf]; rfl }
  have hφ : Function.Injective φ := by
    intro u v h
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hf, ← hf]; exact congrArg e (DFunLike.congr_fun h x)
  have hD (u : D) : φ u ∈ A.decompositionSubgroup K := by
    have hB := MulAction.mem_stabilizer_iff.mp u.2.1
    have hm (x : E) : x ∈ A ↔ e x ∈ B := by
      change x ∈ A ↔ e.symm (e x) ∈ A
      rw [RingEquiv.symm_apply_apply]
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, hm, hm x,
      ← ValuationSubring.smul_mem_pointwise_smul_iff (g := u.val), hB, AlgEquiv.smul_def,
      ← hf, show f u = φ u from rfl, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  obtain ⟨a, ha', b, hb', c, hc', d, hd', hn⟩ := nonmetabelian_over_rat hp hb M hM
  let u : D := ⟨a, ha'⟩
  let v : D := ⟨b, hb'⟩
  let w : D := ⟨c, hc'⟩
  let t : D := ⟨d, hd'⟩
  refine ⟨φ u, hD u, φ v, hD v, φ w, hD w, φ t, hD t, fun he => hn ?_⟩
  have hh : ⁅⁅u, v⁆, ⁅w, t⁆⁆ = 1 := hφ (by simpa only [commutatorElement_def, map_mul, map_inv,
    map_one] using he)
  exact congrArg Subtype.val hh

omit [IsSepClosure K E] in
private theorem pow_fix_of_open {g : Gal(E/K)} {p : ℕ} (hg : ∀ x : E, ∃ n : ℕ, (g ^ (p ^ n)) x = x)
    {H : Subgroup Gal(E/K)} (ho : IsOpen (H : Set Gal(E/K))) : ∃ n : ℕ, g ^ (p ^ n) ∈ H := by
  obtain ⟨F, hF, hle⟩ := (krullTopology_mem_nhds_one_iff K E (H : Set Gal(E/K))).mp
    (ho.mem_nhds H.one_mem)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : NumberField F := NumberField.of_module_finite K F
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ F
  obtain ⟨n, hn⟩ := hg x
  refine ⟨n, hle ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  let U := agreeOn ((g ^ (p ^ n)).toRingEquiv.toRingHom.comp (algebraMap F E)) (algebraMap F E)
  have he : ℚ⟮x⟯ ≤ U := IntermediateField.adjoin_simple_le_iff.mpr hn
  rw [hx] at he
  exact he (show (⟨a, ha⟩ : F) ∈ (⊤ : IntermediateField ℚ F) from trivial)

end Characteristic

section TameQuotients
open IsLocalRing

-- Compactness reduces a pointwise implication with open conclusion to finitely many tests.
private theorem finite_test {K E : Type*} [Field K] [Field E] [Algebra K E] [IsSepClosure K E]
    (S : Set Gal(E/K)) (hs : IsClosed S) (U : Set Gal(E/K)) (hu : IsOpen U)
    (P : E → E → Prop) (h : ∀ g ∈ S, (∀ x, P x (g x)) → g ∈ U) :
    ∃ T : Finset E, ∀ g ∈ S, (∀ x ∈ T, P x (g x)) → g ∈ U := by
  let W (x : E) : Set Gal(E/K) := {g | ¬ P x (g x)}
  have ho (x : E) : IsOpen (W x) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hopen : IsOpen (MulAction.stabilizer Gal(E/K) x : Set Gal(E/K)) :=
      stabilizer_isOpen_of_isIntegral x
    have hloc : ∀ᶠ v : Gal(E/K) in nhds g, g⁻¹ * v ∈ MulAction.stabilizer Gal(E/K) x :=
      (hopen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    filter_upwards [hloc] with v hv
    have he : g⁻¹ (v x) = x := MulAction.mem_stabilizer_iff.mp hv
    change ¬ P x (v x)
    rwa [g.symm_apply_eq.mp he]
  have hc : S ∩ Uᶜ ⊆ ⋃ x, W x := by
    rintro g ⟨hgs, hgu⟩
    by_contra hn
    apply hgu
    exact h g hgs fun x => Classical.byContradiction fun hx => hn (Set.mem_iUnion.mpr ⟨x, hx⟩)
  obtain ⟨T, ht⟩ := (hs.inter hu.isClosed_compl).isCompact.elim_finite_subcover W ho hc
  refine ⟨T, fun g hg hh => Classical.byContradiction fun hn => ?_⟩
  obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp (ht ⟨hg, hn⟩)
  exact hp (hh x hx)

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsSepClosure K E] [NumberField K]

omit [NumberField K] in
private theorem closed_decomposition (A : ValuationSubring E) :
    IsClosed (A.decompositionSubgroup K : Set Gal(E/K)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  obtain ⟨x, hx⟩ : ∃ x : E, ¬ (x ∈ A ↔ g x ∈ A) := by
    by_contra! he
    apply hg
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, he (g⁻¹ x),
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hopen : IsOpen (MulAction.stabilizer Gal(E/K) x : Set Gal(E/K)) :=
    stabilizer_isOpen_of_isIntegral x
  have hloc : ∀ᶠ v : Gal(E/K) in nhds g, g⁻¹ * v ∈ MulAction.stabilizer Gal(E/K) x :=
    (hopen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [hloc] with v hv
  intro he
  have hv' : g⁻¹ (v x) = x := MulAction.mem_stabilizer_iff.mp hv
  apply hx
  rw [← g.symm_apply_eq.mp hv', ← ValuationSubring.smul_mem_pointwise_smul_iff (g := v),
    MulAction.mem_stabilizer_iff.mp he, AlgEquiv.smul_def]

private theorem wild_powers_on_set {A : ValuationSubring E} {u : Gal(E/K)}
    (hu : u ∈ A.decompositionSubgroup K) (hi : ∀ x ∈ A, A.valuation (u x - x) < 1)
    (x : E) (hx : x ≠ 0) : ∃ ζ : ResidueField A,
      ∀ n : ℕ, ∃ a : A, (a : E) = (u ^ n) x / x ∧ residue A a = ζ ^ n := by
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hm (n : ℕ) : (u ^ n) x / x ∈ A := by
    rw [← A.valuation_le_one_iff, map_div₀,
      A.valuation_map_eq_of_mem_decompositionSubgroup (Subgroup.pow_mem _ hu n), div_self h0]
  let a (n : ℕ) : A := ⟨(u ^ n) x / x, hm n⟩
  refine ⟨residue A (a 1), fun n => ⟨a n, rfl, ?_⟩⟩
  induction n with
  | zero =>
    have he : a 0 = 1 := Subtype.ext (by simp [a, hx])
    rw [he, map_one, pow_zero]
  | succ n ih =>
    let v : A.decompositionSubgroup K := ⟨u, hu⟩
    have hr : residue A (v • a n) = residue A (a n) :=
      Ideal.Quotient.eq.mpr ((ValuationSubring.valuation_lt_one_iff A _).mpr (hi _ (a n).2))
    have he : a (n + 1) = (v • a n) * a 1 := by
      apply Subtype.ext
      change (u ^ (n + 1)) x / x = u ((u ^ n) x / x) * ((u ^ 1) x / x)
      rw [pow_succ', AlgEquiv.mul_apply, map_div₀, pow_one,
        div_mul_div_cancel₀ ((map_ne_zero _).mpr hx)]
    rw [he, map_mul, hr, ih, pow_succ]

private theorem conjugate_ratio {A : ValuationSubring E} {u g : Gal(E/K)}
    (hu : u ∈ A.decompositionSubgroup K) (hi : ∀ x ∈ A, A.valuation (u x - x) < 1)
    (hg : g ∈ A.decompositionSubgroup K) (x : E) (hx : x ≠ 0)
    (a : A) (ha : (a : E) = u x / x) : ∃ b : A, (b : E) = (g * u * g⁻¹) x / x ∧
      residue A b = (⟨g, hg⟩ : A.decompositionSubgroup K) • residue A a := by
  let y := g⁻¹ x
  have hy0 : y ≠ 0 := (map_ne_zero _).mpr hx
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hy : A.valuation y = A.valuation x :=
    A.valuation_map_eq_of_mem_decompositionSubgroup (Subgroup.inv_mem _ hg) x
  let r : A := ⟨y / x, by rw [← A.valuation_le_one_iff, map_div₀, hy, div_self h0]⟩
  let s : A := ⟨u y / y, by rw [← A.valuation_le_one_iff, map_div₀,
    A.valuation_map_eq_of_mem_decompositionSubgroup hu, hy, div_self h0]⟩
  have hr0 : residue A r ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    change ¬ A.valuation (y / x) < 1
    rw [map_div₀, hy, div_self h0]; exact lt_irrefl _
  have hr : residue A ((⟨u, hu⟩ : A.decompositionSubgroup K) • r) = residue A r :=
    Ideal.Quotient.eq.mpr ((ValuationSubring.valuation_lt_one_iff A _).mpr (hi _ r.2))
  have he : s * r = ((⟨u, hu⟩ : A.decompositionSubgroup K) • r) * a := by
    apply Subtype.ext
    change u y / y * (y / x) = u (y / x) * (a : E)
    rw [ha, map_div₀]
    have hu0 := (map_ne_zero u).mpr hx
    field_simp
  have he' := congrArg (residue A) he
  rw [map_mul, map_mul, hr, mul_comm (residue A r)] at he'
  have hs := mul_right_cancel₀ hr0 he'
  refine ⟨(⟨g, hg⟩ : A.decompositionSubgroup K) • s, ?_, ?_⟩
  · change g (u (g⁻¹ x) / g⁻¹ x) = _
    rw [map_div₀, ← AlgEquiv.mul_apply g g⁻¹, mul_inv_cancel, AlgEquiv.one_apply,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  · rw [← hs]; rfl

private theorem finite_residue_action {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) (S : Finset (ResidueField A)) (g : A.decompositionSubgroup K) :
    ∃ n : ℕ, ∀ x ∈ S, g • x = x ^ (p ^ n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  let : Algebra (ZMod p) (ResidueField A) := (ZMod.castHom (dvd_refl p) (ResidueField A)).toAlgebra
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField A) :=
    ValuationSubring.algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat E A p
  let L := IntermediateField.adjoin (ZMod p) (S : Set (ResidueField A))
  have : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite L := Module.finite_of_finite (ZMod p)
  let r : Gal(ResidueField A/ZMod p) :=
    AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingAut _ _ g) (by
      intro a
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast])
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) L).2
    (r.restrictNormal L)
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  have hpow (m : ℕ) (a : L) : (f ^ m) a = a ^ (p ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change (a ^ (p ^ m)) ^ (Fintype.card (ZMod p)) = _
      rw [ZMod.card, ← pow_mul, pow_succ]
  refine ⟨n, fun x hx => ?_⟩
  let a : L := ⟨x, IntermediateField.subset_adjoin (ZMod p) _ hx⟩
  have ht : (r.restrictNormal L a : ResidueField A) = g • x := AlgEquiv.restrictNormal_apply L r a
  change f ^ (n : ℕ) = r.restrictNormal L at hn
  rw [← ht, ← hn, hpow, IntermediateField.coe_pow]

private theorem four_residue_action {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) (S : Finset (ResidueField A)) (g : A.decompositionSubgroup K)
    {i : E} (hi : i ^ 2 = -1) (hg : (g : Gal(E/K)) i = i) :
    ∃ k : ℕ, ∀ x ∈ S, g • x = x ^ (4 * k + 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  have hiA : i ∈ A := by
    rw [← A.valuation_le_one_iff]
    have hv : A.valuation i ^ 2 = 1 := by rw [← map_pow, hi, Valuation.map_neg, map_one]
    exact le_of_not_gt fun h => hv.not_gt (one_lt_pow₀ h two_ne_zero)
  let a : A := ⟨i, hiA⟩
  let ζ := residue A a
  have hz : ζ ^ 2 = -1 := by
    have he : a ^ 2 = -1 := Subtype.ext hi
    unfold ζ; rw [← map_pow, he, map_neg, map_one]
  have hn : (-1 : ResidueField A) ≠ 1 := by
    intro h
    have ht : (2 : ResidueField A) = 0 := by
      rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h
    have hh : ((2 : ℕ) : ResidueField A) = 0 := by simpa using ht
    exact Nat.not_dvd_of_pos_of_lt two_pos hp2 ((CharP.cast_eq_zero_iff _ p 2).mp hh)
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hz; simp at hz
  have h4 : ζ ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hz]; simp
  have h1 : g • ζ = ζ := congrArg (residue A) (show g • a = a from Subtype.ext hg)
  obtain ⟨n, hn'⟩ := finite_residue_action hp ha (insert ζ S) g
  have he := (hn' ζ (by simp)).symm.trans h1
  have hd : p ^ n % 4 = 1 := by
    have hv : ζ ^ (p ^ n % 4) = ζ := by
      conv_rhs => rw [← he, ← Nat.mod_add_div (p ^ n) 4, pow_add, pow_mul, h4, one_pow, mul_one]
    have hh := Nat.mod_lt (p ^ n) (by decide : 0 < 4)
    have hne : ζ ≠ 1 := by intro h; rw [h, one_pow] at hz; exact hn hz.symm
    interval_cases w : p ^ n % 4
    · rw [pow_zero] at hv; exact (hne hv.symm).elim
    · rfl
    · rw [sq] at hv; exact (hne (mul_left_cancel₀ hζ0 (hv.trans (mul_one _).symm))).elim
    · rw [pow_succ, hz] at hv
      exact (hn (mul_right_cancel₀ hζ0 (hv.trans (one_mul _).symm))).elim
  refine ⟨p ^ n / 4, fun x hx => ?_⟩
  rw [hn' x (Finset.mem_insert_of_mem hx), show 4 * (p ^ n / 4) + 1 = p ^ n by omega]

-- In an exponent-four quotient, inertia is central when fourth roots of unity are fixed.
private theorem exponent_four_inertia {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) {J N : Subgroup Gal(E/K)} (hclosed : IsClosed (J : Set Gal(E/K)))
    (hD : J ≤ A.decompositionSubgroup K) (ho : IsOpen (N : Set Gal(E/K)))
    (hn : J ≤ Subgroup.normalizer N) (h4 : ∀ g ∈ J, g ^ 4 ∈ N)
    {i : E} (hi : i ^ 2 = -1) (hfix : ∀ g ∈ J, g i = i)
    {g u : Gal(E/K)} (hg : g ∈ J) (hu : u ∈ J) (hI : ∀ x ∈ A, A.valuation (u x - x) < 1) :
    ⁅g, u⁆ ∈ N := by
  classical
  have hwild (v : Gal(E/K)) (hv : v ∈ J)
      (h : ∀ x : E, x ≠ 0 → A.valuation (v x - x) < A.valuation x) : v ∈ N := by
    obtain ⟨n, hn'⟩ := pow_fix_of_open (wild_pow_fix ha h) ho
    have hc : Nat.Coprime (p ^ n) 4 := by
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      exact h2.pow n 2
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hc
    have ht := N.mul_mem (N.zpow_mem hn' a) (N.zpow_mem (h4 v hv) b)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm _ a, mul_comm _ b, hab, zpow_one] at ht
    exact ht
  obtain ⟨T, hT⟩ := finite_test _ hclosed _ ho
    (fun x y => x ≠ 0 → A.valuation (y - x) < A.valuation x) hwild
  have hchoose (x : E) : ∃ a : A, (a : E) = u x / x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    exact ⟨⟨_, (A.valuation_le_one_iff _).mp (by rw [map_div₀,
      A.valuation_map_eq_of_mem_decompositionSubgroup (hD hu),
        div_self ((Valuation.ne_zero_iff _).mpr hx)])⟩, rfl⟩
  choose a ha' using hchoose
  let s : A.decompositionSubgroup K := ⟨g, hD hg⟩
  obtain ⟨k, hk⟩ := four_residue_action hp hp2 ha
    (T.image fun x => residue A (a x)) s hi (hfix g hg)
  let n := 4 * k + 1
  let w := g * u * g⁻¹
  have hw : w ∈ J := J.mul_mem (J.mul_mem hg hu) (J.inv_mem hg)
  have hmem : w⁻¹ * u ^ n ∈ N := by
    refine hT _ (J.mul_mem (J.inv_mem hw) (J.pow_mem hu _)) ?_
    intro x hx h0
    obtain ⟨ζ, hζ⟩ := wild_powers_on_set (hD hu) hI x h0
    obtain ⟨b, hb, hres⟩ := conjugate_ratio (hD hu) hI (hD hg) x h0 (a x) (ha' x)
    obtain ⟨c, hc, hc'⟩ := hζ n
    obtain ⟨d, hd, hd'⟩ := hζ 1
    have he : d = a x := Subtype.ext (by rw [hd, pow_one, ha'])
    rw [he, pow_one] at hd'
    have heq : residue A b = residue A c := by
      rw [hres, hc', ← hd']
      exact hk _ (Finset.mem_image_of_mem _ hx)
    have hlt := (ValuationSubring.valuation_lt_one_iff A (c - b)).mp (Ideal.Quotient.eq.mp heq.symm)
    change A.valuation ((c : E) - (b : E)) < 1 at hlt
    rw [hc, hb, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0))] at hlt
    rw [← A.valuation_map_eq_of_mem_decompositionSubgroup (hD hw) ((w⁻¹ * u ^ n) x - x),
      map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    exact hlt
  have hpow : u ^ (4 * k) ∈ N := by rw [pow_mul]; exact N.pow_mem (h4 u hu) _
  rw [show n = 4 * k + 1 from rfl, pow_succ', ← mul_assoc] at hmem
  have hcancel : w⁻¹ * u ∈ N := by
    simpa using N.mul_mem hmem (N.inv_mem hpow)
  have ht := (Subgroup.mem_normalizer_iff.mp (hn hu) _).mp (N.inv_mem hcancel)
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at ht
  exact ht

private theorem finite_residue_generator {p : ℕ} (hp : p.Prime) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) {J : Subgroup Gal(E/K)} (hD : J ≤ A.decompositionSubgroup K)
    (S : Finset E) : ∃ τ ∈ J, ∀ u ∈ J, ∃ n : ℤ, ∀ x ∈ S, x ∈ A →
      A.valuation ((u * (τ ^ n)⁻¹) x - x) < 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : CharP (ResidueField A) p := A.charP_residueField_of_liesOverPrime p ha
  let : Algebra (ZMod p) (ResidueField A) := (ZMod.castHom (dvd_refl p) (ResidueField A)).toAlgebra
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField A) :=
    ValuationSubring.algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat E A p
  let r (x : E) : ResidueField A := if hx : x ∈ A then residue A ⟨x, hx⟩ else 0
  let L := IntermediateField.adjoin (ZMod p) (S.image r : Set (ResidueField A))
  have : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite L := Module.finite_of_finite (ZMod p)
  let ι := Subgroup.inclusion hD
  let f (u : J) : Gal(ResidueField A/ZMod p) :=
    AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingAut _ _ (ι u)) (by
      intro a
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast])
  have hc (u : J) (a : L) :
    ((f u).restrictNormal L a : ResidueField A) = ι u • (a : ResidueField A) :=
    AlgEquiv.restrictNormal_apply L (f u) a
  let P : J →* Gal(L/ZMod p) :=
    { toFun := fun u => (f u).restrictNormal L
      map_one' := by ext a; rw [hc, map_one, one_smul]; rfl
      map_mul' := by
        intro u v; ext a; rw [hc, map_mul, mul_smul, AlgEquiv.mul_apply, hc, hc] }
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := P.range)
  obtain ⟨τ, ht⟩ := w.property
  refine ⟨τ, τ.property, fun u hu => ?_⟩
  let v : J := ⟨u, hu⟩
  obtain ⟨n, hn⟩ := hw (P.rangeRestrict v)
  have he : P τ ^ n = P v := by rw [ht]; exact congrArg Subtype.val hn
  have he' : P (v * (τ ^ n)⁻¹) = 1 := by rw [map_mul, map_inv, map_zpow, he, mul_inv_cancel]
  refine ⟨n, fun x hx hxA => ?_⟩
  let a : A := ⟨x, hxA⟩
  have haL : residue A a ∈ L := by
    have hh : r x ∈ L := IntermediateField.subset_adjoin (ZMod p) _ (Finset.mem_image_of_mem r hx)
    simpa [r, hxA, a] using hh
  let b : L := ⟨residue A a, haL⟩
  have hfix : ι (v * (τ ^ n)⁻¹) • residue A a = residue A a := by
    have h := hc (v * (τ ^ n)⁻¹) b
    change (P (v * (τ ^ n)⁻¹) b : ResidueField A) = _ at h
    rw [he', AlgEquiv.one_apply] at h
    exact h.symm
  have hmem : ι (v * (τ ^ n)⁻¹) • a - a ∈ maximalIdeal A := Ideal.Quotient.eq.mp hfix
  exact (ValuationSubring.valuation_lt_one_iff A _).mp hmem

-- Modulo central inertia, the action on the finite set of residue tests is cyclic.
private theorem exponent_four_abelian {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring E}
    (ha : A.LiesOverPrime p) {J N : Subgroup Gal(E/K)} (hclosed : IsClosed (J : Set Gal(E/K)))
    (hD : J ≤ A.decompositionSubgroup K) (ho : IsOpen (N : Set Gal(E/K)))
    (hn : J ≤ Subgroup.normalizer N) (h4 : ∀ g ∈ J, g ^ 4 ∈ N)
    {i : E} (hi : i ^ 2 = -1) (hfix : ∀ g ∈ J, g i = i) :
    ∀ g ∈ J, ∀ u ∈ J, ⁅g, u⁆ ∈ N := by
  classical
  let C : Set Gal(E/K) := {u | ∀ g ∈ J, ⁅g, u⁆ ∈ N}
  have hc : IsOpen C := by
    obtain ⟨L, hL, hnorm, hle⟩ := (krullTopology_mem_nhds_one_iff_of_normal K E _).mp
      (ho.mem_nhds N.one_mem)
    have hnormal := (InfiniteGalois.normal_iff_isGalois L).mpr
      (show IsGalois K L from ⟨⟩)
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have ht : ∀ᶠ w : Gal(E/K) in nhds v, w * v⁻¹ ∈ L.fixingSubgroup :=
      (L.fixingSubgroup_isOpen.preimage (continuous_id.mul continuous_const)).mem_nhds (by simp)
    filter_upwards [ht] with w hw
    intro g hg
    have h1 := hnormal.conj_mem (w * v⁻¹) hw g
    have h2 := L.fixingSubgroup.inv_mem hw
    have he : ⁅g, w⁆ = (g * (w * v⁻¹) * g⁻¹) * ⁅g, v⁆ * (w * v⁻¹)⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [he]; exact N.mul_mem (N.mul_mem (hle h1) (hv g hg)) (hle h2)
  obtain ⟨T, hT⟩ := finite_test _ hclosed C hc (fun x y => x ∈ A → A.valuation (y - x) < 1)
    (fun u hu h g hg => exponent_four_inertia hp hp2 ha hclosed hD ho hn h4 hi hfix hg hu h)
  obtain ⟨τ, hτ, hgen⟩ := finite_residue_generator hp ha hD T
  intro g hg u hu
  obtain ⟨m, hm⟩ := hgen g hg
  obtain ⟨n, hn'⟩ := hgen u hu
  let a := g * (τ ^ m)⁻¹
  let b := u * (τ ^ n)⁻¹
  have haJ : a ∈ J := J.mul_mem hg (J.inv_mem (J.zpow_mem hτ _))
  have hbJ : b ∈ J := J.mul_mem hu (J.inv_mem (J.zpow_mem hτ _))
  have haC := hT a haJ hm
  have hbC := hT b hbJ hn'
  have h1 : ⁅a, u⁆ ∈ N := by rw [← commutatorElement_inv]; exact N.inv_mem (haC u hu)
  have h2 : ⁅τ ^ m, u⁆ ∈ N := by
    have h2 := hbC _ (J.zpow_mem hτ m)
    have he : u = b * τ ^ n := by unfold b; group
    rw [he, commutatorElement_mul_right_eq_mul_conj,
      (Commute.refl τ).zpow_zpow m n |>.commutator_eq]
    simpa using h2
  rw [show g = a * τ ^ m by unfold a; group, commutatorElement_mul_left_eq_conj_mul]
  exact N.mul_mem ((Subgroup.mem_normalizer_iff.mp (hn haJ) _).mp h2) h1
end TameQuotients

section BinaryNorm

private theorem place_of_rigid_squares {F : Type*} [Field F] (hi : IsSquare (-1 : F))
    (hr : ∀ x : F, ¬ IsSquare x → IsSquare (1 + x) ∨ IsSquare (x * (1 + x)))
    (hm : ∃ x y : F, ¬ IsSquare x ∧ ¬ IsSquare y ∧ ¬ IsSquare (x * y)) :
    ∃ V : ValuationSubring F, V ≠ ⊤ ∧ PrincipalSquares V ∧ ∃ a : F, ¬ IsSquare a := by
  classical
  let N := (powMonoidHom (α := Fˣ) 2).range
  have : N.Normal := by
    constructor; intro n hn g; simpa [mul_comm, mul_left_comm, mul_assoc] using hn
  let : CommGroup (Fˣ ⧸ N) := inferInstance
  let c : F → (Fˣ ⧸ N) := fun x => if hx : x = 0 then 1 else QuotientGroup.mk (Units.mk0 x hx)
  have h0 : c 0 = 1 := by simp [c]
  have hsq (x : F) : c x = 1 ↔ IsSquare x := by
    by_cases hx : x = 0
    · subst x; exact iff_of_true h0 ⟨0, by simp⟩
    simp only [c, dite_eq_right hx, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨(a : Fˣ), by simpa [sq] using (congrArg Units.val ha.symm)⟩
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := fun e => hx (by rw [ha, e, zero_mul])
      exact ⟨Units.mk0 _ ha0, Units.ext (show a ^ 2 = x by rw [sq, ← ha])⟩
  have hmul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = c x * c y := by
    simp only [c, dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy]
    exact congrArg (QuotientGroup.mk (s := N)) (Units.ext (rfl : x * y = x * y))
  have hs (x : F) : c x * c x = 1 := by
    by_cases hx : x = 0
    · simp [hx, h0]
    rw [← hmul hx hx]; exact (hsq _).mpr ⟨x, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hm
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have h : RigidColour c := by
    refine ⟨h0, (hsq _).mpr ⟨1, by simp⟩, ?_, hmul, ?_, hs, ?_, fun {_} => (hsq _).mp,
      ⟨a, b, (hsq _).not.mpr ha, (hsq _).not.mpr hb, fun he => hab ((hsq _).mp ?_)⟩⟩
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      rw [← neg_one_mul, hmul (neg_ne_zero.mpr one_ne_zero) hx, (hsq _).mpr hi, one_mul]
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      apply mul_left_cancel (a := c x)
      rw [hs, ← hmul hx (inv_ne_zero hx), mul_inv_cancel₀ hx]
      exact (hsq _).mpr ⟨1, by simp⟩
    · intro x hx
      have hn := (hsq _).not.mp hx
      have hx0 : x ≠ 0 := by intro h; exact hx (h ▸ h0)
      have h1 : 1 + x ≠ 0 := fun h => hn ((eq_neg_of_add_eq_zero_right h).symm ▸ hi)
      rcases hr x hn with h1'|h1'
      · exact .inl ((hsq _).mpr h1')
      right
      apply mul_left_cancel (a := c x)
      rw [hs, ← hmul hx0 h1]; exact (hsq _).mpr h1'
    · rw [hmul ha0 hb0, he, hs]
  obtain ⟨V, hv, hV⟩ := h.valuation
  exact ⟨V, hv, hV, a, ha⟩

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def FourAbelian (J : Subgroup Gal(E/K)) : Prop :=
  ∀ N : Subgroup Gal(E/K), IsOpen (N : Set Gal(E/K)) → J ≤ Subgroup.normalizer N →
    (∀ g ∈ J, g ^ 4 ∈ N) → ∀ g ∈ J, ∀ u ∈ J, ⁅g, u⁆ ∈ N

-- The action on the four roots of the iterated quadratic has exponent dividing four.
private theorem commute_radical [IsSepClosure K E] {J : Subgroup Gal(E/K)} (hJ : FourAbelian J)
    {x : E} (hx : ∀ g ∈ J, g x = x) {b : E} (hb : (b ^ 2 - 1) ^ 2 = x)
    {g h : Gal(E/K)} (hg : g ∈ J) (hh : h ∈ J) : g (h b) = h (g b) := by
  let P := (Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C x
  let S := P.rootSet E
  have hP : P ≠ 0 := by
    have ht : P = (Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C x := rfl
    have hdeg : P.natDegree = 4 := by
      have hn : (Polynomial.X ^ 2 - 1 : Polynomial E).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      rw [ht, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_pow, hn]
    intro he; simp [he] at hdeg
  have hS (z : E) : z ∈ S ↔ (z ^ 2 - 1) ^ 2 = x := by
    unfold S
    rw [Polynomial.mem_rootSet, and_iff_right hP]
    simp [P, sub_eq_zero]
  have : Finite S := (P.rootSet_finite _).to_subtype
  let M := IntermediateField.adjoin K S
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have hmem (u : Gal(E/K)) : u ∈ M.fixingSubgroup ↔ ∀ z ∈ S, u z = z := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact IntermediateField.forall_mem_adjoin_smul_eq_self_iff K u
  have hact (u : Gal(E/K)) (hu : u ∈ J) (z : E) (hz : z ∈ S) : u z ∈ S := by
    rw [hS] at hz ⊢
    simpa only [map_pow, map_sub, map_one, hx u hu] using congrArg u hz
  have hconj (u : Gal(E/K)) (hu : u ∈ J) (v : Gal(E/K)) (hv : v ∈ M.fixingSubgroup) :
      u * v * u⁻¹ ∈ M.fixingSubgroup := by
    rw [hmem] at hv ⊢
    intro z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hv _ (hact _ (J.inv_mem hu) z hz),
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hn : J ≤ Subgroup.normalizer M.fixingSubgroup := by
    intro u hu
    rw [Subgroup.mem_normalizer_iff]
    exact fun v => ⟨hconj u hu v, fun hv => by simpa [mul_assoc] using hconj _ (J.inv_mem hu) _ hv⟩
  have h4 (u : Gal(E/K)) (hu : u ∈ J) : u ^ 4 ∈ M.fixingSubgroup := by
    rw [hmem]
    intro z hz
    have hpow (y : E) (hy : u (y ^ 2) = y ^ 2) : (u ^ 2) y = y := by
      rw [map_pow] at hy
      rw [sq, AlgEquiv.mul_apply]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h <;> simp [h]
    have h1 : (u ^ 2) (z ^ 2 - 1) = z ^ 2 - 1 := hpow _ (by rw [(hS z).mp hz, hx u hu])
    rw [map_sub, map_one, sub_left_inj] at h1
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq (u ^ 2), AlgEquiv.mul_apply]
    rw [map_pow] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h|h <;> simp only [h, map_neg, neg_neg]
  have hcomm := hJ M.fixingSubgroup M.fixingSubgroup_isOpen hn h4 g hg h hh
  have he := (hmem _).mp hcomm _ (hact _ hh _ (hact _ hg _ ((hS _).mpr hb)))
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, commutatorElement_def,
    show g * h * g⁻¹ * h⁻¹ * h * g = g * h by group, AlgEquiv.mul_apply] at he
  exact he

private theorem rigid_of_four [NumberField K] [IsSepClosure K E] {J : Subgroup Gal(E/K)}
    (hJ : FourAbelian J) (hi : IsSquare (-1 : IntermediateField.fixedField J))
    (x : IntermediateField.fixedField J) (hx : ¬ IsSquare x) :
    IsSquare (1 + x) ∨ IsSquare (x * (1 + x)) := by
  let F := IntermediateField.fixedField J
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-(x : E)) two_pos
  obtain ⟨g, hg, hgβ⟩ : ∃ g ∈ J, g β ≠ β := by
    by_contra! h
    have hmem : β ∈ F := (IntermediateField.mem_fixedField_iff _ _).mpr h
    have hs : IsSquare (-x) := ⟨⟨β, hmem⟩, Subtype.ext (by
      change -(x : E) = β * β; rw [← sq, hβ])⟩
    exact hx (by simpa using hi.mul hs)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 + β) two_pos
  have h0 (u : Gal(E/K)) (hu : u ∈ J) : u (-(x : E)) = -(x : E) := by
    rw [map_neg, (IntermediateField.mem_fixedField_iff _ _).mp x.2 u hu]
  have hsign (u : Gal(E/K)) (hu : u ∈ J) : u β = β ∨ u β = -β :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hβ, h0 u hu])
  have hneg := (hsign _ hg).resolve_left hgβ
  let v := b * g b
  have hv : v ^ 2 = 1 + (x : E) := by
    unfold v
    rw [mul_pow, ← map_pow, hb, map_add, map_one, hneg]
    linear_combination -hβ
  have hfix (u : Gal(E/K)) (hu : u ∈ J) (huβ : u β = β) : u v = v := by
    have he : u b = b ∨ u b = -b := sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hb, map_add, map_one, huβ])
    have hcomm := commute_radical hJ h0 (b := b) (by rw [hb, add_sub_cancel_left, hβ]) hu hg
    unfold v
    rw [map_mul, hcomm]
    rcases he with he|he <;> simp [he]
  have hflip (u : Gal(E/K)) (hu : u ∈ J) (huβ : u β = -β) : u v = g v := by
    have he : (g⁻¹ * u) β = β := by
      rw [AlgEquiv.mul_apply, huβ, ← hneg, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have h := hfix (g⁻¹ * u) (J.mul_mem (J.inv_mem hg) hu) he
    rw [AlgEquiv.mul_apply] at h
    exact g.symm_apply_eq.mp h
  have hgv : g v = v ∨ g v = -v := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hv, map_add, map_one, (IntermediateField.mem_fixedField_iff _ _).mp x.2 g hg])
  rcases hgv with hgv|hgv
  · have hmem : v ∈ F := by
      rw [IntermediateField.mem_fixedField_iff]
      intro u hu
      exact (hsign u hu).elim (hfix u hu) (fun h => (hflip u hu h).trans hgv)
    exact .inl ⟨⟨v, hmem⟩, Subtype.ext (by change 1 + (x : E) = v * v; rw [← sq, hv])⟩
  · have hmem : β * v ∈ F := by
      rw [IntermediateField.mem_fixedField_iff]
      intro u hu
      rw [map_mul]
      rcases hsign u hu with he|he
      · rw [he, hfix u hu he]
      · rw [he, hflip u hu he, hgv, neg_mul_neg]
    have hs : IsSquare ((-x) * (1 + x)) := ⟨⟨β * v, hmem⟩, Subtype.ext (by
      change -(x : E) * (1 + (x : E)) = β * v * (β * v)
      rw [← sq, mul_pow, hβ, hv])⟩
    exact .inr (by simpa using hi.mul hs)

end BinaryNorm

section SquareTransfer
open IntermediateField
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def ManySquares (J : Subgroup Gal(E/K)) : Prop :=
  ∃ x y : IntermediateField.fixedField J, ¬ IsSquare x ∧ ¬ IsSquare y ∧ ¬ IsSquare (x * y)

private theorem nonsquare_iff_moves {J : Subgroup Gal(E/K)} (x : IntermediateField.fixedField J)
    {r : E} (hr : r ^ 2 = (x : E)) : ¬ IsSquare x ↔ ∃ g ∈ J, g r ≠ r := by
  constructor
  · intro h
    by_contra! hn
    exact h ⟨⟨r, (IntermediateField.mem_fixedField_iff _ _).mpr hn⟩,
      Subtype.ext (by change (x : E) = r * r; rw [← sq, hr])⟩
  · rintro ⟨g, hg, hne⟩ ⟨y, hy⟩
    have he : r ^ 2 = (y : E) ^ 2 := by rw [hr, hy, sq]; rfl
    have ht := (IntermediateField.mem_fixedField_iff _ _).mp y.2 g hg
    apply hne
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> simp [h, ht]

private theorem square_root_action {J : Subgroup Gal(E/K)} (x : IntermediateField.fixedField J)
    {r : E} (hr : r ^ 2 = (x : E)) {g : Gal(E/K)} (hg : g ∈ J) : g r = r ∨ g r = -r := by
  have ht := (IntermediateField.mem_fixedField_iff _ _).mp x.2 g hg
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hr, ht]

variable {L D : Type*} [Field L] [Field D] [Algebra L D] [IsSepClosure L D] [IsSepClosure K E]

-- Realise a quadratic sign character on the other field by a difference of two conjugates.
private theorem lift_sign (ϕ : Gal(E/K) ≃* Gal(D/L)) (he : IsHomeomorph ϕ)
    (J : Subgroup Gal(E/K)) (hJ : IsClosed (J : Set Gal(E/K)))
    (x : IntermediateField.fixedField J) (hx : ¬ IsSquare x) {r : E} (hr : r ^ 2 = (x : E)) :
    ∃ v : D, v ≠ 0 ∧ (∀ g ∈ J, g r = r → ϕ g v = v) ∧ (∀ g ∈ J, g r = -r → ϕ g v = -v) := by
  obtain ⟨u, hu, hne⟩ := (nonsquare_iff_moves x hr).mp hx
  have hneg := (square_root_action x hr hu).resolve_left hne
  let N := J ⊓ MulAction.stabilizer Gal(E/K) r
  have ho : IsOpen (MulAction.stabilizer Gal(E/K) r : Set Gal(E/K)) :=
    stabilizer_isOpen_of_isIntegral r
  have hN : IsClosed (N : Set Gal(E/K)) := hJ.inter (Subgroup.isClosed_of_isOpen _ ho)
  let H := N.map ϕ.toMonoidHom
  have hH : IsClosed (H : Set Gal(D/L)) := he.isClosedMap _ hN
  obtain ⟨b, hb, hub⟩ : ∃ b ∈ IntermediateField.fixedField H, ϕ u b ≠ b := by
    by_contra! hn
    have hm := (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hn
    have hh := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup Gal(D/L))
    change (IntermediateField.fixedField H).fixingSubgroup = H at hh
    rw [hh] at hm
    obtain ⟨k, hk, hku⟩ := hm
    have heq := ϕ.injective hku
    subst k
    exact hne (MulAction.mem_stabilizer_iff.mp hk.2)
  have hcoset (g k : Gal(E/K)) (hg : g ∈ J) (hk : k ∈ J) (he : g r = k r) : ϕ g b = ϕ k b := by
    have hm : k⁻¹ * g ∈ N := ⟨J.mul_mem (J.inv_mem hk) hg, MulAction.mem_stabilizer_iff.mpr (by
      change (k⁻¹ * g) r = r
      rw [AlgEquiv.mul_apply, he, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])⟩
    have hfix := (IntermediateField.mem_fixedField_iff _ _).mp hb (ϕ (k⁻¹ * g)) ⟨_, hm, rfl⟩
    rw [map_mul, map_inv, AlgEquiv.mul_apply] at hfix
    exact (ϕ k).symm_apply_eq.mp hfix
  refine ⟨b - ϕ u b, sub_ne_zero.mpr (Ne.symm hub), ?_, ?_⟩
  · intro g hg he
    have h1 := hcoset g 1 hg J.one_mem he
    have h2 := hcoset (g * u) u (J.mul_mem hg hu) hu (by rw [AlgEquiv.mul_apply, hneg, map_neg, he])
    rw [map_one, AlgEquiv.one_apply] at h1
    rw [map_mul, AlgEquiv.mul_apply] at h2
    rw [map_sub, h1, h2]
  · intro g hg he
    have h1 := hcoset g u hg hu (he.trans hneg.symm)
    have h2 := hcoset (g * u) 1 (J.mul_mem hg hu) J.one_mem (by
      rw [AlgEquiv.mul_apply, hneg, map_neg, he, neg_neg, AlgEquiv.one_apply])
    rw [map_mul, AlgEquiv.mul_apply, map_one, AlgEquiv.one_apply] at h2
    rw [map_sub, h1, h2, neg_sub]

private theorem transfer_many [NumberField K] [NumberField L]
    (ϕ : Gal(E/K) ≃* Gal(D/L)) (he : IsHomeomorph ϕ) (J : Subgroup Gal(E/K))
    (hJ : IsClosed (J : Set Gal(E/K))) (hm : ManySquares J) :
      ManySquares (J.map ϕ.toMonoidHom) := by
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap L D).injective
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  obtain ⟨a, b, ha, hb, hab⟩ := hm
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a : E) two_pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (b : E) two_pos
  obtain ⟨r, hr0, hr, hr'⟩ := lift_sign ϕ he J hJ a ha hx
  obtain ⟨s, hs0, hs, hs'⟩ := lift_sign ϕ he J hJ b hb hy
  let F := IntermediateField.fixedField (J.map ϕ.toMonoidHom)
  have fix {α : IntermediateField.fixedField J} {z : E} {v : D} (hz : z ^ 2 = (α : E))
      (h1 : ∀ g ∈ J, g z = z → ϕ g v = v) (h2 : ∀ g ∈ J, g z = -z → ϕ g v = -v) : v ^ 2 ∈ F := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    change ϕ g (v ^ 2) = _
    rw [map_pow]
    exact (square_root_action α hz hg).elim (fun h => by rw [h1 g hg h])
      fun h => by rw [h2 g hg h, neg_sq]
  let R : F := ⟨r ^ 2, fix hx hr hr'⟩
  let S : F := ⟨s ^ 2, fix hy hs hs'⟩
  have move {α : IntermediateField.fixedField J} {z : E} {v : D} (hz : z ^ 2 = (α : E))
      (hn : ¬ IsSquare α) (hv : v ≠ 0) (h2 : ∀ g ∈ J, g z = -z → ϕ g v = -v) :
      ∃ g ∈ J.map ϕ.toMonoidHom, g v ≠ v := by
    obtain ⟨g, hg, hm⟩ := (nonsquare_iff_moves α hz).mp hn
    refine ⟨ϕ g, ⟨g, hg, rfl⟩, ?_⟩
    rw [h2 g hg ((square_root_action α hz hg).resolve_left hm)]
    exact neg_ne_self.mpr hv
  refine ⟨R, S, (nonsquare_iff_moves R (r := r) rfl).mpr (move hx ha hr0 hr'),
    (nonsquare_iff_moves S (r := s) rfl).mpr (move hy hb hs0 hs'), ?_⟩
  apply (nonsquare_iff_moves (R * S) (r := r * s) (by rw [mul_pow]; rfl)).mpr
  obtain ⟨g, hg, hne⟩ :=
    (nonsquare_iff_moves (a * b) (r := x * y) (by rw [mul_pow, hx, hy]; rfl)).mp hab
  refine ⟨ϕ g, ⟨g, hg, rfl⟩, ?_⟩
  rw [map_mul] at hne ⊢
  have ht := neg_ne_self.mpr (mul_ne_zero hr0 hs0)
  rcases square_root_action a hx hg with h|h <;> rcases square_root_action b hy hg with h'|h'
  · exact (hne (by rw [h, h'])).elim
  · rw [hr g hg h, hs' g hg h', mul_neg]; exact ht
  · rw [hr' g hg h, hs g hg h', neg_mul]; exact ht
  · exact (hne (by rw [h, h', neg_mul_neg])).elim
end SquareTransfer

section LocalClasses
open IntermediateField
local notation "Qbar" => AlgebraicClosure ℚ
local notation "GQ" => Gal(AlgebraicClosure ℚ/ℚ)

-- A power of Frobenius bounds the orders of the roots of unity of two-power order.
private theorem top_two_power {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring Qbar}
    (ha : A.LiesOverPrime p) (M F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M]
    (hle : F ≤ IntermediateField.fixedField (A.decompositionSubgroup ℚ ⊓ M.fixingSubgroup)) :
    ∃ u : F, ¬ IsSquare u ∧ A.valuation (u : Qbar) = 1 := by
  classical
  obtain ⟨f, hfD, hf⟩ := ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime hp A ha
  have : Finite (GQ ⧸ M.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ M.fixingSubgroup_isOpen
  obtain ⟨m, hm, -, hmM⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := M.fixingSubgroup)) f
  have hfix (u : F) : (f ^ m) (u : Qbar) = u :=
    (IntermediateField.mem_fixedField_iff _ _).mp (hle u.2) _ ⟨Subgroup.pow_mem _ hfD m, hmM⟩
  by_contra! h
  have hex (n : ℕ) : ∃ u : F, u ^ (2 ^ n) = -1 ∧ A.valuation (u : Qbar) = 1 := by
    induction n with
    | zero => exact ⟨-1, by simp, by simp [Valuation.map_neg]⟩
    | succ n ih =>
      obtain ⟨u, hu, hv⟩ := ih
      have hs : IsSquare u := Classical.byContradiction fun hn => h u hn hv
      obtain ⟨v, rfl⟩ := hs
      rw [← sq] at hu
      have ht : A.valuation (v : Qbar) ^ 2 = 1 := by rw [← map_pow, sq]; exact hv
      refine ⟨v, by rw [pow_succ', pow_mul]; exact hu, ?_⟩
      exact le_antisymm (not_lt.mp fun h1 => ht.not_gt (one_lt_pow₀ h1 two_ne_zero))
        (not_lt.mp fun h1 => ht.not_lt (pow_lt_one₀ zero_le h1 two_ne_zero))
  choose u hu hv using hex
  have hinj : Function.Injective (fun n => (u n : Qbar)) := by
    have aux (i j : ℕ) (hij : i < j) (he : (u i : Qbar) = u j) : False := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      have he' : u (i + k) = u i := Subtype.ext he.symm
      have hh := hu (i + k)
      rw [he', pow_add, pow_mul, hu] at hh
      have heven : Even (2 ^ k : ℕ) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
      rw [heven.neg_one_pow] at hh
      exact (by norm_num : (1 : F) ≠ -1) hh
    intro i j he
    exact le_antisymm (not_lt.mp fun h => aux j i h he.symm) (not_lt.mp fun h => aux i j h he)
  apply Set.infinite_of_injective_forall_mem (s := (Polynomial.X ^ (p ^ m) - Polynomial.X :
    Polynomial Qbar).rootSet Qbar) hinj _ (Polynomial.rootSet_finite _ _)
  intro n
  have hn : ¬ p ∣ 2 ^ (n + 1) :=
    fun he => Nat.not_dvd_of_pos_of_lt two_pos hp2 (hp.dvd_of_dvd_pow he)
  have hnA : ((2 ^ (n + 1) : ℕ) : Qbar) ∉ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff]
    exact_mod_cast (valuation_intCast_lt_one_iff hp ha ((2 ^ (n + 1) : ℕ) : ℤ)).not.mpr
      (by exact_mod_cast hn)
  have he : (u n : Qbar) ^ (2 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, ← IntermediateField.coe_pow, hu]; simp
  have h1 := (show A.IsFrobeniusAt f p from ⟨hfD, hf⟩).apply_of_pow_eq_one hnA he
  have hh (k : ℕ) : (f ^ k) (u n : Qbar) = (u n : Qbar) ^ (p ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h1, map_pow, ih, ← pow_mul, pow_succ]
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hm.ne' hp.one_lt), ?_⟩
  simp [← hh m, hfix]

private theorem many_in_subfield {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {A : ValuationSubring Qbar} (ha : A.LiesOverPrime p)
    (M F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M]
    (hle : F ≤ IntermediateField.fixedField (A.decompositionSubgroup ℚ ⊓ M.fixingSubgroup)) :
    ∃ x y : F, ¬ IsSquare x ∧ ¬ IsSquare y ∧ ¬ IsSquare (x * y) := by
  have hI : F ≤ IntermediateField.fixedField (A.inertiaSubgroupIn ℚ ⊓ M.fixingSubgroup) := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    exact fun g hg => (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) g
      ⟨inertia_le_decomp A hg.1, hg.2⟩
  obtain ⟨π, hπ, hπ0, hπ1, hmax⟩ := exists_subfield_uniformizer hp ha M F hI
  obtain ⟨u, hu, hv⟩ := top_two_power hp hp2 ha M F hle
  have hn (x : F) (hx : A.valuation (x : Qbar) = A.valuation π) : ¬ IsSquare x := by
    rintro ⟨y, rfl⟩
    change A.valuation ((y : Qbar) * (y : Qbar)) = _ at hx
    rw [← sq, map_pow] at hx
    have hy : A.valuation (y : Qbar) < 1 := not_le.mp fun h =>
      hπ1.not_ge (hx ▸ one_le_pow₀ h)
    have hp0 : 0 < A.valuation π := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hπ0)
    have hle' := hmax _ y.2 hy
    have hgt := mul_lt_mul_of_pos_right hy hp0
    rw [one_mul] at hgt
    exact (not_lt_of_ge (le_refl (A.valuation π))) (calc
      A.valuation π = A.valuation (y : Qbar) * A.valuation (y : Qbar) := by rw [← sq, hx]
      _ ≤ A.valuation (y : Qbar) * A.valuation π := by gcongr
      _ < A.valuation π := hgt)
  exact ⟨⟨π, hπ⟩, u, hn _ rfl, hu,
    hn _ (by change A.valuation (π * (u : Qbar)) = _; rw [map_mul, hv, mul_one])⟩

private theorem many_local {K E : Type*} [Field K] [Field E] [NumberField K]
    [Algebra K E] [IsSepClosure K E] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    (U : Subgroup Gal(E/K)) (ho : IsOpen (U : Set Gal(E/K))) :
      ManySquares (A.decompositionSubgroup K ⊓ U) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv ℚ E Qbar
  let B := A.comap e.symm.toRingEquiv.toRingHom
  have hb : B.LiesOverPrime p := (nonunit_comap_equiv e.symm.toRingEquiv A _).mpr (by
    rw [map_natCast]; exact ha)
  obtain ⟨N, hN, hU⟩ := (krullTopology_mem_nhds_one_iff K E _).mp (ho.mem_nhds U.one_mem)
  have : NumberField N := NumberField.of_module_finite K N
  let i := e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ N E)
  let M := i.fieldRange
  have : FiniteDimensional ℚ M :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField i).toLinearEquiv
  let F := IntermediateField.fixedField (A.decompositionSubgroup K ⊓ U)
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ F E)
  have hle : j.fieldRange ≤
    IntermediateField.fixedField (B.decompositionSubgroup ℚ ⊓ M.fixingSubgroup) := by
    rintro _ ⟨x, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hgM (y : E) (hy : y ∈ N) : g (e y) = e y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg.2 _ ⟨⟨y, hy⟩, rfl⟩
    let r := (e.toRingEquiv.trans g.toRingEquiv).trans e.symm.toRingEquiv
    let v : Gal(E/K) := AlgEquiv.ofRingEquiv (f := r) (by
      intro a
      change e.symm (g (e _)) = _
      rw [hgM _ (N.algebraMap_mem a), AlgEquiv.symm_apply_apply])
    have he (y : E) : e (v y) = g (e y) := e.apply_symm_apply _
    have hv : v ∈ U := hU (show v ∈ N.fixingSubgroup from by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      exact fun y hy => e.injective ((he y).trans (hgM y hy)))
    have hm (y : E) : e y ∈ B ↔ y ∈ A := by
      change e.symm (e y) ∈ A ↔ _
      rw [AlgEquiv.symm_apply_apply]
    have hd : v ∈ A.decompositionSubgroup K := by
      refine MulAction.mem_stabilizer_iff.mpr ?_
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, ← hm, ← hm y,
        ← ValuationSubring.smul_mem_pointwise_smul_iff (g := g),
          MulAction.mem_stabilizer_iff.mp hg.1,
        AlgEquiv.smul_def, ← he, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact (he x).symm.trans
      (congrArg e ((IntermediateField.mem_fixedField_iff _ _).mp x.2 v ⟨hd, hv⟩))
  obtain ⟨x, y, hx, hy, hxy⟩ := many_in_subfield hp hp2 hb M j.fieldRange hle
  let f := (AlgEquiv.ofInjectiveField j).toRingEquiv
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  refine ⟨a, b, fun h => hx (h.map f), fun h => hy (h.map f), fun h => hxy ?_⟩
  have hh := h.map f
  rw [map_mul] at hh
  exact hh
end LocalClasses

section Recognise
open IntermediateField
variable {K E L D : Type*} [Field K] [Field E] [Field L] [Field D]
  [Algebra K E] [Algebra L D] [IsSepClosure K E] [IsSepClosure L D]

omit [IsSepClosure K E] [IsSepClosure L D] in
private theorem normalizer_inf_image (ϕ : Gal(E/K) ≃* Gal(D/L))
    (H U : Subgroup Gal(E/K)) (hn : U.Normal) : H.map ϕ.toMonoidHom ≤
      Subgroup.normalizer ((H ⊓ U).map ϕ.toMonoidHom) := by
  have aux (g : Gal(E/K)) (hg : g ∈ H) (u : Gal(D/L)) (hu : u ∈ (H ⊓ U).map ϕ.toMonoidHom) :
      ϕ g * u * (ϕ g)⁻¹ ∈ (H ⊓ U).map ϕ.toMonoidHom := by
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨g * a * g⁻¹, ⟨H.mul_mem (H.mul_mem hg ha.1) (H.inv_mem hg), hn.conj_mem _ ha.2 _⟩,
      by simp⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨aux g hg u, fun hu => ?_⟩
  simpa [mul_assoc] using aux _ (H.inv_mem hg) _ hu

omit [IsSepClosure L D] in
private theorem four_image [NumberField K] (ϕ : Gal(E/K) ≃* Gal(D/L)) (he : IsHomeomorph ϕ)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {A : ValuationSubring E} (ha : A.LiesOverPrime p)
    (J : Subgroup Gal(E/K)) (hc : IsClosed (J : Set Gal(E/K))) (hd : J ≤ A.decompositionSubgroup K)
    {i : E} (hi : i ^ 2 = -1) (hfix : ∀ g ∈ J, g i = i) : FourAbelian (J.map ϕ.toMonoidHom) := by
  intro N ho hn h4
  let V := N.comap ϕ.toMonoidHom
  have hvo : IsOpen (V : Set Gal(E/K)) := ho.preimage he.continuous
  have hm (g : Gal(E/K)) (hg : g ∈ J) : ϕ g ∈ J.map ϕ.toMonoidHom := ⟨g, hg, rfl⟩
  have hvn : J ≤ Subgroup.normalizer V := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    change ϕ x ∈ N ↔ ϕ (g * x * g⁻¹) ∈ N
    rw [map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp (hn (hm g hg)) _
  have hpow (g : Gal(E/K)) (hg : g ∈ J) : g ^ 4 ∈ V := by
    change ϕ (g ^ 4) ∈ N
    rw [map_pow]; exact h4 _ (hm g hg)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨u, hu, rfl⟩
  have h := exponent_four_abelian hp hp2 ha hc hd hvo hvn hpow hi hfix g hg u hu
  change ϕ ⁅g, u⁆ ∈ N at h
  rw [map_commutatorElement] at h
  exact h

-- Recognise the image of an odd-prime decomposition group using rigidity of square classes.
private theorem exists_map_decompositionSubgroup_le [NumberField K] [NumberField L]
    (ϕ : Gal(E/K) ≃* Gal(D/L)) (he : IsHomeomorph ϕ) (A : ValuationSubring E)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ha : A.LiesOverPrime p) :
    ∃ B : ValuationSubring D, B ≠ ⊤ ∧
      (A.decompositionSubgroup K).map ϕ.toMonoidHom ≤ B.decompositionSubgroup L := by
  classical
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed D := IsAlgClosure.isAlgClosed L
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : E) two_pos
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : D) two_pos
  let I := FiniteGaloisIntermediateField.adjoin K ({i} : Set E)
  let T := FiniteGaloisIntermediateField.adjoin L ({j} : Set D)
  let H := A.decompositionSubgroup K
  let U (R : FiniteGaloisIntermediateField L D) := I.toIntermediateField.fixingSubgroup ⊓
    ((T ⊔ R).toIntermediateField.fixingSubgroup.comap ϕ.toMonoidHom)
  let J (R : FiniteGaloisIntermediateField L D) := H ⊓ U R
  let W (R : FiniteGaloisIntermediateField L D) := (J R).map ϕ.toMonoidHom
  have hi' : i ∈ I.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K _ (by simp)
  have hj' : j ∈ T.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin L _ (by simp)
  have hopen (R) : IsOpen (U R : Set Gal(E/K)) := I.toIntermediateField.fixingSubgroup_isOpen.inter
    ((T ⊔ R).toIntermediateField.fixingSubgroup_isOpen.preimage he.continuous)
  have hnorm (R) : (U R).Normal := by
    have h1 := (InfiniteGalois.normal_iff_isGalois I.toIntermediateField).mpr I.isGalois
    have h2 := (InfiniteGalois.normal_iff_isGalois (T ⊔ R).toIntermediateField).mpr (T ⊔ R).isGalois
    unfold U
    infer_instance
  have hanti : Antitone W := by
    intro R S hrs
    refine Subgroup.map_mono (inf_le_inf_left _ (inf_le_inf_left _ (Subgroup.comap_mono ?_)))
    exact IntermediateField.fixingSubgroup_le
      (show (T ⊔ R).toIntermediateField ≤ (T ⊔ S).toIntermediateField from sup_le_sup_left hrs T)
  refine fixed_place_of_rigidity (H.map ϕ.toMonoidHom) W hanti
    (fun R => Subgroup.map_mono inf_le_left)
    (fun R => normalizer_inf_image ϕ H (U R) (hnorm R)) ?_ ?_
  · intro x
    let R := FiniteGaloisIntermediateField.adjoin L ({x} : Set D)
    refine ⟨R, (IntermediateField.mem_fixedField_iff _ _).mpr ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hx : x ∈ R.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin L _ (by simp)
    have hle : R.toIntermediateField ≤ (T ⊔ R).toIntermediateField := le_sup_right
    exact (IntermediateField.mem_fixingSubgroup_iff (T ⊔ R).toIntermediateField (ϕ g)).mp hg.2.2 x
      (hle hx)
  · intro R
    have hc : IsClosed (J R : Set Gal(E/K)) :=
      (closed_decomposition A).inter ((U R).isClosed_of_isOpen (hopen R))
    have hs : IsSquare (-1 : IntermediateField.fixedField (W R)) := by
      have hjF : j ∈ IntermediateField.fixedField (W R) := by
        rw [IntermediateField.mem_fixedField_iff]
        rintro _ ⟨g, hg, rfl⟩
        have hle : T.toIntermediateField ≤ (T ⊔ R).toIntermediateField := le_sup_left
        exact (IntermediateField.mem_fixingSubgroup_iff (T ⊔ R).toIntermediateField (ϕ g)).mp
          hg.2.2 j (hle hj')
      exact ⟨⟨j, hjF⟩, Subtype.ext (by change (-1 : D) = j * j; rw [← sq, hj])⟩
    have hab : FourAbelian (W R) := four_image ϕ he hp hp2 ha (J R) hc inf_le_left hi
      (fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg.2.1 i hi')
    exact place_of_rigid_squares hs (rigid_of_four hab hs)
      (transfer_many ϕ he (J R) hc (many_local hp hp2 ha (U R) (hopen R)))

end Recognise

-- A local absolute Galois group determines the residue characteristic.
private theorem liesOverPrime_of_map_le [NumberField K₁] [NumberField K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    {A : ValuationSubring K₁'} {B : ValuationSubring K₂'} (hB : B ≠ ⊤)
    (h : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom ≤ B.decompositionSubgroup K₂)
    {p : ℕ} (hp : p.Prime) (ha : A.LiesOverPrime p) : B.LiesOverPrime p := by
  classical
  have : CharZero K₂' := charZero_of_injective_algebraMap (algebraMap K₂ K₂').injective
  have : Algebra.IsAlgebraic ℚ K₂' := Algebra.IsAlgebraic.trans ℚ K₂ K₂'
  obtain ⟨q, hq, hb⟩ := exists_liesOverPrime hB
  by_cases hpq : p = q
  · exact hpq.symm ▸ hb
  have hA : A ≠ ⊤ := by
    intro hh
    rw [ValuationSubring.LiesOverPrime, ValuationSubring.mem_nonunits_iff_or, hh] at ha
    have : CharZero K₁' := charZero_of_injective_algebraMap (algebraMap K₁ K₁').injective
    exact ha.elim (Nat.cast_ne_zero.mpr hp.ne_zero) (fun h => h (by simp))
  obtain ⟨a, ha₁, b, hb₁, c, hc₁, d, hd₁, hne⟩ :=
    exists_nontrivial_double_commutator (K := K₁) hA
  let g := ⁅⁅a, b⁆, ⁅c, d⁆⁆
  have hmap {r : Gal(K₁'/K₁)} (hr : r ∈ A.decompositionSubgroup K₁) :
      ϕ r ∈ B.decompositionSubgroup K₂ := h ⟨r, hr, rfl⟩
  exfalso
  apply hne
  apply ϕ.injective
  rw [map_one]
  change ϕ g = 1
  ext x
  let U := MulAction.stabilizer Gal(K₂'/K₂) x
  have ho : IsOpen (U : Set Gal(K₂'/K₂)) := stabilizer_isOpen_of_isIntegral x
  obtain ⟨m, hm⟩ := pow_fix_of_open (H := U.comap ϕ.toMonoidHom)
    (double_commutator_pow_fix hp ha ha₁ hb₁ hc₁ hd₁) (ho.preimage he.continuous)
  change ϕ (g ^ (p ^ m)) ∈ U at hm
  rw [map_pow] at hm
  obtain ⟨n, hn⟩ := double_commutator_pow_fix hq hb (hmap ha₁) (hmap hb₁) (hmap hc₁) (hmap hd₁) x
  have hu : ϕ g ^ (q ^ n) ∈ U := by
    simp only [g, commutatorElement_def, map_mul, map_inv] at hn ⊢
    exact hn
  have hc : Nat.Coprime (p ^ m) (q ^ n) := ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have hmem := U.mul_mem (U.zpow_mem hm u) (U.zpow_mem hu v)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
    mul_comm _ u, mul_comm _ v, huv, zpow_one] at hmem
  exact MulAction.mem_stabilizer_iff.mp hmem

-- Fixing all rational conjugates can be tested on the split decomposition groups,
-- provided one works over the normal closure of the base field.
private theorem fixes_conjugates [NumberField K₁] [NumberField K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃ a : K₁', ∀ g : Gal(K₁'/K₁), (∀ t : K₁' ≃+* K₁', g (t a) = t a) →
      ∀ x : K₁', (∀ t : K₁' ≃+* K₁', g (t x) = t x) →
        ∀ t : K₁' ≃+* K₂', ϕ g (t x) = t x := by
  have : CharZero K₁' := charZero_of_injective_algebraMap (algebraMap K₁ K₁').injective
  have : CharZero K₂' := charZero_of_injective_algebraMap (algebraMap K₂ K₂').injective
  have : IsAlgClosed K₁' := IsAlgClosure.isAlgClosed K₁
  have : Algebra.IsAlgebraic ℚ K₁' := Algebra.IsAlgebraic.trans ℚ K₁ K₁'
  have : IsAlgClosure ℚ K₁' := ⟨inferInstance, inferInstance⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ K₁
  let a := algebraMap K₁ K₁' θ
  refine ⟨a, fun g hga x hgx t => ?_⟩
  let U := ℚ⟮a, x⟯
  have : FiniteDimensional ℚ U := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral a) (Algebra.IsIntegral.isIntegral x)
  let L := IntermediateField.normalClosure ℚ U K₁'
  have : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ U K₁'
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : IsGalois ℚ L := IsGalois.normalClosure ℚ U K₁'
  have hxL : x ∈ L := U.le_normalClosure (IntermediateField.subset_adjoin ℚ {a, x} (by simp))
  have hL (k : K₁) : algebraMap K₁ K₁' k ∈ L := by
    have h : ℚ⟮θ⟯ ≤ L.comap (IsScalarTower.toAlgHom ℚ K₁ K₁') := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact U.le_normalClosure (IntermediateField.subset_adjoin ℚ {a, x} (show a ∈ _ by simp))
    rw [hθ] at h
    exact h (show k ∈ (⊤ : IntermediateField ℚ K₁) from trivial)
  let T := agreeOn g.toRingEquiv.toRingHom (RingHom.id K₁')
  have hT : L ≤ T := by
    unfold L
    rw [IntermediateField.normalClosure_def'']
    refine iSup_le fun u => IntermediateField.map_le_iff_le_comap.mpr ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro b (rfl | hb)
    · exact hga u.toRingEquiv
    · rw [Set.mem_singleton_iff] at hb
      subst b
      exact hgx u.toRingEquiv
  let V := MulAction.stabilizer Gal(K₂'/K₂) (t x)
  have ho : IsOpen (V : Set Gal(K₂'/K₂)) := stabilizer_isOpen_of_isIntegral _
  have hc : IsClosed (V.comap ϕ.toMonoidHom : Set Gal(K₁'/K₁)) :=
    (V.isClosed_of_isOpen ho).preimage he.continuous
  refine mem_of_split_decomposition L hL _ hc ?_ g (fun _ hb => hT hb)
  intro p hp hp2 hs A _ ha z hz
  obtain ⟨B, hB, hAB⟩ := exists_map_decompositionSubgroup_le ϕ he A hp hp2 ha
  have hb := liesOverPrime_of_map_le ϕ he hB hAB hp ha
  have hφz : ϕ z ∈ B.decompositionSubgroup K₂ := hAB ⟨z, hz, rfl⟩
  exact fixes_of_split hp hs hb hφz (t.toRingHom.comp (algebraMap L K₁')) ⟨x, hxL⟩

private theorem fixes_conjugates_iff [NumberField K₁] [NumberField K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃ T : Finset K₁', ∀ g : Gal(K₁'/K₁), (∀ a ∈ T, ∀ t : K₁' ≃+* K₁', g (t a) = t a) →
      ∀ x : K₁', (∀ t : K₁' ≃+* K₁', g (t x) = t x) ↔
        (∀ t : K₁' ≃+* K₂', ϕ g (t x) = t x) := by
  classical
  have : CharZero K₁' := charZero_of_injective_algebraMap (algebraMap K₁ K₁').injective
  have : CharZero K₂' := charZero_of_injective_algebraMap (algebraMap K₂ K₂').injective
  have : IsAlgClosed K₁' := IsAlgClosure.isAlgClosed K₁
  have : IsAlgClosed K₂' := IsAlgClosure.isAlgClosed K₂
  have : IsAlgClosure ℚ K₁' := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K₁ K₁'⟩
  have : IsAlgClosure ℚ K₂' := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K₂ K₂'⟩
  let e := (IsAlgClosure.equiv ℚ K₁' K₂').toRingEquiv
  have he' : IsHomeomorph ϕ.symm := by
    have h := (IsHomeomorph.homeomorph ϕ he).symm.isHomeomorph
    convert h using 1
    funext y
    apply ϕ.injective
    rw [MulEquiv.apply_symm_apply]
    exact ((IsHomeomorph.homeomorph ϕ he).apply_symm_apply y).symm
  obtain ⟨a, ha⟩ := fixes_conjugates ϕ he
  obtain ⟨b, hb⟩ := fixes_conjugates ϕ.symm he'
  refine ⟨{a, e.symm b}, fun g hg x => ?_⟩
  have h := ha g (hg a (by simp))
  refine ⟨h x, fun hx t => ?_⟩
  have hgb : ∀ u : K₂' ≃+* K₂', ϕ g (u b) = u b := by
    intro u
    simpa using h (e.symm b) (hg _ (by simp)) (e.trans u)
  have hh := hb (ϕ g) hgb (e x) (fun u => hx (e.trans u)) (e.symm.trans t)
  simpa using hh

-- Quadratic markers at two split primes. The translates of the first marker moved by a
-- single element of a decomposition group over `p` agree on the prescribed finite set.
omit [IsSepClosure K₂ K₂'] in
private theorem exists_quadratic_markers [NumberField K₁] [NumberField K₂]
    (S : Finset K₁') :
    ∃ (x b : K₁') (z y : Gal(K₁'/K₁)) (p : ℕ) (A : ValuationSubring K₁'),
      p.Prime ∧ 2 < p ∧ A.LiesOverPrime p ∧ z ∈ A.decompositionSubgroup K₁ ∧
      (∀ a ∈ S, ∀ t : K₁' ≃+* K₁', z (t a) = t a) ∧
      (∀ a ∈ S, ∀ t : K₁' ≃+* K₁', y (t a) = t a) ∧
      x ≠ 0 ∧ y b ≠ b ∧ (∀ t : K₁' ≃+* K₁', z (t b) = t b) ∧
      (∀ t : K₁' ≃+* K₁', y (t x) = t x) ∧
      (∀ (g : Gal(K₁'/K₁)) (t : K₁' ≃+* K₁'),
        g (z (g⁻¹ (t (g x)))) * y (t b) = t (g x) * t b) ∧
      ∀ (B : ValuationSubring K₂'), B.LiesOverPrime p → ∀ w ∈ B.decompositionSubgroup K₂,
        ∀ t u : K₁' ≃+* K₂', w (t x) ≠ t x → w (u x) ≠ u x → ∀ a ∈ S, t a = u a := by
  classical
  have : CharZero K₁' := charZero_of_injective_algebraMap (algebraMap K₁ K₁').injective
  have : CharZero K₂' := charZero_of_injective_algebraMap (algebraMap K₂ K₂').injective
  have : IsAlgClosed K₁' := IsAlgClosure.isAlgClosed K₁
  obtain ⟨L, hnf, hg, hL, hS⟩ := exists_normal_field_over_base (K := K₁) S
  obtain ⟨p, hp, hp2, hs⟩ := exists_split_prime L 2
  obtain ⟨q, hq, hpq, hs'⟩ := exists_split_prime L p
  have hq2 := hp2.trans hpq
  obtain ⟨A, z, -, ha, hz, hf⟩ := exists_split_frob L hL hp hs
  obtain ⟨C, y, _, hc, hy, hf'⟩ := exists_split_frob L hL hq hs'
  let i := algebraMap L K₁'
  obtain ⟨x, hzx, hx, hyx, hsep⟩ := exists_marker (E := K₂') hp hq hp2 hq2 hpq.ne hs hs'
    i ha hz hf
  obtain ⟨b, hyb, hb, hzb, _⟩ := exists_marker (E := K₁') hq hp hq2 hp2 hpq.ne' hs' hs
    i hc hy hf'
  refine ⟨x, b, z, y, p, A, hp, hp2, ha, hz,
    fun a h t => fixes_of_split hp hs ha hz (t.toRingHom.comp i) ⟨a, hS a h⟩,
    fun a h t => fixes_of_split hq hs' hc hy (t.toRingHom.comp i) ⟨a, hS a h⟩,
    fun h => hzx (by simp [h]), hyb,
    hzb A ha z hz, hyx C hc y hy, ?_, ?_⟩
  · intro g t
    have hh := hx ((g.toRingEquiv.trans t).trans (g⁻¹).toRingEquiv)
    change z (g⁻¹ (t (g x))) = _ at hh
    rw [hh, hb t]
    have he : ((g.toRingEquiv.trans t).trans (g⁻¹).toRingEquiv).toRingHom.comp i = i ↔
        t.toRingHom.comp i = i := conjugate_fixes_iff L g.toRingEquiv t
    simp only [he, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    split <;> simp
  · intro B hB w hw t u ht hu a ha'
    have hwm (b : K₂') : b ∈ B ↔ w b ∈ B := by
      rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := w),
        MulAction.mem_stabilizer_iff.mp hw, AlgEquiv.smul_def]
    exact DFunLike.congr_fun (hsep B hB w.toRingEquiv hwm t u ht hu) (⟨a, hS a ha'⟩ : L)

-- The normal closures of the products of translates of the two markers synchronise the
-- conjugators for all elements of the group, on any prescribed finite set.
private theorem exists_finite_intertwiner [NumberField K₁] [NumberField K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (S : Finset K₁') : ∃ t : K₁' ≃+* K₂', ∀ g : Gal(K₁'/K₁), ∀ a ∈ S, t (g a) = ϕ g (t a) := by
  classical
  obtain ⟨T, hT⟩ := fixes_conjugates_iff ϕ he
  obtain ⟨x, b, z, y, p, A, hp, hp2, ha, hz, hzS, hyS, hx, hy, hzb, hyx, hprod, hsep⟩ :=
    exists_quadratic_markers (K₁ := K₁) (K₂ := K₂) (K₂' := K₂') (S ∪ T)
  have hzT := hT z (fun a h => hzS a (Finset.mem_union_right _ h))
  have hyT := hT y (fun a h => hyS a (Finset.mem_union_right _ h))
  obtain ⟨B, hB, hAB⟩ := exists_map_decompositionSubgroup_le ϕ he A hp hp2 ha
  have hb := liesOverPrime_of_map_le ϕ he hB hAB hp ha
  have hφz : ϕ z ∈ B.decompositionSubgroup K₂ := hAB ⟨z, hz, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : K₁' ≃+* K₂', ϕ y (t b) ≠ t b := by
    by_contra! h
    exact hy ((hyT b).mpr h (RingEquiv.refl _))
  have hmove (g : Gal(K₁'/K₁)) : ϕ z ((ϕ g)⁻¹ (t (g x))) ≠ (ϕ g)⁻¹ (t (g x)) := by
    intro hfix
    have hfix' : ∀ s : K₁' ≃+* K₁', (g * z * g⁻¹ * y) (s (g x * b)) = s (g x * b) := by
      intro s
      have h1 := hyx (g.toRingEquiv.trans s)
      have h2 := hzb ((s.trans y.toRingEquiv).trans (g⁻¹).toRingEquiv)
      change y (s (g x)) = s (g x) at h1
      change z (g⁻¹ (y (s b))) = g⁻¹ (y (s b)) at h2
      simp only [map_mul, AlgEquiv.mul_apply, h1, h2]
      rw [← AlgEquiv.mul_apply g g⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
      exact hprod g s
    have hsmall : ∀ a ∈ T, ∀ s : K₁' ≃+* K₁', (g * z * g⁻¹ * y) (s a) = s a := by
      intro a ha' s
      have ht' : a ∈ S ∪ T := Finset.mem_union_right _ ha'
      have h1 : z (g⁻¹ (s a)) = g⁻¹ (s a) := hzS a ht' (s.trans (g⁻¹).toRingEquiv)
      simp only [AlgEquiv.mul_apply, hyS a ht' s, h1]
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have h := (hT _ hsmall _).mp hfix' t
    have h1 := (hyT x).mp hyx (g.toRingEquiv.trans t)
    have h2 := (hzT b).mp hzb
      ((t.trans (ϕ y).toRingEquiv).trans ((ϕ g)⁻¹).toRingEquiv)
    change ϕ y (t (g x)) = t (g x) at h1
    change ϕ z ((ϕ g)⁻¹ (ϕ y (t b))) = (ϕ g)⁻¹ (ϕ y (t b)) at h2
    simp only [map_mul, map_inv, AlgEquiv.mul_apply, h1, h2, hfix] at h
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
    exact ht (mul_left_cancel₀ ((map_ne_zero t).mpr ((map_ne_zero g).mpr hx)) h)
  have hm : ϕ z (t x) ≠ t x := by simpa using hmove 1
  refine ⟨t, fun g a ha' => ?_⟩
  have h := hsep B hb _ hφz ((g.toRingEquiv.trans t).trans ((ϕ g)⁻¹).toRingEquiv) t
    (hmove g) hm a (Finset.mem_union_left _ ha')
  change (ϕ g)⁻¹ (t (g a)) = t a at h
  rw [← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

-- Simultaneous conjugacy is a closed condition on the compact absolute Galois group.
omit [IsSepClosure K₂ K₂'] in
private theorem exists_intertwiner_of_finite [NumberField K₁]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (hf : ∀ S : Finset K₁', ∃ t : K₁' ≃+* K₂', ∀ g : Gal(K₁'/K₁),
      ∀ a ∈ S, t (g a) = ϕ g (t a)) :
    ∃ σ : K₂' ≃+* K₁', ∀ g : Gal(K₁'/K₁), ϕ g = σ.trans (g.toRingEquiv.trans σ.symm) := by
  classical
  have : CharZero K₁' := charZero_of_injective_algebraMap (algebraMap K₁ K₁').injective
  have : IsAlgClosed K₁' := IsAlgClosure.isAlgClosed K₁
  have : Algebra.IsAlgebraic ℚ K₁' := Algebra.IsAlgebraic.trans ℚ K₁ K₁'
  have : IsAlgClosure ℚ K₁' := ⟨inferInstance, inferInstance⟩
  obtain ⟨e, -⟩ := hf ∅
  let C (S : Finset K₁') : Set Gal(K₁'/ℚ) :=
    {u | ∀ g : Gal(K₁'/K₁), ∀ a ∈ S, e (u (g a)) = ϕ g (e (u a))}
  have hne (S : Finset K₁') : (C S).Nonempty := by
    obtain ⟨t, ht⟩ := hf S
    let u : Gal(K₁'/ℚ) := AlgEquiv.ofRingEquiv (f := t.trans e.symm) (by intro r; simp)
    have hu (x : K₁') : e (u x) = t x := e.apply_symm_apply _
    exact ⟨u, fun g a ha => by rw [hu, hu]; exact ht g a ha⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro S T
    exact ⟨S ∪ T, fun _ h g a ha => h g a (Finset.mem_union_left _ ha),
      fun _ h g a ha => h g a (Finset.mem_union_right _ ha)⟩
  have hloc (u : Gal(K₁'/ℚ)) (a : K₁') :
      ∀ᶠ v : Gal(K₁'/ℚ) in nhds u, v a = u a := by
    have ho : IsOpen (MulAction.stabilizer Gal(K₁'/ℚ) a : Set Gal(K₁'/ℚ)) :=
      stabilizer_isOpen_of_isIntegral a
    have he : ∀ᶠ v : Gal(K₁'/ℚ) in nhds u, u⁻¹ * v ∈ MulAction.stabilizer Gal(K₁'/ℚ) a :=
      (ho.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    filter_upwards [he] with v hv
    have h : u⁻¹ (v a) = a := MulAction.mem_stabilizer_iff.mp hv
    exact (u.symm_apply_eq.mp h)
  have hclosed (S : Finset K₁') : IsClosed (C S) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro u hu
    change ¬ ∀ g : Gal(K₁'/K₁), ∀ a ∈ S, e (u (g a)) = ϕ g (e (u a)) at hu
    push Not at hu
    obtain ⟨g, a, ha, hne'⟩ := hu
    filter_upwards [hloc u a, hloc u (g a)] with v hv hv'
    exact fun h => hne' (by rw [← hv', ← hv]; exact h g a ha)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hdir hne (fun S => (hclosed S).isCompact) hclosed
  let t := u.toRingEquiv.trans e
  have ht (g : Gal(K₁'/K₁)) (a : K₁') : t (g a) = ϕ g (t a) :=
    Set.mem_iInter.mp hu {a} g a (Finset.mem_singleton_self _)
  refine ⟨t.symm, fun g => ?_⟩
  ext a
  change ϕ g a = t (g (t.symm a))
  rw [ht, RingEquiv.apply_symm_apply]

-- A field isomorphism inducing `ϕ` maps the image of `K₂` onto the image of `K₁`.
private theorem map_range_eq_of_conj (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (σ : K₂' ≃+* K₁')
    (hσ : ∀ g : Gal(K₁'/K₁), ϕ g = σ.trans (g.toRingEquiv.trans σ.symm)) :
    (algebraMap K₂ K₂').range.map σ.toRingHom = (algebraMap K₁ K₁').range := by
  have h : ∀ (g : Gal(K₁'/K₁)) (z : K₂'), ϕ g z = σ.symm (g (σ z)) := fun g z => by
    simpa using DFunLike.congr_fun (hσ g) z
  ext y
  rw [Subring.mem_map, mem_range_iff_forall_apply_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    rw [mem_range_iff_forall_apply_eq] at hx
    have hgx := hx (ϕ g)
    rw [h] at hgx
    change g (σ x) = σ x
    calc g (σ x) = σ (σ.symm (g (σ x))) := (σ.apply_symm_apply _).symm
      _ = σ x := by rw [hgx]
  · intro hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    rw [mem_range_iff_forall_apply_eq]
    intro g'
    obtain ⟨g, rfl⟩ := ϕ.surjective g'
    rw [h, σ.apply_symm_apply, hy g]

end Existence

set_option linter.dupNamespace false in
/-- **Neukirch–Uchida theorem.** Let $K_1$ and $K_2$ be number fields with separable closures
$\overline{K_1}$ and $\overline{K_2}$, and let
$\varphi \colon \mathrm{Gal}(\overline{K_1}/K_1) \to \mathrm{Gal}(\overline{K_2}/K_2)$ be a group
isomorphism that is a homeomorphism for the Krull topologies. Then there is a unique field
isomorphism $\sigma \colon \overline{K_2} \to \overline{K_1}$ that maps the image of $K_2$ in
$\overline{K_2}$ onto the image of $K_1$ in $\overline{K_1}$ and satisfies
$\varphi(g) = \sigma^{-1} \circ g \circ \sigma$ for every $g \in \mathrm{Gal}(\overline{K_1}/K_1)$.

Source: Jürgen Neukirch, Alexander Schmidt, Kay Wingberg. *Cohomology of Number Fields*, Theorem
12.2.1. Via leanprover/lean-eval@38361be, problem `neukirch_uchida`. -/
public theorem neukirch_uchida {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [NumberField K₁] [NumberField K₂] [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁']
    [IsSepClosure K₂ K₂'] (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃! σ : K₂' ≃+* K₁', (algebraMap K₂ K₂').range.map σ.toRingHom = (algebraMap K₁ K₁').range ∧
      ∀ g : Gal(K₁'/K₁), ϕ g = σ.trans (g.toRingEquiv.trans σ.symm) := by
  obtain ⟨σ, hσ⟩ := exists_intertwiner_of_finite ϕ (exists_finite_intertwiner ϕ he)
  refine ⟨σ, ⟨map_range_eq_of_conj ϕ σ hσ, hσ⟩, fun σ' hσ' => ?_⟩
  have h : ∀ (σ₀ : K₂' ≃+* K₁'),
      (∀ g : Gal(K₁'/K₁), ϕ g = σ₀.trans (g.toRingEquiv.trans σ₀.symm)) →
      ∀ (g : Gal(K₁'/K₁)) (z : K₂'), ϕ g z = σ₀.symm (g (σ₀ z)) := fun σ₀ hσ₀ g z => by
    simpa using DFunLike.congr_fun (hσ₀ g) z
  have hτ : ∀ (g : Gal(K₁'/K₁)) (x : K₁'),
      (σ.symm.trans σ') (g x) = g ((σ.symm.trans σ') x) := by
    intro g x
    have hgx := (h σ hσ g (σ.symm x)).symm.trans (h σ' hσ'.2 g (σ.symm x))
    rw [σ.apply_symm_apply] at hgx
    simp only [RingEquiv.trans_apply]
    rw [hgx, RingEquiv.apply_symm_apply]
  have hrefl := eq_refl_of_commute (σ.symm.trans σ') hτ
  ext z
  simpa using DFunLike.congr_fun hrefl (σ z)

end NumberTheory

end MathlibExt.NumberTheory.NeukirchUchidaWanted
