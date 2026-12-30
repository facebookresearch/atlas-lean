/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Analysis.Complex.Order
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Unramified quadratic layers

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`. For a totally
real Galois extension `L / K` of number fields that is unramified at every finite prime and whose
group is a 2-group, `exists_larger_layer` gives a larger extension of `K` of the same kind from an
element of `L` that satisfies `UnramifiedRadicand`, is no square, and changes by squares under the
Galois group.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

open NumberField NumberField.InfinitePlace Polynomial
open scoped NumberField ComplexOrder

noncomputable section

section Definitions

variable {L : Type} [Field L]

/-- `a` is nonnegative at every embedding and, up to squares, a discriminant prime to each `P`. -/
def UnramifiedRadicand (a : L) : Prop :=
  (∀ f : L →+* ℂ, 0 ≤ f a) ∧
  ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], ∃ (b c : 𝓞 L) (u : L),
    (b ^ 2 + 4 * c) ∉ P ∧ ((b ^ 2 + 4 * c : 𝓞 L) : L) = a * u ^ 2

private def poly (a : L) := X ^ 2 - C a

private theorem root_sq (a : L) : AdjoinRoot.root (poly a) ^ 2 =
    AdjoinRoot.of (poly a) a := by
  have e : eval₂ (AdjoinRoot.of (poly a)) (AdjoinRoot.root (poly a)) (X ^ 2 - C a) = 0 :=
    AdjoinRoot.eval₂_root (poly a)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at e
  exact e

private theorem degree {a : L} (hir : Fact (Irreducible (poly a))) :
    Module.finrank L (AdjoinRoot (poly a)) = 2 := by
  rw [(AdjoinRoot.powerBasis hir.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  simp [poly]

private theorem lifts {K : Type} [Field K] [NumberField K] [NumberField L] [Algebra K L] {a : L}
    (hir : Fact (Irreducible (poly a))) [IsGalois K L] (ha : a ≠ 0)
    (h : ∀ g : L ≃ₐ[K] L, ∃ y, g a = a * y ^ 2) : IsGalois K (AdjoinRoot (poly a)) := by
  let R := AdjoinRoot (poly a)
  have _ : FiniteDimensional L R := (AdjoinRoot.powerBasis hir.out.ne_zero).finite
  have _ : FiniteDimensional K R := Module.Finite.trans L R
  let r := AdjoinRoot.root (poly a)
  let i := AdjoinRoot.of (poly a)
  have lift (g : L ≃ₐ[K] L) (z : R) (hz : z ^ 2 = i (g a)) :
      ∃ f : R ≃ₐ[K] R, (∀ b, f (i b) = i (g b)) ∧ f r = z := by
    let j : L →ₐ[K] R := (IsScalarTower.toAlgHom K L R).comp g.toAlgHom
    have he : eval₂ (j : L →+* R) z (poly a) = 0 := by
      simp only [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      exact hz
    let f := AdjoinRoot.liftAlgHom (poly a) j z he
    exact ⟨AlgEquiv.ofBijective f f.bijective, AdjoinRoot.liftAlgHom_of (poly a) j z he,
      AdjoinRoot.liftAlgHom_root (poly a) j z he⟩
  choose y hy using h
  let z (g : L ≃ₐ[K] L) := r * i (y g)
  have hs (g : L ≃ₐ[K] L) : z g ^ 2 = i (g a) := by
    rw [hy, map_mul, map_pow, show z g = r * i (y g) from rfl, mul_pow, root_sq]
  let v (p : (L ≃ₐ[K] L) × Bool) := if p.2 then z p.1 else -z p.1
  have hv (p) : v p ^ 2 = i (p.1 a) := by simp [v, apply_ite (· ^ 2), hs]
  choose f hf he using fun p => lift p.1 (v p) (hv p)
  have inj : Function.Injective f := by
    rintro ⟨g, b⟩ ⟨g', b'⟩ hfg
    have eg : g = g' := by
      ext x
      apply i.injective
      exact (hf (g, b) x).symm.trans
        ((congrArg (fun m : R ≃ₐ[K] R => m (i x)) hfg).trans (hf (g', b') x))
    subst g'
    have et := (he (g, b)).symm.trans ((congrArg (fun m : R ≃ₐ[K] R => m r) hfg).trans (he (g, b')))
    have hz : z g ≠ 0 := by
      intro e
      have hz' := hs g
      rw [e, zero_pow (by decide), eq_comm, map_eq_zero_iff i i.injective,
        map_eq_zero_iff g g.injective] at hz'
      exact ha hz'
    have hn : z g ≠ -z g := by
      intro h'
      have nn : (2 : R) * z g = 0 := by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact h'
      have nn' : (2 : R) ≠ 0 := by
        rw [← map_ofNat i 2, map_ne_zero_iff i i.injective]; norm_num
      exact hz ((mul_eq_zero.mp nn).resolve_left nn')
    cases b <;> cases b' <;> simp [v, hn, Ne.symm hn] at et ⊢
  apply IsGalois.of_card_aut_eq_finrank
  apply le_antisymm
  · let H := (⊤ : Subgroup (R ≃ₐ[K] R))
    let M := IntermediateField.fixedField H
    have e : Module.finrank M R = Nat.card (R ≃ₐ[K] R) := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_congr Subgroup.topEquiv.toEquiv]
    change Nat.card (R ≃ₐ[K] R) ≤ Module.finrank K R
    rw [← e, ← Module.finrank_mul_finrank K M R]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  · have e := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool] at e
    rw [← Module.finrank_mul_finrank K L (AdjoinRoot (poly a)), degree hir]
    exact e

end Definitions

/-- A root of a monic quadratic polynomial is integral. -/
theorem isIntegral_of_sq_eq {B F : Type} [CommRing B] [CommRing F] [Algebra B F]
    (a b : B) (x : F) (h : x ^ 2 = algebraMap B F a * x + algebraMap B F b) :
    IsIntegral B x := by
  refine ⟨X ^ 2 - (C a * X + C b), monic_X_pow_sub ?_, by simp [h]⟩
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (by compute_degree!) (by compute_degree!))

variable {K L E : Type} [Field K] [Field L] [Field E] [NumberField L] [NumberField E]
  [Algebra L E]

attribute [local instance] FractionRing.liftAlgebra in
private theorem no_ram {a : L} {x : E} (hs : x ^ 2 = algebraMap L E a)
    (hgen : Algebra.adjoin L {x} = ⊤) (hc : UnramifiedRadicand a) :
    differentIdeal (𝓞 L) (𝓞 E) = ⊤ := by
  by_contra hn
  obtain ⟨P, hP, hd⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨b, c, u, hb, hu⟩ := hc.2 (P.under (𝓞 L))
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide), mul_zero] at hu
    exact hb ((show b ^ 2 + 4 * c = 0 from Subtype.ext hu).symm ▸ Ideal.zero_mem _)
  let i := algebraMap L E
  let j := algebraMap (𝓞 L) E
  let z := (j b + x * i u) / 2
  have e : (x * i u) ^ 2 = (j b) ^ 2 + 4 * j c := by
    rw [mul_pow, hs, ← map_pow i, ← map_mul i a _, ← hu]
    change j (b ^ 2 + 4 * c) = _
    rw [map_add, map_pow, map_mul, map_ofNat]
  have hz : z ^ 2 = j b * z + j c := by
    unfold z
    linear_combination e / 4
  have : IsScalarTower ℤ (𝓞 L) E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let y : 𝓞 E := ⟨z, isIntegral_trans z (isIntegral_of_sq_eq b c z hz)⟩
  have hy : y ^ 2 = algebraMap (𝓞 L) (𝓞 E) b * y + algebraMap (𝓞 L) (𝓞 E) c := Subtype.ext hz
  have hgen' : Algebra.adjoin L {(y : E)} = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    let S := Algebra.adjoin L {(y : E)}
    have hm : z ∈ S := Algebra.subset_adjoin (Set.mem_singleton (y : E))
    have hh : i u⁻¹ * (2 * z - j b) ∈ S :=
      S.mul_mem (S.algebraMap_mem _) (S.sub_mem (S.mul_mem (by norm_num) hm) (S.algebraMap_mem _))
    have he : i u⁻¹ * (2 * z - j b) = x := by
      rw [map_inv₀, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero_iff i i.injective).mpr hu0)]
      unfold z; ring
    rw [he] at hh
    exact hh
  let p : (𝓞 L)[X] := X ^ 2 - C b * X - C c
  have hp : aeval y p = 0 := by simp [p, hy]
  have hm : aeval y (derivative p) ∈ differentIdeal (𝓞 L) (𝓞 E) := by
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral y) hp
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 L) L E y hgen')
  have he : (aeval y (derivative p)) ^ 2 = algebraMap (𝓞 L) (𝓞 E) (b ^ 2 + 4 * c) := by
    simp [p, derivative_pow, map_ofNat]
    linear_combination 4 * hy
  apply hb
  change algebraMap (𝓞 L) (𝓞 E) (b ^ 2 + 4 * c) ∈ P
  rw [← he, sq]
  exact hd (Ideal.mul_mem_left _ _ hm)

omit [NumberField L] in
private theorem real [IsTotallyReal L] {a : L} {x : E} (hs : x ^ 2 = algebraMap L E a)
    (hgen : Algebra.adjoin L {x} = ⊤) (hc : UnramifiedRadicand a) : IsTotallyReal E := by
  constructor
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let φ := w.embedding
  have hr (u : L) : star (φ (algebraMap L E u)) = φ (algebraMap L E u) :=
    DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap L E)))) u
  have hz : star (φ x) = φ x := by
    apply Complex.conj_eq_iff_im.mpr
    apply Complex.sq_nonneg_iff.mp
    rw [← map_pow, hs]
    exact hc.1 (φ.comp (algebraMap L E))
  ext1 z
  change star (φ z) = φ z
  have hm : z ∈ Algebra.adjoin L {x} := by rw [hgen]; trivial
  induction hm using Algebra.adjoin_induction with
  | mem u hu => obtain rfl : u = x := hu; exact hz
  | algebraMap u => exact hr u
  | add a b _ _ p q => rw [map_add, star_add, p, q]
  | mul a b _ _ p q => rw [map_mul, star_mul, p, q, mul_comm]

attribute [local instance] FractionRing.liftAlgebra in
/-- A Galois-stable unramified radicand that is no square gives a larger unramified 2-layer. -/
theorem exists_larger_layer [IsTotallyReal L] [NumberField K] [Algebra K L] [IsGalois K L]
    (hg : IsPGroup 2 (L ≃ₐ[K] L))
    (hu : ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P)
    {a : L} (ha : a ≠ 0) (h : ∀ g : L ≃ₐ[K] L, ∃ y, g a = a * y ^ 2)
    (hc : UnramifiedRadicand a) (hns : ¬ ∃ b, a = b ^ 2) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      (IsTotallyReal M ∧ IsGalois K M ∧ IsPGroup 2 (M ≃ₐ[K] M) ∧
        ∀ P : Ideal (𝓞 M), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      Module.finrank K L < Module.finrank K M := by
  have hir : Fact (Irreducible (poly a)) :=
    ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun b hb => hns ⟨b, hb.symm⟩)⟩
  let R := AdjoinRoot (poly a)
  have _ : FiniteDimensional L R := (AdjoinRoot.powerBasis hir.out.ne_zero).finite
  let _ := NumberField.of_module_finite L R
  let x : R := AdjoinRoot.root (poly a)
  have hp : Algebra.adjoin L {x} = ⊤ := (AdjoinRoot.powerBasis hir.out.ne_zero).adjoin_gen_eq_top
  have hs : x ^ 2 = algebraMap L R a := root_sq a
  have hd : Module.finrank K R = Module.finrank K L * 2 := by
    rw [← Module.finrank_mul_finrank K L R, degree hir]
  have hh : IsGalois K R := lifts hir ha h
  refine ⟨R, inferInstance, inferInstance, inferInstance, ⟨real hs hp hc, hh, ?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := hg.exists_card_eq
    apply IsPGroup.iff_card.mpr
    refine ⟨n + 1, ?_⟩
    rw [IsGalois.card_aut_eq_finrank, hd, ← IsGalois.card_aut_eq_finrank K L, hn, pow_succ]
  · have hd' : differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
      by_contra hn
      obtain ⟨P, hP, hdiv⟩ := Ideal.exists_le_maximal _ hn
      exact not_dvd_differentIdeal_iff.mpr (hu P) (Ideal.dvd_iff_le.mpr hdiv)
    intro P hP
    apply not_dvd_differentIdeal_iff.mp
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 L) (𝓞 R),
      no_ram hs hp hc, hd', Ideal.map_top, Ideal.top_mul, Ideal.dvd_iff_le, top_le_iff]
    exact hP.ne_top
  · rw [hd]; have := Module.finrank_pos (R := K) (M := L); omega

omit [NumberField L] [NumberField E] in
/-- `UnramifiedRadicand` is preserved by `algebraMap` into any extension field. -/
theorem UnramifiedRadicand.map {a : L} (hc : UnramifiedRadicand a) :
    UnramifiedRadicand (algebraMap L E a) := by
  refine ⟨fun f => hc.1 (f.comp (algebraMap L E)), ?_⟩
  intro P hP
  obtain ⟨b, c, u, hb, h⟩ := hc.2 (P.under (𝓞 L))
  let k := algebraMap (𝓞 L) (𝓞 E)
  refine ⟨k b, k c, algebraMap L E u, ?_, ?_⟩
  · change k (b ^ 2 + 4 * c) ∉ P at hb
    simpa only [map_add, map_pow, map_mul, map_ofNat] using hb
  · have h' := congrArg (algebraMap L E) h
    rw [map_mul, map_pow] at h'
    rw [← h']
    change ((k b ^ 2 + 4 * k c : 𝓞 E) : E) = ((k (b ^ 2 + 4 * c) : 𝓞 E) : E)
    rw [map_add, map_pow, map_mul, map_ofNat]

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal
