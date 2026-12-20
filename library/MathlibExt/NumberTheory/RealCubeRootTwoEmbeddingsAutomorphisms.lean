/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Embeddings of the real cube-root field

## References
* R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 3](https://web.archive.org/web/20210519211916id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter3.pdf),
  Theorem 3.5.2 and Examples 3.5.3 and 3.5.10, pp. 15–17.
-/

namespace MetaMathlibExt
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section
private abbrev f (R : Type*) [CommRing R] : R[X] := X^3 - C 2
private lemma irr : Irreducible (f ℚ) := by
  have M : (f ℤ).Monic := monic_X_pow_sub_C _ (by decide)
  have D : (f ℤ).degree = 3 := by unfold f; compute_degree!
  have e : (f ℤ).map (Int.castRingHom ℚ) = f ℚ := by simp [f,map_ofNat]
  rw [←e,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast M.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2:ℤ)}) _ _ _ _ _ M.isPrimitive
  · rw [Ideal.span_singleton_prime (by decide)]; exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · rw [M.leadingCoeff,Ideal.mem_span_singleton]; decide
  · intro n hn; rw [D] at hn; norm_cast at hn; rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_X_pow,coeff_C]
  · rw [D]; decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; norm_num [f]

/-- **The real cube-root field has three complex embeddings but only one automorphism.**
Let $t$ be the real cube root of $2$ and let $K=\mathbb Q(t)\subset\mathbb R$.
The field has degree three over the rationals. It has three rational embeddings into
$\mathbb C$, but its only rational automorphism is the identity and it is not normal.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 3](https://web.archive.org/web/20210519211916id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter3.pdf),
Theorem 3.5.2 and Examples 3.5.3 and 3.5.10, pp. 15–17. -/
public theorem real_cube_root_two_embeddings_automorphisms (t : ℝ) (ht : t ^ 3 = 2) :
    let K := ℚ⟮t⟯
    Module.finrank ℚ K = 3 ∧ Nat.card (K →ₐ[ℚ] ℂ) = 3 ∧
      Nat.card (K ≃ₐ[ℚ] K) = 1 ∧ ¬ Normal ℚ K := by
  let K := ℚ⟮t⟯
  have hroot : aeval t (f ℚ) = 0 := by simp [f,ht,map_ofNat]
  have hm : (f ℚ).Monic := monic_X_pow_sub_C _ (by decide)
  have hi : IsIntegral ℚ t := ⟨f ℚ,hm,hroot⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  have dim : Module.finrank ℚ K = 3 := by
    rw [adjoin.finrank hi,← minpoly.eq_of_irreducible_of_monic irr hroot hm]
    unfold f; compute_degree!
  have fix (σ : K ≃ₐ[ℚ] K) : σ = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective; apply adjoin_algHom_ext
    intro y hy; have H : y = t := Set.mem_singleton_iff.mp hy; subst y
    apply Subtype.ext
    let z : K := AdjoinSimple.gen ℚ t
    have hz : z^3=2 := Subtype.ext ht
    have he := congrArg σ hz
    rw [map_pow,map_ofNat] at he
    exact (show Odd 3 by decide).pow_injective ((congrArg Subtype.val he).trans ht.symm)
  have : Subsingleton (K ≃ₐ[ℚ] K) := ⟨fun x y ↦ (fix x).trans (fix y).symm⟩
  have one : Nat.card (K ≃ₐ[ℚ] K) = 1 := Nat.card_unique
  refine ⟨dim,(Nat.card_eq_fintype_card.trans (AlgHom.card ℚ K ℂ)).trans dim,one,?_⟩
  intro h; have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,h⟩
  have e := IsGalois.card_aut_eq_finrank ℚ K; omega

end
end MetaMathlibExt
