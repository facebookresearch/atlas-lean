/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.LinearCombination

/-!
# The two dyadic primes in the real quadratic field of discriminant seventeen

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, first midterm](http://www.fen.bilkent.edu.tr/~franz/ant06/am1a.pdf),
  problem 3, p. 1, as indexed by the course page.
-/

namespace MetaMathlibExt
open scoped NumberField
open Ideal NumberField
private abbrev T := QuadraticAlgebra ℤ 4 1
private abbrev pair {R : Type*} [CommRing R] (w : R) := Ideal.span ({2,w} : Set R)
private lemma square_pair {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = w + 4) :
    pair w ^ 2 = span {w} := by
  have h : w*w=w+4 := by simpa only [sq] using hw
  have hd : w ∣ (2:R)*2 := ⟨w-1,by linear_combination -h⟩
  apply le_antisymm
  · rw [sq,span_pair_mul_span_pair,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,mem_span_singleton]
    exact ⟨hd,dvd_mul_left ..,dvd_mul_right ..,dvd_mul_right ..⟩
  · apply (span_singleton_le_iff_mem _).mpr
    have h₂ : (2:R) ∈ pair w := subset_span (by simp)
    have h₁ : w ∈ pair w := subset_span (by simp)
    rw [sq]; have H := (pair w * pair w).sub_mem (mul_mem_mul h₁ h₁) (mul_mem_mul h₂ h₂)
    rwa [show w*w-2*2=w by linear_combination h] at H

private lemma product_pair {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = w + 4) :
    pair w * pair (1-w) = span {2} := by
  apply le_antisymm
  · rw [span_pair_mul_span_pair,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,mem_span_singleton]
    refine ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,-2,?_⟩; linear_combination -hw
  · apply (span_singleton_le_iff_mem _).mpr
    have H := (pair w * pair (1-w)).add_mem
      (mul_mem_mul (subset_span (by simp) : w ∈ pair w)
        (subset_span (by simp) : (2:R) ∈ pair (1-w)))
      (mul_mem_mul (subset_span (by simp) : (2:R) ∈ pair w)
        (subset_span (by simp) : 1-w ∈ pair (1-w)))
    convert H using 1; ring

private lemma residue {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = 17) (w : 𝓞 K) (hw : (w : K) = (1 + θ) / 2) (hr : w ^ 2 = w + 4) :
    (pair w).IsPrime ∧ Nonempty ((𝓞 K ⧸ pair w) ≃+* ZMod 2) := by
  have sf : Squarefree (17:ℤ) := (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 17)).squarefree
  let L : T →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨w,by simpa [sq,add_comm] using hr⟩
  have hL (a b : ℤ) : L ⟨a,b⟩=a+b*w := by simp [L,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]
  have sur : Function.Surjective L := by
    intro x; obtain ⟨a,b,hab⟩ := (mem_integralClosure_iff_of_sq_eq hK (m := 17)
      (by simpa using hθ) sf (by decide) x.val).mp x.property
    refine ⟨⟨a,b⟩,?_⟩; rw [hL]; apply Subtype.ext
    change (a:K)+b*(w:K)=x.val
    simpa [hw] using hab.symm
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a,b⟩ h; rw [hL] at h
    have h' := congrArg (algebraMap (𝓞 K) K) h
    change (a:K)+b*(w:K)=0 at h'; rw [hw] at h'
    by_cases hb : b=0
    · subst b; have ha : a=0 := by simpa using h'
      subst a; rfl
    · exfalso; have hb₀ : (b:K) ≠ 0 := by exact_mod_cast hb
      have he : θ=((((-2*a-b:ℤ):ℚ)/b:ℚ):K) := by
        push_cast; apply (eq_div_iff hb₀).2; linear_combination 2*h'
      have hh : (((-2*a-b:ℤ):ℚ)/b)^2=17 := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      have H : IsSquare (17:ℤ) := Rat.isSquare_intCast_iff.mp (show IsSquare ((17:ℤ):ℚ) from
        ⟨_,by simpa [sq] using hh.symm⟩)
      exact (by norm_num : ¬IsSquare (17:ℤ)) H
  let e := RingEquiv.ofBijective L.toRingHom ⟨inj,sur⟩
  let f : T →ₐ[ℤ] ZMod 2 := QuadraticAlgebra.lift ⟨0,by decide +kernel⟩
  let φ := f.toRingHom.comp e.symm.toRingHom
  have heφ (a b : ℤ) : φ (L ⟨a,b⟩)=a := by
    change f (e.symm (e ⟨a,b⟩))=a; simp [f,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]
  have hφ : φ w=0 := by simpa [hL] using heφ 0 1
  have hker : pair w=RingHom.ker φ := by
    apply le_antisymm
    · apply span_le.mpr; intro x hx; rcases hx with rfl|hx
      · change φ 2=0; rw [map_ofNat]; decide
      · exact Set.mem_singleton_iff.mp hx ▸ hφ
    · intro x hx; obtain ⟨⟨a,b⟩,rfl⟩ := sur x; rw [RingHom.mem_ker,heφ] at hx
      obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hx
      rw [hL,hn]; push_cast
      exact (pair w).add_mem ((pair w).mul_mem_right _ (subset_span (by simp)))
        ((pair w).mul_mem_left _ (subset_span (by simp)))
  have hsur : Function.Surjective φ := by
    intro t; obtain ⟨n,hn⟩ := ZMod.intCast_surjective t; exact ⟨L ⟨n,0⟩,(heφ n 0).trans hn⟩
  rw [hker]; exact ⟨RingHom.ker_isPrime _,⟨RingHom.quotientKerEquivOfSurjective hsur⟩⟩

/-- **The two dyadic primes and their squares in the field of square root of seventeen.**
Let $K$ be a quadratic number field containing $\theta$ with $\theta^2=17$. In its ring of
integers put $w=(1+\theta)/2$, $P=(2,w)$ and $Q=(2,1-w)$. The ideals are distinct primes,
both residue rings are isomorphic to $\mathbb F_2$, and $PQ=(2)$, $P^2=(w)$, $Q^2=(1-w)$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, first midterm](http://www.fen.bilkent.edu.tr/~franz/ant06/am1a.pdf),
problem 3, p. 1. The conjugate square and explicit residue-ring identifications are derived here. -/
public theorem sqrt_seventeen_dyadic_principal_square {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = 17) :
    ∃ w : 𝓞 K, (w:K)=(1+θ)/2 ∧ let P := span ({2,w} : Set (𝓞 K))
      let Q := span ({2,1-w} : Set (𝓞 K))
      P.IsPrime ∧ Q.IsPrime ∧ P≠Q ∧ Nonempty ((𝓞 K ⧸ P) ≃+* ZMod 2) ∧
        Nonempty ((𝓞 K ⧸ Q) ≃+* ZMod 2) ∧ P*Q=span {2} ∧ P^2=span {w} ∧ Q^2=span {1-w} := by
  have sf : Squarefree (17:ℤ) := (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 17)).squarefree
  let w : 𝓞 K := ⟨(1+θ)/2,(mem_integralClosure_iff_of_sq_eq hK (m := 17) (by simpa using hθ)
    sf (by decide) _).mpr ⟨0,1,by norm_num⟩⟩
  have hw : w^2=w+4 := by
    apply Subtype.ext; change ((1+θ)/2)^2=(1+θ)/2+4; linear_combination hθ/4
  have hq : (1-w)^2=1-w+4 := by linear_combination hw
  obtain ⟨hp,ep⟩ := residue hK θ hθ w rfl hw
  obtain ⟨hq',eq⟩ := residue hK (-θ) (by simpa using hθ) (1-w) (by change 1-(1+θ)/2=_; ring) hq
  refine ⟨w,rfl,hp,hq',?_,ep,eq,product_pair w hw,square_pair w hw,square_pair (1-w) hq⟩
  intro he; apply hp.ne_top; apply (eq_top_iff_one _).mpr
  change pair w = pair (1-w) at he
  have hmem : 1-w ∈ pair w := by rw [he]; exact subset_span (by simp)
  simpa using (pair w).add_mem hmem (subset_span (by simp) : w ∈ pair w)

end MetaMathlibExt
