/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-! # A dyadic generator in the field of square root of 478 -/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (m : ℤ) (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2-m*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

/-- **An explicit generator of the ramified dyadic prime in the field of square root of 478.**
Put $t=\sqrt{478}$ and $v=4635+212t$. The quotient $(24-t)/v^2$ generates $(2,t)$. Its
square divided by two is the norm-one unit $1617319577991743-73974475657896t$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§4.2, pp. 53–54, gives the quotient generator and the resulting unit. The integral expansion
$40215912-1839433t$ of the quotient is derived here. -/
public theorem sqrt_478_dyadic_generator_from_seven {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = 478) :
    ∃ t : 𝓞 K, (t : K) = θ ∧
      let A := 40215912 - 1839433 * t
      let e := 1617319577991743 - 73974475657896 * t
      let P := span ({2, t} : Set (𝓞 K))
      (24 - θ) / (4635 + 212 * θ) ^ 2 = (A : K) ∧ P = span {A} ∧ P.IsPrime ∧
        absNorm P = 2 ∧ A ^ 2 = 2 * e ∧ IsUnit e ∧ Algebra.norm ℤ e = 1 := by
  let t : 𝓞 K := ⟨θ,IsIntegral.of_pow (n := 2) (by decide) (hθ ▸ isIntegral_natCast 478)⟩
  have ht : t^2=478 := by apply RingOfIntegers.ext; exact hθ
  let A := 40215912-1839433*t
  let e := 1617319577991743-73974475657896*t
  let P : Ideal (𝓞 K) := span {2,t}
  have nr := coord_norm hK 478 (by norm_num) θ (by simpa using hθ)
  have nrA : Algebra.norm ℤ A = 2 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]; push_cast
    change Algebra.norm ℚ (40215912-1839433*θ) = 2
    have H := nr 40215912 (-1839433); norm_num at H; simpa only [sub_eq_add_neg,neg_mul] using H
  have nrE : Algebra.norm ℤ e = 1 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]; push_cast
    change Algebra.norm ℚ (1617319577991743-73974475657896*θ) = 1
    have H := nr 1617319577991743 (-73974475657896); norm_num at H
    simpa only [sub_eq_add_neg,neg_mul] using H
  have h₂ : (2 : 𝓞 K) ∈ P := subset_span (by simp)
  have hₜ : t ∈ P := subset_span (by simp)
  have pA : P = span {A} := by
    apply le_antisymm
    · apply span_le.mpr; rintro z (rfl | hz)
      · apply mem_span_singleton.mpr; refine ⟨40215912+1839433*t,?_⟩; dsimp [A]
        linear_combination (norm := ring) 1839433^2*ht
      · obtain rfl := Set.mem_singleton_iff.mp hz
        apply mem_span_singleton.mpr; refine ⟨1839433*239+20107956*t,?_⟩; dsimp [A]
        linear_combination (norm := ring) (1839433*20107956)*ht
    · apply (span_singleton_le_iff_mem _).mpr
      have H := P.sub_mem (P.mul_mem_left 20107956 h₂) (P.mul_mem_left 1839433 hₜ)
      convert H using 1; dsimp [A]; ring
  have NP : absNorm P=2 := by rw [pA,absNorm_span_singleton,nrA]; rfl
  refine ⟨t,rfl,?_,pA,isPrime_of_irreducible_absNorm (NP ▸ Nat.prime_two.prime.irreducible),
    NP,?_,?_,nrE⟩
  · change (24-θ)/(4635+212*θ)^2=40215912-1839433*θ
    have nv : (4635:K)+212*θ≠0 := by
      intro z
      have H : (4635+212*θ)*(4635-212*θ)=(-7:K) := by linear_combination -(212^2)*hθ
      rw [z,zero_mul] at H; norm_num at H
    apply (div_eq_iff (pow_ne_zero 2 nv)).mpr
    ring_nf; rw [hθ,show θ^3=478*θ by rw [pow_succ,hθ]]; ring
  · change A^2=2*e; dsimp [A,e]; ring_nf; rw [ht]; ring
  · apply isUnit_iff_exists_inv.mpr; refine ⟨1617319577991743+73974475657896*t,?_⟩
    change (1617319577991743-73974475657896*t)*(1617319577991743+73974475657896*t)=1
    linear_combination -(73974475657896^2)*ht

end MetaMathlibExt
