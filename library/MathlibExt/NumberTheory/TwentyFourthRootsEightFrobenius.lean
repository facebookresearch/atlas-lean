/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuarticOrbit
open Polynomial AdjoinRoot

public local instance prime97 : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev F := ZMod 97
/-- Constant terms subtracted from the six quartic factors, in cyclic order. -/
@[expose] public def radicand : Fin 6 → ZMod 97 := ![5, 83, 78, 92, 14, 19]
private lemma nsq (j : Fin 6) (x : F) : x ^ 2 ≠ radicand j ∧ x ^ 2 ≠ -radicand j :=
  (by decide +kernel : ∀ (i : Fin 6) (a : F), a ^ 2 ≠ radicand i ∧ a ^ 2 ≠ -radicand i) j x
private lemma quartic (j : Fin 6) : Irreducible (X ^ 4 - C (radicand j)) := by
  let c := radicand j
  have h : Irreducible (X ^ 2 - C c) := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    fun b => (nsq j b).1
  let quadraticIrred : Fact (Irreducible (X ^ 2 - C c)) := ⟨h⟩
  apply irreducible_X_pow_mul_sub_C (n := 2) h
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b e
  have eq := congrArg (Algebra.norm F) e
  rw [map_pow, norm_root_X_pow_sub_C (by decide : 2 ≠ 0)] at eq
  exact (nsq j _).2 (by simpa using eq)
/-- The polynomial defining the common splitting field. -/
@[expose] public noncomputable def modulus : (ZMod 97)[X] := X ^ 4 - C 5
public local instance irreducibleFour : Fact (Irreducible modulus) := ⟨quartic 0⟩
private abbrev E := AdjoinRoot modulus
private noncomputable abbrev t : E := root modulus
private lemma fourth : t ^ 4 = algebraMap F E 5 := root_X_pow_sub_C_pow 4 (5 : F)
private lemma zr : IsPrimitiveRoot (43 : F) 24 := by
  refine ⟨by decide +kernel, ?_⟩
  intro l hl; by_contra hd
  have h := congrArg (fun z : F => z) hl
  have pp : (43 : F)^l = 43^(l%24) := by
    conv_lhs => rw [← Nat.mod_add_div l 24, pow_add, pow_mul]
    rw [show (43 : F)^24=1 by decide +kernel, one_pow, mul_one]
  have h0 := (by decide +kernel : ∀ i : Fin 24, (43 : F)^i.val=1 → i.val=0)
    ⟨l%24, by omega⟩ (pp.symm.trans h)
  exact hd (Nat.dvd_of_mod_eq_zero h0)
private lemma powerTest (d : ℕ) (hd : d ∣ 24) : (∃ b : F, b ^ d = 8) ↔ d ∣ 6 := by
  exact (by decide +kernel : ∀ n : Fin 25, n.val ∣ 24 → ((∃ b : F, b ^ n.val = 8) ↔ n.val ∣ 6))
    ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
private lemma cval (j : Fin 6) : (43 : F) ^ (4 * j.val) * 5 = radicand j :=
  (by decide +kernel : ∀ i : Fin 6, (43 : F) ^ (4*i.val)*5 = radicand i) j
private lemma factor : (X ^ 24 - C 8 : F[X]) = ∏ j : Fin 6, (X ^ 4 - C (radicand j)) := by
  have prim : IsPrimitiveRoot ((43 : F)^4) 6 := zr.pow_of_dvd (by decide : 4 ≠ 0) (by decide)
  have h := X_pow_sub_C_eq_prod prim (by decide : 0 < 6) (by decide +kernel : (5 : F)^6=8)
  apply_fun (fun p : F[X] => p.comp (X^4)) at h
  have hc (i : Fin 6) : C (43 : F) ^ (i.val*4) * C 5 = C (radicand i) := by
    rw [← C.map_pow, ← C.map_mul, mul_comm i.val, cval]
  simpa [Polynomial.prod_comp, ← Fin.prod_univ_eq_prod_range, ← pow_mul, mul_comm 4, hc] using h
private lemma degree : Module.finrank F E = 4 := by
  rw [(powerBasis (f := modulus) irreducibleFour.out.ne_zero).finrank, powerBasis_dim]
  exact natDegree_X_pow_sub_C _
private local instance finiteE : Module.Finite F E :=
  (powerBasis irreducibleFour.out.ne_zero).finite
private local instance finiteTypeE : Finite E := Module.finite_of_finite F
private noncomputable abbrev fr := FiniteField.frobeniusAlgEquivOfAlgebraic F E
private noncomputable def point (j : ℕ) := algebraMap F E ((43 : F)^j) * t
private lemma t97 : t ^ 97 = algebraMap F E (22 : F) * t := by
  change t ^ (4*24+1) = _
  rw [pow_succ, pow_mul, fourth, ← map_pow]
  exact congrArg (fun z : F => algebraMap F E z * t) (by decide +kernel)
private lemma advance (j : ℕ) : fr (point j) = point (j+6) := by
  unfold point; rw [map_mul, AlgEquiv.commutes]; change _ * t ^ Fintype.card F = _
  rw [ZMod.card, t97, pow_add, map_mul]; have h : (43 : F)^6=22 := by decide +kernel
  rw [h]; ring
private lemma residues (j : ℕ) : point (j%24) = point j := by
  unfold point; congr 2
  conv_rhs => rw [← Nat.mod_add_div j 24, pow_add, pow_mul]
  rw [zr.pow_eq_one, one_pow, mul_one]
private lemma points (j : Fin 24) :
    (point j.val)^4=algebraMap F E (radicand ⟨j.val%6, by omega⟩) := by
  rw [point, mul_pow, fourth, ← map_pow, ← map_mul]
  exact congrArg _ ((by decide +kernel : ∀ j : Fin 24, ((43 : F)^j.val)^4*5=
    radicand ⟨j.val%6, by omega⟩) j)
private lemma t24 : t^24=algebraMap F E 8 := by
  rw [show (24 : ℕ)=4*6 by decide, pow_mul, fourth, ← map_pow]
  exact congrArg _ (by decide +kernel : (5 : F)^6=8)
private lemma allRoots (z : E) : z^24=algebraMap F E 8 ↔ ∃ j : Fin 24, z=point j.val := by
  have hp := zr.map_of_injective (algebraMap F E).injective
  have eq := hp.nthRoots_eq t24
  rw [← mem_nthRoots (by decide : 0<24), eq]
  simp only [Multiset.mem_map, Multiset.mem_range, point, map_pow, Fin.exists_iff]
  exact ⟨fun ⟨i,e,h⟩ => ⟨i,e,h.symm⟩, fun ⟨i,e,h⟩ => ⟨i,e,h.symm⟩⟩
private lemma splitting : IsSplittingField F E (X^24-C 8) := by
  constructor
  · simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (zr.map_of_injective (algebraMap F E).injective) t24
  · apply top_unique; rw [← AdjoinRoot.adjoinRoot_eq_top (f := modulus)]
    apply Algebra.adjoin_mono; rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne]
    · simpa [aeval_def] using sub_eq_zero.mpr t24
    · exact X_pow_sub_C_ne_zero (by decide) _
private lemma distinct : Function.Injective (fun j : Fin 24 => point j.val) := by
  classical
  intro i j e; unfold point at e; apply Fin.ext
  have hn : t ≠ 0 := root_X_pow_sub_C_ne_zero (by decide : 1 < 4) (5 : F)
  exact zr.pow_inj i.isLt j.isLt ((algebraMap F E).injective (mul_right_cancel₀ hn e))
private lemma five : orderOf (5 : F)=96 := by
  apply (orderOf_eq_iff (by decide)).mpr; refine ⟨by decide +kernel, ?_⟩; intro m hm hm'
  exact (by decide +kernel : ∀ i : Fin 96, 0 < i.val → (5 : F)^i.val ≠ 1) ⟨m,hm⟩ hm'
end QuarticOrbit
open QuarticOrbit Polynomial
attribute [local instance] QuarticOrbit.finiteE QuarticOrbit.finiteTypeE
attribute [local instance] QuarticOrbit.prime97 QuarticOrbit.irreducibleFour

/-- **Six quartic Frobenius orbits of the twenty-fourth roots of eight modulo ninety-seven.**
In the field with 97 elements, 5 has order 96 and sixth power 8. The element
8 has a d-th root for d dividing 24 exactly when d divides 6. The polynomial X²⁴−8 has six
irreducible factors X⁴−c with c equal to 5, 83, 78, 92, 14 and 19. Adjoining a fourth root t of 5
splits them all. Its 24 roots are 43ʲt; Frobenius adds 6 to the exponent modulo 24, so the six
quartics give six orbits of length four. Frobenius generates the Galois group of order four.

Source: I. Kiming, [Comment on Proposition 6.8.2, p. 1](https://web.math.ku.dk/~kiming/lecture_notes/2003-2004-algebraic_number_theory_koch/6.8.2.pdf#page=1)
(not read; unverified). The note treats common root exponents and conjugate factors.
The finite field and its orbits are calculated here. -/
public theorem six_quartic_frobenius_orbits_of_the_twenty_fourth_roots_of_eight_modulo_ninety_seven
    : let F := ZMod 97; let E := AdjoinRoot modulus
    orderOf (5 : F) = 96 ∧ (5 : F)^6 = 8 ∧
    (∀ d : ℕ, d ∣ 24 → ((∃ b : F, b^d=8) ↔ d ∣ 6)) ∧
    (X^24-C 8 : F[X]) = ∏ j : Fin 6, (X^4-C (radicand j)) ∧
    (∀ j, Irreducible (X^4-C (radicand j))) ∧
    IsSplittingField F E (X^24-C 8) ∧ Module.finrank F E = 4 ∧
    let r (j : Fin 24) := algebraMap F E ((43 : F)^j.val) * AdjoinRoot.root modulus
    Function.Injective r ∧ (∀ z : E, z^24=algebraMap F E 8 ↔ ∃ j, z=r j) ∧
    (∀ j : Fin 24, (r j)^4=algebraMap F E (radicand ⟨j.val%6, by omega⟩)) ∧
    ∃ φ : E ≃ₐ[F] E, (∀ z, φ z=z^97) ∧
      (∀ j, φ (r j)=r ⟨(j.val+6)%24, by omega⟩) ∧ orderOf φ=4 ∧
      ∀ σ : E ≃ₐ[F] E, ∃ k : Fin 4, φ^k.val=σ := by
  refine ⟨five, by decide +kernel, powerTest, factor, quartic, splitting, degree, distinct,
    allRoots, points, fr, fun z => ?_, fun j => (advance j.val).trans (residues _).symm, ?_, ?_⟩
  · change z ^ Fintype.card (ZMod 97) = _; rw [ZMod.card]
  · exact (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _).trans QuarticOrbit.degree
  · intro σ; obtain ⟨k,h⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow _ _).2 σ
    exact ⟨⟨k.val, QuarticOrbit.degree ▸ k.isLt⟩, h⟩

end MetaMathlibExt
