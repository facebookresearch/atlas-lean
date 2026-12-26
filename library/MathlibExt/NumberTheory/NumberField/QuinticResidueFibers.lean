/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Split the two residue fibers of a quintic order

## References

* W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §§4.1.2 and 4.2, pp. 51–54.
-/

namespace Polynomial

private noncomputable abbrev quintic (R : Type*) [CommRing R] : R[X] := X^5 + 7*X^4 + 3*X^2 - X + 1

private lemma binary_irreducible : Irreducible (quintic (ZMod 2)) := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have deg : (quintic (ZMod 2)).natDegree = 5 := by unfold quintic; compute_degree!
  have hpos : 0 < (quintic (ZMod 2)).natDegree := by omega
  refine (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (f := quintic (ZMod 2))).mpr ⟨hpos, ?_⟩
  rw [deg, Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · refine ⟨X + X^2 + X^4 + X^6 + X^9 + X^13 + X^15 + X^16 + X^17
      + X^18 + X^19 + X^21 + X^22 + X^25 + X^26 + X^27,?_⟩
    change X^32-X = quintic (ZMod 2) * _
    unfold quintic
    linear_combination (- X - X^3 - 2*X^4 - 3*X^5 - 6*X^6 - 5*X^8 - X^9 - 3*X^10 - 2*X^11
      - 4*X^13 - 2*X^15 - 5*X^17 - 2*X^18 - 5*X^19 - 5*X^20 - 6*X^21 - 4*X^22 - 5*X^23
      - 2*X^24 - 4*X^25 - 4*X^26 - 2*X^27 - X^28 - 5*X^29 - 4*X^30 - 4*X^31)*ch
  · intro m hm hne
    have h₁ := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm
    obtain rfl := h₁.resolve_right hne
    simp only [pow_one]; refine ⟨1, -(1 + X^3), ?_⟩; unfold quintic
    linear_combination (X^2 + 4*X^4)*ch

private noncomputable abbrev linA : (ZMod 5)[X] := X+2
private noncomputable abbrev linB : (ZMod 5)[X] := X+3
private noncomputable abbrev quad : (ZMod 5)[X] := X^2+4*X+2

private lemma two_factor_crt {K : Type*} [Field K] (f g : K[X]) (hc : IsCoprime f g) :
    Nonempty (AdjoinRoot (f*g) ≃+* AdjoinRoot f × AdjoinRoot g) := by
  let I := Ideal.span ({f} : Set K[X]); let J := Ideal.span ({g} : Set K[X])
  have h : Ideal.span ({f*g} : Set K[X]) = I*J := (Ideal.span_singleton_mul_span_singleton f g).symm
  exact ⟨(Ideal.quotEquivOfEq h).trans (Ideal.quotientMulEquivQuotientProd I J
    ((Ideal.isCoprime_span_singleton_iff f g).mpr hc))⟩

/-- **Two residue fibers of a quintic order.** For $f=X^5+7X^4+3X^2-X+1$, the quotient
by $f$ over $\mathbb F_2$ is a field. Over $\mathbb F_5$ there are two distinct linear
factors, one of multiplicity two, and an irreducible quadratic. The residue algebra splits
as the three corresponding quotients; the doubled factor contains a nonzero square-zero element.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§§4.1.2 and 4.2, pp. 51–54. The residue-algebra decomposition and nilpotent certificate are
derived here from the displayed factorization and the Chinese remainder theorem. -/
public theorem quintic_residue_fibers_two_five :
    let f₂ : (ZMod 2)[X] := X^5 + 7*X^4 + 3*X^2 - X + 1
    let f₅ : (ZMod 5)[X] := X^5 + 7*X^4 + 3*X^2 - X + 1
    let A : (ZMod 5)[X] := X+2
    let B : (ZMod 5)[X] := X+3
    let C : (ZMod 5)[X] := X^2+4*X+2
    IsField (AdjoinRoot f₂) ∧ f₅ = A * B^2 * C ∧ Irreducible C ∧
      Nonempty (AdjoinRoot f₅ ≃+* (AdjoinRoot A × AdjoinRoot (B^2)) × AdjoinRoot C) ∧
      ∃ z : AdjoinRoot (B^2), z ≠ 0 ∧ z^2 = 0 := by
  have tab : ∀ x : ZMod 5, x^2 + 4*x + 2 ≠ 0 := by decide +kernel
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ch : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
  have fac : quintic (ZMod 5) = linA * linB^2 * quad := by
    unfold quintic linA linB quad; linear_combination (- 7 - 23*X - 23*X^2 - 11*X^3 - X^4)*ch
  have hAB : IsCoprime linA linB := ⟨-1,1,by unfold linA linB; ring⟩
  have hAC : IsCoprime linA quad := ⟨-2*linA,2, by unfold linA quad; linear_combination -ch⟩
  have hBC : IsCoprime linB quad := ⟨X+1,-1, by unfold linB quad; ring⟩
  have hd : quad.natDegree = 2 := by unfold quad; compute_degree!
  have irr : Irreducible quad := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro x; unfold IsRoot quad; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
    exact tab x
  obtain ⟨e⟩ := two_factor_crt (linA*linB^2) quad (hAC.mul_left hBC.pow_left)
  obtain ⟨e'⟩ := two_factor_crt linA (linB^2) hAB.pow_right
  refine ⟨AdjoinRoot.isField_iff_irreducible.mpr binary_irreducible,fac,irr,?_, ?_⟩
  · change Nonempty (AdjoinRoot (quintic (ZMod 5)) ≃+* _)
    rw [fac]; exact ⟨e.trans (RingEquiv.prodCongr e' (RingEquiv.refl _))⟩
  · refine ⟨AdjoinRoot.mk (linB^2) linB, ?_, ?_⟩
    · apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
      · unfold linB; monicity!
      · have h : linB.natDegree = 1 := by unfold linB; compute_degree!
        intro e; rw [e,natDegree_zero] at h; contradiction
      · have h : linB.natDegree = 1 := by unfold linB; compute_degree!
        rw [natDegree_pow, h]; decide
    · rw [← map_pow,AdjoinRoot.mk_self]

end Polynomial
