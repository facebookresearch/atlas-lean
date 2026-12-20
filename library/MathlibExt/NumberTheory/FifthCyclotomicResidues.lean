/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-!
# Four reductions of the fifth cyclotomic polynomial

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 6, Example 6.15.
-/

namespace Polynomial
open Finset

private lemma five (K : Type*) [CommRing K] : cyclotomic 5 K = X^4+X^3+X^2+X+1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]; simp [sum_range_succ]; ring

private lemma eval_ext {p : ℕ} [Fact p.Prime] {u v : (ZMod p)[X]}
    (h : ∀ x : ZMod p, u.eval x = v.eval x) (h₁ : u.natDegree < p) (h₂ : v.natDegree < p) : u=v :=
  eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id h (by simpa using max_lt h₁ h₂)

private noncomputable def crtAlg {p : ℕ} [NeZero p] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (e : A ≃+* B) : A ≃ₐ[ZMod p] B :=
  { e with
    commutes' := fun r => by
      change e _ = _; rw [← ZMod.natCast_zmod_val r]; simp only [map_natCast] }

/-- **Four factorization patterns for the fifth cyclotomic polynomial.**
Let $\Phi_5(X)=X^4+X^3+X^2+X+1$. Over $\mathbb F_2$ it is irreducible; over $\mathbb F_5$
it is $(X-1)^4$; over $\mathbb F_{11}$ its distinct roots are $3,4,5,9$; over $\mathbb F_{19}$
it is the product of two irreducibles $X^2+5X+1$ and $X^2-4X+1$.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 6](https://math.mit.edu/classes/18.785/2025/LectureNotes6.pdf), Fall 2025, Example 6.15, p. 9. -/
public theorem fifth_cyclotomic_four_reductions :
    Irreducible (cyclotomic 5 (ZMod 2)) ∧
    cyclotomic 5 (ZMod 5) = (X - 1) ^ 4 ∧
    cyclotomic 5 (ZMod 11) = (X - 3) * (X - 4) * (X - 5) * (X - 9) ∧
    let g : (ZMod 19)[X] := X ^ 2 + 5 * X + 1
    let h : (ZMod 19)[X] := X ^ 2 - 4 * X + 1
    cyclotomic 5 (ZMod 19) = g*h ∧ Irreducible g ∧ Irreducible h := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬2 ∣ 5) dvd_rfl
    rw [natDegree_cyclotomic]; change 4 = orderOf _; symm
    apply orderOf_eq_of_pow_and_pow_div_prime
    · apply Units.ext; decide
    · intro l hl h
      have hl2 : l=2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
        (hl.dvd_of_dvd_pow (show l ∣ 2^2 from h))
      subst l; decide
  all_goals first | rw [five]; apply eval_ext | apply irreducible_of_degree_le_three_of_not_isRoot
  all_goals
    first
    | intro x; simp only [IsRoot.def,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
      revert x; decide +kernel
    | (have hn : (X^2+5*X+1 : (ZMod 19)[X]).natDegree = 2 := by compute_degree!
       rw [hn]; decide)
    | (have hn : (X^2-4*X+1 : (ZMod 19)[X]).natDegree = 2 := by compute_degree!
       rw [hn]; decide)
    | (compute_degree; norm_num)

/-- **The split and quadratic residue algebras at eleven and nineteen.**
For $p=11,19$, put $A_p=\mathbb F_p[X]/(\Phi_5)$. As an algebra over its prime field,
$A_{11}$ is a product of four copies of $\mathbb F_{11}$, and $A_{19}$ is the product of
the two quadratic fields obtained by adjoining roots of $X^2+5X+1$ and $X^2-4X+1$.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 6](https://math.mit.edu/classes/18.785/2025/LectureNotes6.pdf), Fall 2025, Example 6.15, p. 9. The algebra isomorphisms follow here by the Chinese remainder theorem. -/
public theorem fifth_cyclotomic_residue_algebras :
    Nonempty (AdjoinRoot (cyclotomic 5 (ZMod 11)) ≃ₐ[ZMod 11] (Fin 4 → ZMod 11)) ∧
    Nonempty (AdjoinRoot (cyclotomic 5 (ZMod 19)) ≃ₐ[ZMod 19]
      AdjoinRoot (X^2+5*X+1 : (ZMod 19)[X]) × AdjoinRoot (X^2-4*X+1 : (ZMod 19)[X])) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨-,-,hf,hg,hi,hj⟩ := fifth_cyclotomic_four_reductions
  constructor
  · let r : Fin 4 → ZMod 11 := ![3,4,5,9]
    let f (i : Fin 4) := X-C (r i)
    let J (i : Fin 4) := Ideal.span {f i}
    have inj : Function.Injective r := by decide +revert
    have cop : Pairwise (fun i j => IsCoprime (J i) (J j)) := fun i j h =>
      (Ideal.isCoprime_span_singleton_iff ..).mpr
        (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (inj.ne h))))
    have eqn : Ideal.span {cyclotomic 5 (ZMod 11)} = ⨅ i, J i := by
      have hp : ∏ i, f i = cyclotomic 5 (ZMod 11) := by
        rw [hf,Fin.prod_univ_four]; simp [f,r,map_ofNat,mul_assoc]
      rw [← hp,← Ideal.prod_span_singleton]; simpa [J] using
        (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := univ) (J := J) (fun _ _ _ _ h => cop h))
    let e := (Ideal.quotEquivOfEq eqn).trans (Ideal.quotientInfRingEquivPiQuotient J cop)
    exact ⟨crtAlg (e.trans (RingEquiv.piCongrRight fun i =>
      (quotientSpanXSubCAlgEquiv (r i)).toRingEquiv))⟩
  · let g : (ZMod 19)[X] := X^2+5*X+1
    let h : (ZMod 19)[X] := X^2-4*X+1
    have hc : IsCoprime g h := by
      refine ⟨2*(X-4),1-2*(X-4),?_⟩
      apply eval_ext
      · intro x; simp only [g,h,eval_one,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_ofNat]
        revert x; decide +kernel
      · dsimp [g,h]; compute_degree; norm_num
      · simp
    have eqn : Ideal.span {cyclotomic 5 (ZMod 19)} = Ideal.span {g} * Ideal.span {h} := by
      rw [hg,Ideal.span_singleton_mul_span_singleton]
    exact ⟨crtAlg ((Ideal.quotEquivOfEq eqn).trans
      (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff ..).mpr hc)))⟩

end Polynomial
