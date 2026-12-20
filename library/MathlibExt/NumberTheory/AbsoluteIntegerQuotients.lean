/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Roots

/-!
# Proper quotients of the absolute algebraic integers

## References

* P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
  author's 2017 draft, Chapter 16, Exercise 7, p. 176.
-/

namespace MetaMathlibExt
open Polynomial

private lemma lift_root (p : (integralClosure ℤ (AlgebraicClosure ℚ))[X]) (hp : p.Monic)
    (hd : 0 < p.natDegree) : ∃ x, p.eval x = 0 := by
  let K := AlgebraicClosure ℚ
  let R := integralClosure ℤ K
  let i := algebraMap R K
  have hdeg : 0 < (p.map i).natDegree := (hp.natDegree_map i) ▸ hd
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (p.map i) (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have h : IsIntegral R y := ⟨p,hp,by rw [eval₂_eq_eval_map]; exact hy⟩
  let x : R := ⟨y,isIntegral_trans y h⟩
  refine ⟨x,Subtype.val_injective (a₂ := (0:R)) ?_⟩
  change i (p.eval x) = 0
  rw [← eval_map_apply]; exact hy

/-- **Proper quotients of the ring of all algebraic integers are infinite.**
Let $R$ be the integral closure of $\mathbb Z$ in an algebraic closure of $\mathbb Q$.
For every proper ideal $I$ of $R$, the quotient ring $R/I$ is infinite.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's 2017 draft, Chapter 16, Exercise 7, p. 176. -/
public theorem infinite_quotient_absolute_algebraic_integers
    (I : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (hI : I ≠ ⊤) :
    Infinite ((integralClosure ℤ (AlgebraicClosure ℚ)) ⧸ I) := by
  classical
  let R := integralClosure ℤ (AlgebraicClosure ℚ)
  let S := R ⧸ I
  let π := Ideal.Quotient.mk I
  let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hI
  apply not_finite_iff_infinite.mp
  intro hf; let : Fintype S := Fintype.ofFinite S
  choose u hu using (Ideal.Quotient.mk_surjective (I := I))
  let g : R[X] := ∏ a : S, (X-C (u a))
  have hg : g.Monic := monic_prod_X_sub_C u Finset.univ
  have hd : 0 < g.natDegree := by simpa [g] using (Fintype.card_pos : 0 < Fintype.card S)
  have hmon := hg.add_of_left (q := 1) (by simpa using natDegree_pos_iff_degree_pos.mp hd)
  obtain ⟨x,hx⟩ := lift_root (g+1) hmon
    (by simpa using hd)
  have hzero : (∏ a : S, (π x-π (u a))) = 0 := Finset.prod_eq_zero (Finset.mem_univ (π x))
    (by rw [hu,sub_self])
  have he := congrArg π hx
  simp only [g,eval_add,eval_one,eval_prod,eval_sub,eval_X,eval_C,map_add,map_prod,map_sub,
    map_one,map_zero] at he
  rw [hzero,zero_add] at he; exact one_ne_zero he

end MetaMathlibExt
