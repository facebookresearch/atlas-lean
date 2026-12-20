/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! # Realizing a prescribed characteristic polynomial and minimal polynomial -/

open Module Polynomial LinearMap Matrix

namespace Module.End

/-- **Realization of a prescribed minimal and characteristic polynomial.**
Let $p,q$ be monic complex polynomials with the same set of roots and with $p$ dividing $q$.
There is an endomorphism of $\mathbb C^{\deg q}$ whose minimal polynomial is $p$ and whose
characteristic polynomial is $q$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8B, Exercise 21, p. 317](https://linear.axler.net/LADR4e.pdf#page=331), over the complex
numbers. The degree-zero case $p=q=1$, giving an operator on the zero space, is derived here. -/
public theorem exists_minpoly_eq_and_charpoly_eq (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hd : p ∣ q) (hroots : ∀ z, p.IsRoot z ↔ q.IsRoot z) :
    ∃ T : End ℂ (Fin q.natDegree → ℂ), minpoly ℂ T = p ∧ T.charpoly = q := by
  classical
  obtain ⟨r, hqr⟩ := hd
  have hr : r.Monic := hp.of_mul_monic_left (hqr ▸ hq)
  -- Use one scalar coordinate per root of the quotient, retaining repetitions.
  let l := r.roots.toList
  let d (i : Fin l.length) : ℂ := l[i.val]
  have hdroot (i) : p.eval (d i) = 0 := by
    apply (hroots _).mpr
    have hi : r.IsRoot (d i) := isRoot_of_mem_roots <| Multiset.mem_toList.mp (List.getElem_mem ..)
    change r.eval (d i) = 0 at hi
    rw [hqr]; change (p * r).eval (d i) = 0; rw [eval_mul, hi, mul_zero]
  have hprod : (∏ i, (X - C (d i))) = r := by
    rw [← Fin.prod_ofFn]
    change (List.ofFn (fun i : Fin l.length => (fun z : ℂ => X - C z) l[i.val])).prod = r
    rw [List.ofFn_getElem_eq_map l (fun z : ℂ => X - C z)]
    exact (Multiset.prod_map_toList ..).trans
      ((IsAlgClosed.splits r).eq_prod_roots_of_monic hr).symm
  -- Multiplication by the class of X supplies a cyclic block with minimal polynomial p.
  let A := AdjoinRoot p
  let a : A := AdjoinRoot.root p
  let : Module.Finite ℂ A := hp.finite_adjoinRoot
  let P := Algebra.lmul ℂ A a
  have ha : minpoly ℂ a = p := by
    simpa only [hp.leadingCoeff, inv_one, map_one, mul_one] using AdjoinRoot.minpoly_root hp.ne_zero
  have hcP : P.charpoly = p := by
    have h := charpoly_leftMulMatrix (AdjoinRoot.powerBasis hp.ne_zero)
    rw [Algebra.leftMulMatrix_apply, charpoly_toMatrix, AdjoinRoot.powerBasis_gen] at h
    exact h.trans ha
  let B := Fin l.length → ℂ
  let D := Algebra.lmul ℂ B d
  have hcD : D.charpoly = r := by
    have he : D = (Matrix.diagonal d).toLin' := by
      apply LinearMap.ext; intro v; funext i
      exact (Matrix.mulVec_diagonal d v i).symm
    rw [he, Matrix.charpoly_toLin', Matrix.charpoly_diagonal, hprod]
  -- Passing to the product algebra adds the extra characteristic factors but no minimal ones.
  let s : A × B := (a, d)
  let S := Algebra.lmul ℂ (A × B) s
  have hchar : S.charpoly = q := by
    have he : S = P.prodMap D := by ext x <;> rfl
    rw [he, charpoly_prodMap, hcP, hcD, hqr]
  have hpa := minpoly.aeval ℂ a
  rw [ha] at hpa
  have hps : aeval s p = 0 := by
    rw [aeval_prod_apply]; apply Prod.ext hpa; funext i
    exact (aeval_pi_apply₂ d p i).trans (hdroot i)
  have hmin : minpoly ℂ S = p := by
    rw [show minpoly ℂ S = minpoly ℂ s from
      minpoly.algHom_eq (Algebra.lmul ℂ _) Algebra.lmul_injective s]
    refine eq_of_monic_of_associated (minpoly.monic ⟨p, hp, hps⟩) hp (associated_of_dvd_dvd
      (minpoly.dvd ℂ s hps) ?_)
    calc p = minpoly ℂ a := ha.symm
         _ ∣ minpoly ℂ s := minpoly.dvd ℂ a ?_
    have e := minpoly.aeval ℂ s; rw [aeval_prod_apply] at e; exact congrArg Prod.fst e
  have dimEq : finrank ℂ (A × B) = finrank ℂ (Fin q.natDegree → ℂ) := by
    rw [← S.charpoly_natDegree, hchar, finrank_fin_fun]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dimEq
  exact ⟨e.conj S, (minpoly.algEquiv_eq (e.conjAlgEquiv ℂ) S).trans hmin,
    (e.charpoly_conj S).trans hchar⟩

end Module.End
