/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Complexity.SmallBias

open Finset
open scoped BigOperators

open Polynomial Module

private lemma balanced {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (φ : K →ₗ[ZMod 2] ZMod 2) (nz : φ ≠ 0) {v : K} (hv : v ≠ 0) :
    2*(univ.filter fun b : K => φ (b*v)=1).card = Fintype.card K := by
  classical
  obtain ⟨u,h⟩ := DFunLike.ne_iff.mp nz
  have bit : ∀ z : ZMod 2, z ≠ 0 → z=1 := by decide
  have hu : φ u=1 := bit _ h
  have switch : (univ.filter fun b : K => φ (b*v)=1).card =
      (univ.filter fun b : K => ¬φ (b*v)=1).card := by
    refine card_equiv (Equiv.addRight (u/v)) fun b => ?_
    simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,add_mul,div_mul_cancel₀ _ hv,
      map_add,hu]; exact (by decide : ∀ z : ZMod 2, z=1 ↔ ¬z+1=1) _
  have total := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun b => φ (b*v)=1)
  rw [card_univ] at total; omega

open Classical in
/-- **A packed small-bias generator from two uniform field elements.**
Let $K$ be a finite field over the binary field with binary basis $e_0,\ldots,e_{l-1}$.
For independent uniform $a,b\in K$, output the $ml$ bits $\phi(ba^i e_j)$ for $0\le i<m$
and $0\le j<l$, using any nonzero binary linear functional $\phi$. For any nonzero binary
mask $w$, form $P(X)=\sum_i(\sum_j w_{ij}e_j)X^i$. The bias of the selected parity
(probability of zero minus probability of one) equals the fraction of roots of $P$ in $K$;
it lies between zero and $\max\{m-1,0\}/|K|$. Equivalently, twice the number of odd outputs
plus $|K|$ times the root count is exactly $|K|^2$, counting ordered seed pairs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 6.30, pp. 153–154, constructs a small-bias multiset. Exercise
6.23(a–b), p. 166, asks for a lower polynomial degree and a basis-packed modification. The
count with zero-based powers and an arbitrary nonzero binary linear functional is proved here. -/
theorem packed_field_parity_generator {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {m l : ℕ} (basis : Basis (Fin l) (ZMod 2) K) (φ : K →ₗ[ZMod 2] ZMod 2) (nz : φ ≠ 0)
    (w : Fin m → Fin l → ZMod 2) (non : w ≠ 0) :
    let c := fun i => ∑ j, w i j • basis j
    let roots := univ.filter fun a : K => (∑ i, c i * a^i.val) = 0
    let odd := univ.filter fun p : K × K => (∑ i, ∑ j, w i j*φ (p.2*p.1^i.val*basis j)) = 1
    2*odd.card + roots.card*Fintype.card K = Fintype.card K ^ 2 ∧ roots.card ≤ m-1 := by
  classical
  intro c roots odd
  let val a := ∑ i, c i*a^i.val
  have pair (a b : K) : (∑ i, ∑ j, w i j*φ (b*a^i.val*basis j)) = φ (b*val a) := by
    simp only [val,c,mul_sum,sum_mul,map_sum,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; congr 2; ring
  have ct a : 2*(univ.filter fun b : K => φ (b*val a)=1).card +
      (if val a=0 then Fintype.card K else 0) = Fintype.card K := by
    by_cases z : val a=0
    · simp [z]
    · simpa [z] using balanced φ nz z
  have ocount : odd.card = ∑ a, (univ.filter fun b : K => φ (b*val a)=1).card := by
    dsimp only [odd]; simp only [card_filter]; rw [Fintype.sum_prod_type]; simp_rw [pair]
  constructor
  · have h := sum_congr (s₁ := (univ : Finset K)) rfl (fun a _ => ct a)
    rw [sum_add_distrib, ← mul_sum, ← ocount] at h
    simpa [roots,val,sum_ite,eq_comm,sq,Nat.mul_comm] using h
  · let P : K[X] := ∑ i, monomial i.val (c i)
    have coeff i : P.coeff i.val = c i := by
      simp [P,coeff_monomial,Finsupp.single_apply,Fin.val_inj]
    have cp i : basis.equivFun (c i) = w i := by
      ext j; simp [c,map_sum,Finset.sum_apply,Finsupp.single_apply,mul_ite]
    have pn : P ≠ 0 := by
      intro z; apply non; funext i j; have h := coeff i; rw [z] at h
      have zero : c i=0 := by simpa [eq_comm] using h
      simpa [zero] using (congrFun (cp i) j).symm
    have deg : P.natDegree ≤ m-1 := natDegree_sum_le_of_forall_le _ _
      (fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega))
    apply le_trans (card_le_degree_of_subset_roots (p := P) ?_) deg
    intro a ha; apply (mem_roots pn).mpr; change P.eval a=0
    have z : (∑ i, c i*a^i.val)=0 := (mem_filter.mp (show a ∈ roots from ha)).2
    simpa [P,eval_finsetSum,eval_monomial] using z

end MathlibExt.Complexity.SmallBias
