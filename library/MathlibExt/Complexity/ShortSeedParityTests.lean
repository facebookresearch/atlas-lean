/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Polynomial Matrix Module

private lemma moment_witness {L I : Type*} [Field L] (x : I → L) (inj : Function.Injective x)
    {S : Finset I} (hn : S.Nonempty) {k : ℕ} (small : S.card ≤ k) :
    ∃ j : Fin k, (∑ i ∈ S,x i^j.val) ≠ 0 := by
  classical
  by_contra! zero
  let e := S.equivFin.symm
  have ns := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun _ => (1:L))
    (inj.comp (Subtype.val_injective.comp e.injective)) (fun j => by
      simp only [one_mul,Function.comp_apply]
      rw [e.sum_comp (fun i : S => x i.val ^ j.val),sum_coe_sort S (fun i => x i ^ j.val)]
      exact zero ⟨j.val,j.isLt.trans_le small⟩)
  exact one_ne_zero (congrFun ns ⟨0,card_pos.mpr hn⟩)

open Classical in
/-- **A two-field short seed for testing low-order parities.**
For $\ell,b>0$ and $k\ge0$ there is a generator of $2^\ell$ binary output bits indexed by
$2^{2b}$ equally likely seeds. For every nonempty set of at most $k$ output positions,
let $N_0,N_1$ be the numbers of seeds giving even and odd parity there. Then
$0\le N_0-N_1\le 2^b\max\{k\ell-1,0\}$. In particular its absolute parity bias is
at most $k\ell/2^b$.
The construction encodes field power sums as coefficients of a second-field polynomial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorems 6.30, 6.32 and 6.35, pp. 153–155, give small-bias and
bounded-independence constructions and their asymptotic combination. The exact two-field
parity count, seed cardinality and zero-order convention in this parametrization are proved
here; no time bound is asserted. -/
theorem short_seed_parity_tests (l b k : ℕ) (hl : 0 < l) (hb : 0 < b) :
    ∃ G : Fin (2^(2*b)) → Fin (2^l) → ZMod 2, ∀ S : Finset (Fin (2^l)), S.Nonempty → S.card≤k →
      let odd := (univ.filter fun r => (∑ i ∈ S,G r i)=1).card
      2*odd ≤ 2^(2*b) ∧ 2^(2*b) ≤ 2*odd+(k*l-1)*2^b := by
  classical
  let L := GaloisField 2 l; let K := GaloisField 2 b
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite K
  have cl : Fintype.card L=2^l := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 l hl.ne'
  have ck : Fintype.card K=2^b := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 b hb.ne'
  let E := (Fintype.equivFinOfCardEq cl).symm
  let U := (Module.finBasisOfFinrankEq (ZMod 2) L (GaloisField.finrank 2 hl.ne')).equivFun
  let V := (Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hb.ne')).equivFun
  let j0 : Fin b := ⟨0,hb⟩
  let P (i : Fin (2^l)) : K[X] := ∑ d : Fin (k*l), monomial d.val
    (algebraMap (ZMod 2) K (U (E i^(finProdFinEquiv.symm d).1.val) (finProdFinEquiv.symm d).2))
  let seed := (Fintype.equivFinOfCardEq (show Fintype.card (K × K)=2^(2*b) by
    rw [Fintype.card_prod,ck,two_mul,pow_add])).symm
  let word (r : K × K) (i : Fin (2^l)) := V (r.2*(P i).eval r.1) j0
  refine ⟨fun r => word (seed r),?_⟩; intro S non small odd
  let Q := ∑ i ∈ S,P i
  have coeff i (d : Fin (k*l)) : (P i).coeff d.val =
      algebraMap (ZMod 2) K
        (U (E i^(finProdFinEquiv.symm d).1.val) (finProdFinEquiv.symm d).2) := by
    simp [P,coeff_monomial,Finsupp.single_apply,Fin.val_inj]
  have nz : Q≠0 := by
    obtain ⟨j,neq⟩ := moment_witness E E.injective non small
    intro z; apply neq; apply U.injective; ext t
    have h := congrArg (fun q : K[X] => q.coeff (finProdFinEquiv (j,t)).val) z
    change (∑ i ∈ S,P i).coeff (finProdFinEquiv (j,t)).val=0 at h
    simp only [finsetSum_coeff,coeff,Equiv.symm_apply_apply, ← map_sum] at h
    simpa only [map_sum,Finset.sum_apply,map_zero,Pi.zero_apply] using
      (FaithfulSMul.algebraMap_injective (ZMod 2) K (h.trans (map_zero _).symm))
  let roots := univ.filter fun a => Q.eval a=0
  have deg : roots.card ≤ k*l-1 := (card_le_degree_of_subset_roots (p := Q) (fun x hx =>
    (mem_roots nz).mpr (mem_filter.mp hx).2)).trans (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun d _ =>
        (natDegree_monomial_le _).trans (by have := d.isLt; omega))
  have eval (r : K × K) : (∑ i ∈ S,word r i)=V (r.2*Q.eval r.1) j0 := by
    simp [word,Q,eval_finsetSum,mul_sum,map_sum,Finset.sum_apply]
  let cnt a := (univ.filter fun y : K => V (y*Q.eval a) j0=1).card
  have count : odd=∑ a,cnt a := by
    simp only [odd,card_filter,eval,cnt,seed.sum_comp (fun r : K × K =>
      if V (r.2*Q.eval r.1) j0=1 then (1:ℕ) else 0),Fintype.sum_prod_type]
  have half a : 2*cnt a + (if a∈roots then Fintype.card K else 0)=Fintype.card K := by
    by_cases h : Q.eval a=0
    · simp [cnt,roots,h]
    · let u := V.symm (fun _ => 1); have flip : V u j0=1 := by simp [u]
      have swap := card_equiv (s := univ.filter fun y : K => V (y*Q.eval a) j0=1)
        (t := univ.filter fun y : K => ¬V (y*Q.eval a) j0=1) (Equiv.addRight (u/Q.eval a))
        (fun y => by
          simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,add_mul,
            div_mul_cancel₀ _ h,map_add,Pi.add_apply,flip]
          exact (by decide : ∀ t : ZMod 2,t=1 ↔ ¬t+1=1) _)
      have all := card_filter_add_card_filter_not (s := (univ : Finset K))
        (fun y => V (y*Q.eval a) j0=1)
      rw [card_univ] at all; simp only [roots,mem_filter,mem_univ,true_and,h,ite_false,add_zero]
      dsimp only [cnt]; omega
  have eq := sum_congr (s₁ := (univ : Finset K)) rfl fun a _ => half a
  simp only [sum_add_distrib, ← mul_sum, ← count,sum_ite,sum_const_zero,add_zero,sum_const,
    nsmul_eq_mul,filter_mem_eq_inter,univ_inter,card_univ,ck] at eq
  have e : 2*odd+roots.card*2^b=2^(2*b) := by simpa [two_mul,pow_add] using eq
  exact ⟨by omega,e.symm.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ deg) _)⟩

end MathlibExt.Complexity
