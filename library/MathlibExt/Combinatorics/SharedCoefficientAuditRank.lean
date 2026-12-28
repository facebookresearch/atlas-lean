/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Rank cost of reusing a linear fingerprint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §3.5.2, Construction 3.23, pp. 64–65. Vadhan
discusses identity testing and linear finite-field hash maps. The batched shared-coefficient audit
and its rank cost are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SharedCoefficientAuditRank
open Finset Module LinearMap

/-- **Blind coefficient choices for a linear audit.** Given a joint linear map
from coefficients to site readouts, keep the coefficient vectors that give zero at every
site. No basis of the image or assumption of independent site rows is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §3.5.2, Construction 3.23, pp. 64–65. Vadhan
discusses finite-field linear hashing. The shared batched linear audit is defined here. -/
noncomputable def blind {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [DecidableEq W]
    (T : V →ₗ[F] W) := univ.filter (fun v ↦ T v=0)

private theorem count {F V W : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [FiniteDimensional F V] [AddCommGroup W] [Module F W] [DecidableEq W]
    (T : V →ₗ[F] W) :
    (blind T).card=(Fintype.card F)^(finrank F V-finrank F (LinearMap.range T)) := by
  classical
  have dim := T.finrank_range_add_finrank_ker
  have eq : (blind T).card=Fintype.card (LinearMap.ker T) := by
    simp [blind,Fintype.card_subtype,LinearMap.mem_ker]
  rw [eq,Module.card_eq_pow_finrank (K := F)]; congr 1; omega

/-- **Penalty for reusing one coefficient vector across sites.** Over a finite field
with $q$ elements take a finite-dimensional coefficient space of dimension $n$ and $m$
nonzero linear readouts. The number of shared blind vectors is $q^{n-r}$ for joint rank
$r$, or one fewer if zero is disallowed. With fresh uniform vectors per site the miss
probability is $q^{-m}$, instead of $q^{-r}$ for a shared uniform vector including zero.
The miss rates coincide exactly when the joint map is surjective. Sites with identically
zero readouts should be omitted when interpreting $m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §3.5.2, Construction 3.23, pp. 64–65. Vadhan treats
random evaluation and finite-field linear hash functions. The shared-versus-fresh batching law
and its rank criterion are proved here. -/
theorem rates {F I J : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (T : (I → F) →ₗ[F] (J → F)) (active : ∀ j, ∃ x, T x j ≠ 0) :
    let q := Fintype.card F; let n := Fintype.card I; let m := Fintype.card J
    let r := finrank F (LinearMap.range T); let bad := (blind T).card
    let fresh := #{f : J → (I → F) | ∀ j,T (f j) j=0}
    bad=q^(n-r) ∧ ((blind T).erase 0).card=bad-1 ∧ bad*q^r=q^n ∧ fresh*q^m=(q^n)^m ∧
      (bad*q^m=q^n ↔ Function.Surjective T) := by
  classical
  intro q n m r bad fresh
  have k : bad=q^(n-r) := by simpa [bad,q,n,r,finrank_pi] using count T
  have le : r≤n := by simpa [r,n,finrank_pi] using T.finrank_range_le
  have row (j : J) : (univ.filter (fun x : I → F ↦ T x j=0)).card*q=q^n := by
    let L := (LinearMap.proj j : (J → F) →ₗ[F] F).comp T
    obtain ⟨x,hx⟩ := active j; have onto : Function.Surjective L := by
      intro b; refine ⟨(b/(T x j)) • x,?_⟩; rw [map_smul]
      change (b/T x j)*T x j=b; exact div_mul_cancel₀ _ hx
    have rank : finrank F (LinearMap.range L)=1 := by rw [LinearMap.range_eq_top.mpr onto]; simp
    have nz : 1≤n := by simpa [rank,n,finrank_pi] using L.finrank_range_le
    change (blind L).card*q=q^n; rw [count,finrank_pi,rank]; change q^(n-1)*q=q^n
    rw [← pow_succ]; congr 1; omega
  have denom : bad*q^r=q^n := by rw [k,← pow_add,Nat.sub_add_cancel le]
  have hits : fresh=∏ j,(univ.filter (fun x : I → F ↦ T x j=0)).card := by
    dsimp only [fresh]; rw [card_filter]
    let w := fun (j : J) (x : I → F) ↦ if T x j=0 then 1 else 0
    have pt (f : J → (I → F)) : (if ∀ j,T (f j) j=0 then 1 else 0)=∏ j,w j (f j) := by
      split_ifs with h
      · symm; apply prod_eq_one; intro j _; exact ite_eq_left (h j)
      · obtain ⟨j,ne⟩ := not_forall.mp h; symm; exact prod_eq_zero (mem_univ j) (ite_eq_right ne)
    simp_rw [pt]; rw [← Fintype.prod_sum w]; simp only [card_filter,w]
  refine ⟨k,card_erase_of_mem (by simp [blind]),denom,?_,?_⟩
  · rw [hits]; have eq := prod_congr (s₁ := (univ : Finset J)) rfl (fun j _ ↦ row j)
    simpa only [prod_mul_distrib,prod_const,card_univ] using eq
  · have bp : 0<bad := by rw [k]; exact pow_pos Fintype.card_pos _
    have eq : bad*q^m=q^n ↔ m=r := by
      rw [← denom]; constructor
      · intro h; have pw := Nat.eq_of_mul_eq_mul_left bp h
        exact (Nat.pow_right_injective (show 2≤q from Fintype.one_lt_card)) pw
      · intro h; rw [h]
    rw [eq,← LinearMap.range_eq_top]; change _ ↔ LinearMap.range T=⊤
    constructor
    · intro h; apply Submodule.eq_top_of_finrank_eq; simpa [finrank_pi,m,r] using h.symm
    · intro h; dsimp [r,m]; rw [h]; simp

end MathlibExt.Combinatorics.SharedCoefficientAuditRank
