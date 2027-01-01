/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! # Burst erasures in binary reversal comparisons -/

@[expose] public section
namespace MirrorBurst
open Finset Polynomial

/-- **A binary word on positions zero through $n$ has coefficients in $\{-1,+1\}$ there.**
Its coefficient is zero elsewhere. Negating it represents complementing every bit.
The coefficient at $k$ of its square sums the signed agreements of the ordered
pairs of positions whose sum is $k$, including the midpoint when present.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed words. The signed comparison representation is local. Defined here. -/
def word (n : Nat) (p : Polynomial ℤ) := (∀ i≤n,p.coeff i=1 ∨ p.coeff i = -1) ∧
  ∀ i,n < i → p.coeff i=0

/-- **A burst hides a noncomplementary rival exactly when it covers an entire split interval.**
For a nontrivial word with last index $n$, erase the comparison readings with
indices from $l$ through $h$, inclusive. There is a second word matching every
retained reading other than the original and its complement exactly when the
erasure contains $r$ through $r+n-1$ for some cut $1≤r≤n$. The same criterion
holds for each reference word separately; when it fails no rival exists even
with repeated letters or a palindromic reference.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
words and positions. The diagonal burst criterion is local. Proved here. -/
theorem burst (n l h : Nat) (p : Polynomial ℤ) (hp : word n p) :
    (∃ q : Polynomial ℤ,word n q ∧ q≠p ∧ q≠ -p ∧
      ∀ i,i < l ∨ h < i → (q^2).coeff i=(p^2).coeff i) ↔
      ∃ r,0 < r ∧ r≤n ∧ l≤r ∧ r+n-1≤h := by
  classical
  constructor
  · rintro ⟨q,hq,ne,opp,same⟩
    let A := p+q; let B := p-q
    have nzA : A≠0 := fun e => opp (by dsimp [A] at e; linear_combination e)
    have nzB : B≠0 := sub_ne_zero.mpr ne.symm
    have prodEq : A*B=p^2-q^2 := by dsimp [A,B]; ring
    have non i (v : i≤n) : A.coeff i≠0 ∨ B.coeff i≠0 := by
      simp only [A,B,coeff_add,coeff_sub]; rcases hp.1 i v with e|e <;>
        rcases hq.1 i v with f|f <;> simp [e,f]
    have excl i (v : i≤n) : A.coeff i=0 ∨ B.coeff i=0 := by
      simp only [A,B,coeff_add,coeff_sub]; rcases hp.1 i v with e|e <;>
        rcases hq.1 i v with f|f <;> simp [e,f]
    have endpoint {k} (e : (A*B).coeff k≠0) : l≤k ∧ k≤h := by
      by_contra! m; apply e; rw [prodEq,coeff_sub]; apply sub_eq_zero.mpr
      exact (same _ (by omega)).symm
    have low := (endpoint (coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero nzA nzB))).1
    have top : (A*B).coeff (A*B).natDegree≠0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (mul_ne_zero nzA nzB)
    have hi := (endpoint top).2
    rw [natTrailingDegree_mul nzA nzB] at low; rw [natDegree_mul nzA nzB] at hi
    have finish (a b : Polynomial ℤ) (z : a.coeff 0≠0) (z' : b.coeff 0=0) (nb : b≠0)
        (active : ∀ i≤n,a.coeff i≠0 ∨ b.coeff i≠0) (bound : b.natDegree≤n)
        (lo : l≤a.natTrailingDegree+b.natTrailingDegree) (up : a.natDegree+b.natDegree≤h) :
        ∃ r,0 < r ∧ r≤n ∧ l≤r ∧ r+n-1≤h := by
      let r:=b.natTrailingDegree
      have zero := natTrailingDegree_le_of_ne_zero z
      have br := coeff_natTrailingDegree_ne_zero.mpr nb
      have pos : 0 < r := by
        by_contra! fail; have re : b.natTrailingDegree=0 := by omega
        exact br (re ▸ z')
      have rb := le_natDegree_of_ne_zero br; change r≤b.natDegree at rb
      have prev : a.coeff (r-1)≠0 := (active _ (by omega)).resolve_right (by
        exact not_not.mpr (coeff_eq_zero_of_lt_natTrailingDegree (by change r-1 < r; omega)))
      have le := le_natDegree_of_ne_zero prev; refine ⟨r,pos,by omega,by omega,?_⟩
      rcases active n le_rfl with e|e <;> have end' := le_natDegree_of_ne_zero e <;> omega
    have ad : A.natDegree≤n := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro i hi; simp [A,hp.2 _ hi,hq.2 _ hi])
    have bd : B.natDegree≤n := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro i hi; simp [B,hp.2 _ hi,hq.2 _ hi])
    rcases non 0 (by omega) with a|b
    · exact finish A B a ((excl 0 (by omega)).resolve_left a) nzB non bd low hi
    · exact finish B A b ((excl 0 (by omega)).resolve_right b) nzA (fun i v => (non _ v).symm) ad
        (by omega) (by omega)
  · rintro ⟨r,pr,rn,lo,hi⟩
    let F : Polynomial ℤ := ∑ i ∈ range r,monomial i (p.coeff i)
    let G := p-F; let q := F-G
    have front i : F.coeff i=(if i < r then p.coeff i else 0) := by
      simp [F,coeff_monomial,Finsupp.single_apply]
    have tail i : G.coeff i=(if i < r then 0 else p.coeff i) := by
      simp [G,front]; split_ifs <;> simp_all
    have qq i : q.coeff i=(if i < r then p.coeff i else -p.coeff i) := by
      simp [q,front,tail]; split_ifs <;> simp_all
    have nz i (bound : i≤n) : p.coeff i≠0 := by rcases hp.1 i bound with e|e <;> simp [e]
    refine ⟨q,⟨?_,?_⟩,?_,?_,?_⟩
    · intro i bound; rw [qq]; rcases hp.1 i bound with e|e <;> split_ifs <;> simp [e]
    · intro i out; rw [qq,hp.2 _ out]; simp
    · intro e; have z := qq r; rw [e,ite_eq_right (lt_irrefl r)] at z; exact nz r rn (by omega)
    · intro e; have z := qq 0; rw [e,coeff_neg,ite_eq_left pr] at z
      exact nz 0 (by omega) (by omega)
    · intro i out
      have none : (F*G).coeff i=0 := by
        rw [coeff_mul]; apply sum_eq_zero; rintro ⟨a,b⟩ m; have sum : a+b=i := by simpa using m
        rw [front,tail]; split_ifs <;> first
        | exact mul_zero _
        | exact zero_mul _
        | rw [hp.2 b (by omega)]; simp
      have eq : p^2-q^2=4*(F*G) := by dsimp [q,G]; ring
      have atI := congrArg (fun s : Polynomial ℤ => s.coeff i) eq
      simp only [coeff_sub] at atI
      rw [show (4:Polynomial ℤ)=C 4 by norm_num,coeff_C_mul,none,mul_zero] at atI
      exact (sub_eq_zero.mp atI).symm

end MirrorBurst
