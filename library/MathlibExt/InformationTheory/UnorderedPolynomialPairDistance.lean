/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Unordered pairs of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity tests, pp. 13–14; §5.1.3, Reed–Solomon evaluation, pp. 139–140. Vadhan
bounds evaluation agreement by counting roots. The two-message channel with independent local
reorderings and a global swap ambiguity is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnorderedPolynomialPairDistance
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Unlabelled evaluation token.** Record the sum and product of the two symbols.
These data do not choose a local ordering and distinguish a repeated symbol pair from every
different multiset, also in characteristic two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity tests, pp. 13–14; §5.1.3, Reed–Solomon evaluation, pp. 139–140. Vadhan
encodes a polynomial by evaluation. This channel exposes symmetric data from two evaluations per
site. -/
def token (p q : F[X]) (x : F) : F × F := (p.eval x+q.eval x,p.eval x*q.eval x)

private theorem pair_eq {R : Type*} [CommRing R] [IsDomain R] (a b c d : R) :
    a+b=c+d ∧ a*b=c*d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · rintro ⟨s,m⟩; have z : (a-c)*(a-d)=0 := by linear_combination a*s-m
    rcases mul_eq_zero.mp z with z|z
    · exact Or.inl ⟨sub_eq_zero.mp z,by linear_combination s-z⟩
    · exact Or.inr ⟨sub_eq_zero.mp z,by linear_combination s-z⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [add_comm,mul_comm]

/-- **Agreement bound with a global swap exception.** With all four degrees bounded
by $d$, different sum polynomials permit at most $d$ matching tokens. If the sums are equal,
at most $2d$ sites agree unless the message pairs differ only by a global reordering. Thus
a common corrupted report on more sites than the applicable bound plus the two error budgets
forces a global match. The estimates include sites at which the two symbols coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity tests, pp. 13–14; §5.1.3, Reed–Solomon evaluation, pp. 139–140. Vadhan
derives evaluation-code distances from a root bound. The sum/product criterion and the split
thresholds for unordered pairs are proved here. -/
theorem distance (p q r s : F[X]) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hr : r.natDegree ≤ d) (hs : s.natDegree ≤ d) (S : Finset F) :
    let A := S.filter (fun i ↦ token p q i=token r s i)
    let same := (p=r ∧ q=s) ∨ (p=s ∧ q=r); let cap := if p+q=r+s then 2*d else d
    (∀ i,token p q i=token r s i ↔ (p.eval i=r.eval i ∧ q.eval i=s.eval i) ∨
        (p.eval i=s.eval i ∧ q.eval i=r.eval i)) ∧
      (same → ∀ i,token p q i=token r s i) ∧ (¬same → A.card≤cap) ∧
      ∀ (y : F → F × F) (e f : ℕ),(S.filter (fun i ↦ token p q i≠y i)).card≤e →
        (S.filter (fun i ↦ token r s i≠y i)).card≤f → cap+e+f<S.card → same := by
  classical
  intro A same cap
  have localEq i : token p q i=token r s i ↔ _ :=
    Prod.ext_iff.trans (pair_eq (p.eval i) (q.eval i) (r.eval i) (s.eval i))
  have bound (ne : ¬same) : A.card≤cap := by
    have roots (u v : F[X]) (uv : u≠v) (eq : ∀ i ∈ A,u.eval i=v.eval i) :
        A.card≤max u.natDegree v.natDegree := by
      apply (card_le_degree_of_subset_roots (p := u-v) (Z := A) ?_).trans (natDegree_sub_le ..)
      intro i hi; apply (mem_roots (sub_ne_zero.mpr uv)).mpr; change (u-v).eval i=0
      rw [eval_sub,eq i hi,sub_self]
    by_cases h : p+q=r+s
    · have prod : p*q≠r*s := fun m ↦ ne ((pair_eq ..).mp ⟨h,m⟩)
      have b := roots _ _ prod fun i hi ↦ by
        simpa [token] using congrArg Prod.snd (mem_filter.mp hi).2
      rw [show cap=2*d by simp [cap,h]]; have a := natDegree_mul_le (p := p) (q := q)
      have c := natDegree_mul_le (p := r) (q := s); omega
    · have b := roots _ _ h fun i hi ↦ by
        simpa [token] using congrArg Prod.fst (mem_filter.mp hi).2
      rw [show cap=d by simp [cap,h]]; have a := natDegree_add_le p q
      have c := natDegree_add_le r s; omega
  refine ⟨localEq,?_,bound,?_⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) i <;> simp [token,add_comm,mul_comm]
  · intro y e f eu ev big; by_contra ne
    let E := S.filter (fun i ↦ token p q i≠y i); let G := S.filter (fun i ↦ token r s i≠y i)
    have cover : S ⊆ A ∪ (E ∪ G) := by intro i hi; simp [A,E,G,hi]; grind
    have t := (card_le_card cover).trans (card_union_le ..); have t' := card_union_le E G
    change E.card≤e at eu; change G.card≤f at ev; have b := bound ne; omega

end MathlibExt.InformationTheory.UnorderedPolynomialPairDistance
