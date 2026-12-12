/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# Anonymous columns of evaluation codewords

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan describes Reed–Solomon
encoding and separates distinct messages using polynomial roots. The unlabeled multiset
observations and their identification bound are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AnonymousPolynomialEvaluationFibers
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- **An anonymous evaluation column.** At a field point evaluate every polynomial
in a finite multiset. The observer learns the output multiset but not which polynomial
produced any particular entry. Repeated evaluations and repeated messages retain multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan defines a polynomial
evaluation code. This observation model removes the row labels independently at every column. -/
noncomputable def column (L : Multiset F[X]) (x : F) := L.map (fun p ↦ p.eval x)

omit [DecidableEq F] in
private theorem identify (A B : Multiset F[X]) (S : Finset F) (d : ℕ)
    (da : ∀ p ∈ A, p.natDegree ≤ d) (db : ∀ p ∈ B, p.natDegree ≤ d)
    (size : B.card * d < S.card) (agree : ∀ x ∈ S, column A x = column B x) : A=B := by
  classical
  have non : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := non
  have len : A.card=B.card := by simpa [column] using congrArg Multiset.card (agree x hx)
  induction A using Multiset.induction_on generalizing B with
  | empty => symm; simpa using len.symm
  | @cons p L ih =>
    have matchP : p ∈ B := by
      by_contra no
      let roots := fun g : F[X] ↦ (p-g).roots.toFinset
      have cover : S ⊆ B.toFinset.biUnion roots := by
        intro y hy; have happens : p.eval y ∈ column B y := by rw [← agree y hy]; simp [column]
        obtain ⟨g,hg,val⟩ := Multiset.mem_map.mp happens
        exact mem_biUnion.mpr ⟨g,by simpa using hg,by
          have ne : p≠g := fun e ↦ no (e.symm ▸ hg)
          dsimp [roots]; rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr ne)]
          simp [Polynomial.IsRoot,val]⟩
      have bd g (hg : g ∈ B.toFinset) : (roots g).card≤d := by
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          ((Polynomial.natDegree_sub_le ..).trans
            (max_le (da _ (by simp)) (db _ (by simpa using hg)))))
      have bound := ((card_le_card cover).trans (card_biUnion_le ..)).trans (sum_le_sum bd)
      simp only [sum_const,smul_eq_mul] at bound
      exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right d (Multiset.toFinset_card_le B)))) size
    let R := B.erase p; have join : p ::ₘ R = B := Multiset.cons_erase matchP
    have small : R.card*d<S.card := by rw [← join,Multiset.card_cons] at size; nlinarith
    have rest : L=R := ih R (fun q hq ↦ da q (by simp [hq]))
      (fun q hq ↦ db q (by rw [← join]; simp [hq])) small
      (fun y hy ↦ by have eq := agree y hy; rw [← join] at eq; simpa [column] using eq)
      (by rw [← join,Multiset.card_cons,Multiset.card_cons] at len; omega)
    rw [rest,join]

/-- **Unique unordered polynomial messages despite bad columns.** At distinct field
sites, two multisets of messages of degree at most $d$, the second containing at most $m$
polynomials, may both give the same anonymous received table up to $e$ erroneous columns
apiece. If the number of sites exceeds $md+2e$, the message multisets must coincide.
With no corruption it suffices that the number of common column reports exceed $md$.
The assertion concerns uniqueness, not an efficient reconstruction algorithm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses the univariate root
bound for Reed–Solomon distance. The anonymous-column identification and common corrupted-report
bounds are proved here. -/
theorem decode (A B : Multiset F[X]) (S : Finset F) (m d : ℕ)
    (cb : B.card ≤ m) (da : ∀ p ∈ A, p.natDegree ≤ d) (db : ∀ p ∈ B, p.natDegree ≤ d) :
    (m*d < (S.filter (fun x ↦ column A x=column B x)).card → A=B) ∧
      ∀ (r : F → Multiset F) (e : ℕ), (S.filter (fun x ↦ column A x≠r x)).card≤e →
        (S.filter (fun x ↦ column B x≠r x)).card≤e → m*d+2*e<S.card → A=B := by
  classical
  let G := S.filter (fun x ↦ column A x=column B x)
  have first (big : m*d<G.card) := identify A B G d da db
    ((Nat.mul_le_mul_right d cb).trans_lt big) (fun x hx ↦ (mem_filter.mp hx).2)
  refine ⟨first,?_⟩; intro r e ra rb room; apply first
  let U := S.filter (fun x ↦ column A x≠r x); let V := S.filter (fun x ↦ column B x≠r x)
  have cover : S ⊆ G ∪ (U ∪ V) := by intro x hx; simp [G,U,V,hx]; grind
  have bound := (card_le_card cover).trans (card_union_le ..); have uv := card_union_le U V
  change U.card≤e at ra; change V.card≤e at rb; omega

end MathlibExt.InformationTheory.AnonymousPolynomialEvaluationFibers
