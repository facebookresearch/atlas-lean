/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic

/-!
# Polynomial observations on pairs of sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial root counting, p. 14; §5.1, evaluation codes, pp. 139–140. Vadhan bounds
polynomial zero counts and encodes by site values. The secant readout and sharp equality criterion
are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SecantAgreementFiberCensus
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Secant readout of a message polynomial.** At distinct sites $x,y$ report
the change in value divided by the change in site. Adding a constant message offset does
not alter this readout. Equal-site pairs are not used in the census.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial root counting, p. 14; §5.1, evaluation codes, pp. 139–140. Vadhan encodes a
polynomial by its values. This two-site readout is defined here. -/
noncomputable abbrev slope (p : F[X]) (x y : F) := _root_.slope p.eval y x

/-- **Ordered secant agreement census.** Let the difference of two messages have
positive degree $d$. Among $n$ sites at most $n(d-1)$ ordered distinct pairs give the same
slope. Equality holds precisely when each site belongs to a difference-value fiber of size
$d$. If the total pair count exceeds this bound plus the two substitution budgets, no report
can fit both messages. Constant offsets cannot be distinguished by these probes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial root counting, p. 14; §5.1, evaluation codes, pp. 139–140. Vadhan uses
polynomial root bounds for evaluation words. The agreeing-pair count, equality case and
two-budget consequence concern secants and are proved here. -/
theorem census (S : Finset F) (p q : F[X]) (hd : 0 < (p - q).natDegree) :
    let G := fun x ↦ S.filter (fun y ↦ y≠x ∧ slope p x y=slope q x y)
    let K := fun x ↦ (S.filter (fun y ↦ (p-q).eval y=(p-q).eval x)).card
    let d := (p-q).natDegree
    (∀ x∈S,(G x).card+1=K x) ∧ (∑ x ∈ S,(G x).card) ≤ S.card*(d-1) ∧
      ((∑ x ∈ S,(G x).card)=S.card*(d-1) ↔ ∀ x∈S,K x=d) ∧
      ∀ r : F → F → F, S.card*(S.card-1) ≤ S.card*(d-1)+
        (∑ x ∈ S,(S.filter (fun y ↦ y≠x ∧ slope p x y≠r x y)).card)+
        (∑ x ∈ S,(S.filter (fun y ↦ y≠x ∧ slope q x y≠r x y)).card) := by
  classical
  intro G K d
  have equal (x y : F) (ne : y≠x) : slope p x y=slope q x y ↔ (p-q).eval y=(p-q).eval x := by
    simp only [slope, slope_def_field]
    rw [div_left_inj₀ (sub_ne_zero.mpr ne.symm),eval_sub,eval_sub]; constructor <;>
      intro h <;> linear_combination -h
  have count x (hx : x∈S) : (G x).card+1=K x := by
    let V := S.filter (fun y ↦ (p-q).eval y=(p-q).eval x)
    have eq : G x=V.erase x := by
      ext y; simp only [G,V,mem_filter,mem_erase]; by_cases e : y=x
      · subst y; simp
      · simp [e,equal _ _ e]
    rw [eq,card_erase_add_one]; exact mem_filter.mpr ⟨hx,rfl⟩
  have cap x : K x ≤ d := by
    let A := p-q-C ((p-q).eval x)
    have nz : A≠0 := by
      intro eq; change p-q-C _=0 at eq; have h := sub_eq_zero.mp eq; rw [h] at hd; simp at hd
    have roots : (S.filter (fun y ↦ (p-q).eval y=(p-q).eval x)).val ⊆ A.roots := by
      intro y hy; exact (mem_roots nz).mpr (by simp [IsRoot,A,(mem_filter.mp hy).2])
    exact (card_le_degree_of_subset_roots roots).trans ((natDegree_sub_le _ _).trans (by simp [d]))
  have bound x (hx : x∈S) : (G x).card ≤ d-1 := by have a := count x hx; have c := cap x; omega
  have tot : (∑ x ∈ S,(G x).card) ≤ S.card*(d-1) := by simpa using sum_le_sum bound
  refine ⟨count,tot,⟨?_,?_⟩,?_⟩
  · intro e x hx; have same := (sum_eq_sum_iff_of_le bound).mp
        (show (∑ i ∈ S,(G i).card)=∑ _i ∈ S,(d-1) by simpa using e)
    have h := count x hx; have k := same x hx; omega
  · intro e; have sz x (hx : x∈S) : (G x).card=d-1 := by
      have a := count x hx; have b := e x hx; omega
    rw [sum_congr rfl sz]; simp
  · intro r; have localB x (hx : x∈S) : S.card-1 ≤ (G x).card+
        (S.filter (fun y ↦ y≠x ∧ slope p x y≠r x y)).card+
        (S.filter (fun y ↦ y≠x ∧ slope q x y≠r x y)).card := by
      let U := S.filter (fun y ↦ y≠x ∧ slope p x y≠r x y)
      let V := S.filter (fun y ↦ y≠x ∧ slope q x y≠r x y)
      have sub : S.erase x ⊆ G x ∪ U ∪ V := by
        intro y hy; obtain ⟨ne,inc⟩ := mem_erase.mp hy
        by_cases a : slope p x y=r x y <;> by_cases b : slope q x y=r x y <;> simp_all [G,U,V]
      have lim := (card_le_card sub).trans (card_union_le ..)
      rw [card_erase_of_mem hx] at lim; exact lim.trans (Nat.add_le_add_right (card_union_le ..) _)
    have h := sum_le_sum localB; simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right tot _) _)

end MathlibExt.InformationTheory.SecantAgreementFiberCensus
