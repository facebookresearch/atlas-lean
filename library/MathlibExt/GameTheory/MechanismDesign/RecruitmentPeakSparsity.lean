/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

/-! # Number and size of temporary recruitment payments -/

@[expose] public section
namespace MathlibExt.GameTheory.RecruitmentPeakSparsity
open Finset

/-- **Minimum grant at one invitation.** Thresholds run from one through population
size, so the recruit with zero-based rank $r$ needs $r+1$ already enrolled users to
join without help. At position $i$ there are $i$ prior adopters. A temporary integer
grant fills any positive shortfall, measured in the same units. No ongoing payment
is needed after enrollment. The invitation order must enroll every user exactly once.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The ordered invitations and temporary grants are specified here. -/
def payment (i r : ℕ) := r + 1 - i

/-- **Tight total recruitment cost and the number of paid users.**
Take $k$ nonempty blocks of $m+1$ users, with $k≥1$ and any $m≥0$, numbered in block
order. Any invitation permutation costs at least the population size. With a cap of
$m+1$ on each individual grant, at least $k$ users must receive money. Both bounds
can hold with equality in one campaign. The identity campaign also has least total cost and
pays one unit to every user. The support sizes differ only for $m>0$; when $m=0$ the campaigns
may coincide. The grant is the positive part of the recruit's threshold less the previous
enrollment count; thresholds are not assumed equal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
between available actions. The sharp joint bounds on recruitment are derived here. -/
theorem campaigns (k m : ℕ) (live : 0 < k) :
    let pos := fun (p : Fin k × Fin (m + 1)) => p.1.val * (m + 1) + p.2.val
    let pay := fun (e : Equiv.Perm (Fin k × Fin (m + 1))) p => payment (pos p) (pos (e p))
    (∀ e, k * (m + 1)≤∑ p, pay e p) ∧
      (∀ e, (∀ p, pay e p≤m + 1) → k≤(univ.filter (fun p => 0<pay e p)).card) ∧
      (∃ e, (∀ p, pay e p≤m + 1) ∧ (∑ p, pay e p)=k * (m + 1) ∧
        (univ.filter (fun p => 0<pay e p)).card=k ∧ ∃ p, pay e p=m + 1) ∧
      ∃ e,∀ p, pay e p=1 := by
  classical
  intro pos pay
  have lower (e : Equiv.Perm (Fin k × Fin (m + 1))) : k * (m + 1)≤∑ p, pay e p := by
    have v := sum_le_sum (s := univ) (fun p _ => show pos (e p) + 1≤pay e p + pos p by
      dsimp [pay, payment]; omega)
    rw [sum_add_distrib (f := fun p => pos (e p)) (g := fun _ => 1),
      sum_add_distrib (f := pay e) (g := pos), Equiv.sum_comp e pos] at v
    suffices z : k * (m + 1) + (∑ i, pos i)≤(∑ i, pay e i) + (∑ i, pos i) from
      Nat.le_of_add_le_add_right z
    simpa [add_comm] using v
  refine ⟨lower, ?_, ?_, Equiv.refl _, ?_⟩
  · intro e cap; let S := univ.filter (fun p => 0<pay e p)
    have z : (∑ p ∈ S, pay e p)=∑ p, pay e p := by
      apply sum_subset (subset_univ _); intro p _ out; by_contra nz; apply out
      simpa [S] using Nat.pos_of_ne_zero nz
    have ub := sum_le_sum (s := S) (fun p _ => cap p); rw [z] at ub
    simp only [sum_const, nsmul_eq_mul] at ub
    exact Nat.le_of_mul_le_mul_right ((lower e).trans ub) (by omega)
  · let rot : Equiv.Perm (Fin (m + 1)) := Equiv.subRight (1:Fin (m + 1))
    let e := (Equiv.refl (Fin k)).prodCongr rot
    have f p : pay e p=if p.2=0 then m + 1 else 0 := by
      rcases p with ⟨i, j⟩
      change payment (i.val * (m + 1) + j.val) (i.val * (m + 1) + (j - 1).val)=_
      by_cases h : j=0
      · subst j; simp [payment]; omega
      · rw [ite_eq_right h]; dsimp [payment]; have hj : 0<j.val := by
          exact Nat.pos_of_ne_zero (fun z => h (Fin.ext z))
        have q : (j - 1).val=j.val - 1 := by simp [Fin.coe_sub_one, h]
        rw [q]; omega
    have sumF : (∑ p, pay e p)=k * (m + 1) := by
      simp_rw [f]; rw [Fintype.sum_prod_type]; simp
    have count : (univ.filter (fun p => 0<pay e p)).card=k := by
      rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      have z (i : Fin k) (j : Fin (m + 1)) : (0<pay e (i, j)) ↔ j=0 := by
        rw [f]; change (0<(if j=0 then m + 1 else 0)) ↔ j=0
        by_cases q : j=0 <;> simp [q]
      simp [z]
    refine ⟨e, ?_, sumF, count, ((⟨0, live⟩ : Fin k), 0), ?_⟩
    · intro p; rw [f]; split_ifs <;> omega
    · rw [f]; simp
  · intro p; simp [pay, payment]

end MathlibExt.GameTheory.RecruitmentPeakSparsity
