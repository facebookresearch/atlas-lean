/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LocalTestWanted

open Finset
open scoped BigOperators

private lemma copy_pair {q M : ℕ} [NeZero M] (i j : Fin q) (ne : i ≠ j) :
    (𝔼 c : Fin q → Fin M, if c i = c j then (1:ℝ) else 0) = 1/M := by
  classical
  let e := Equiv.piSplitAt i (fun _ : Fin q => Fin M)
  have pair := Fintype.expect_equiv e (fun c => if c i = c j then (1:ℝ) else 0)
    (fun p => if p.1 = p.2 ⟨j,Ne.symm ne⟩ then (1:ℝ) else 0) (fun _ => rfl)
  rw [pair, ← univ_product_univ,expect_product,expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := {j : Fin q // j ≠ i} → Fin M) (1/(M:ℝ))]
  apply expect_congr rfl
  intro x _; rw [Fintype.expect_eq_sum_div_card]; simp

/-- **Deleting colliding copies of local probes.**
A nonadaptive verifier with arbitrary position and answer types makes $q$ queries using a
uniform seed from a finite nonempty set. Give each probe an independent uniform address
among $M>0$ copies of its original position; responses come from an arbitrary fixed table
on position-copy pairs. The probability $d$ of a duplicate position-copy pair is at most
$B/M$, where $B$ is the seed-average number of unordered pairs of probes asking the same
original position. If $d<1$, deleting colliding trials and renormalizing changes acceptance
by at most $d$. The estimate holds even when different copies store different answers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Remark 7.38 and Theorem 7.40, pp. 191–192, discuss repeated queries in the
Boolean predicate setting. Exercise 7.31, pp. 202–203, asks for a distinct-variable reduction.
The quantitative copy-collision and acceptance bounds for arbitrary answer types are proved
here. -/
theorem copied_query_collision {P Γ R : Type*} [DecidableEq P] [Fintype R] [Nonempty R]
    {q M : ℕ} [NeZero M] (T : LocalTest P Γ R (Fin q)) (ans : P × Fin M → Γ) :
    let sel := fun r (c : Fin q → Fin M) (i : Fin q) => (T.query (r,i),c i)
    let good := fun r c => Function.Injective (sel r c)
    let pass := fun r c => T.decision r (fun i => ans (sel r c i))
    let d := 𝔼 r, 𝔼 c, if good r c then (0:ℝ) else 1
    let a := 𝔼 r, 𝔼 c, if pass r c then (1:ℝ) else 0
    let kept := 𝔼 r, 𝔼 c, if good r c ∧ pass r c = true then (1:ℝ) else 0
    let B := 𝔼 r, ((univ.filter (fun p : Fin q × Fin q => p.1 < p.2 ∧
      T.query (r,p.1) = T.query (r,p.2))).card:ℝ)
    d ≤ B / M ∧ (d < 1 → |kept / (1-d) - a| ≤ d) := by
  classical
  intro sel good pass d a kept B
  let pairs (r : R) := univ.filter (fun p : Fin q × Fin q =>
    p.1 < p.2 ∧ T.query (r,p.1) = T.query (r,p.2))
  have point r c : (if good r c then (0:ℝ) else 1) ≤
      ∑ p ∈ pairs r, if c p.1 = c p.2 then 1 else 0 := by
    split
    · exact sum_nonneg fun _ _ => by split <;> norm_num
    · rename_i h; obtain ⟨i,j,eq,ne⟩ : ∃ i j, sel r c i = sel r c j ∧ i ≠ j := by
        by_contra! no; exact h (fun {i j} e => no i j e)
      have witness : ∃ p ∈ pairs r, c p.1 = c p.2 := by
        rcases lt_or_gt_of_ne ne with ord|ord
        · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ord,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩
        · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,ord,(congrArg Prod.fst eq).symm⟩,
            (congrArg Prod.snd eq).symm⟩
      obtain ⟨p,mem,hit⟩ := witness
      exact (show (1:ℝ) = (if c p.1=c p.2 then 1 else 0) by simp [hit]).trans_le
        (single_le_sum (f := fun t : Fin q × Fin q => if c t.1 = c t.2 then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) mem)
  have row r : (𝔼 c, if good r c then (0:ℝ) else 1) ≤ (pairs r).card / (M:ℝ) := by
    apply (expect_le_expect (s := univ) (fun c _ => point r c)).trans_eq
    rw [expect_sum_comm]; calc _ = ∑ _p ∈ pairs r, 1/(M:ℝ) := by
                                  apply sum_congr rfl; intro p hp
                                  exact copy_pair _ _ (mem_filter.mp hp).2.1.ne
                              _ = (pairs r).card / (M:ℝ) := by simp [div_eq_mul_inv]
  refine ⟨?_,?_⟩
  · dsimp only [d,B]; rw [div_eq_mul_inv,expect_mul]
    simpa only [div_eq_mul_inv,pairs] using expect_le_expect (s := univ) (fun r _ => row r)
  intro small
  let avg (F : R → (Fin q → Fin M) → ℝ) := 𝔼 r, 𝔼 c, F r c
  have mono {F G : R → (Fin q → Fin M) → ℝ} (le : ∀ r c, F r c ≤ G r c) : avg F ≤ avg G :=
    expect_le_expect fun r _ => expect_le_expect fun c _ => le r c
  let hit r c : ℝ := if good r c ∧ pass r c = true then 1 else 0
  let bad r c : ℝ := if good r c then 0 else 1
  let val r c : ℝ := if pass r c then 1 else 0
  have hd : 0 ≤ d := expect_nonneg fun r _ => expect_nonneg fun c _ => by split <;> norm_num
  have hk : 0 ≤ kept := expect_nonneg fun r _ => expect_nonneg fun c _ => by split <;> norm_num
  have m₁ := mono (F := hit) (G := fun r c => 1-bad r c) (by
    intro r c; by_cases g : good r c <;> cases e : pass r c <;> norm_num [hit,bad,g,e])
  have m₂ := mono (F := hit) (G := val) (by intro r c; dsimp [hit,val]; split_ifs <;> simp_all)
  have m₃ := mono (F := val) (G := fun r c => hit r c + bad r c) (by
    intro r c; dsimp [val,hit,bad]; split_ifs <;> simp_all)
  simp only [avg,expect_sub_distrib,Fintype.expect_const,expect_add_distrib] at m₁ m₂ m₃
  change kept ≤ 1-d at m₁; change kept ≤ a at m₂; change a ≤ kept+d at m₃
  have den : 0 < 1-d := sub_pos.mpr small
  have rate : kept = (kept/(1-d))*(1-d) := (div_mul_cancel₀ _ den.ne').symm
  have p0 : 0 ≤ kept/(1-d) := div_nonneg hk den.le
  have p1 : kept/(1-d) ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hd p0,mul_nonneg hd (sub_nonneg.mpr p1)]

end LocalTestWanted
