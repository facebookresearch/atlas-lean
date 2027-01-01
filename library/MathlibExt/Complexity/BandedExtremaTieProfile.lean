/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Tie masses for bounded-span endpoints obey coupled sliding-window budgets.**
Specify the two marginal histograms of an ordered integer endpoint pair and an upper
bound on their separation. A proposed complete tie profile is feasible precisely when
it fits both marginals and the two cumulative inequalities below hold after subtracting
it. The forward inequality across a span window limits the *sum* of hidden ties in
that window; meeting each site's own capacity separately does not suffice.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes probability on finite spaces. The
tie-mass completion criterion with an order and span cap is proved here. -/
theorem banded_extrema_tie_profile (n h : ℕ) (p q d : Fin n → ℝ)
    (units : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1) :
    let F := fun (v : Fin n → ℝ) (k : ℕ) => ∑ i,if i.val<k then v i else 0
    let U := F (p-d); let V := F (q-d)
    (∃ w : Fin n → Fin n → ℝ,(∀ i j,0≤w i j) ∧ (∀ i,(∑ j,w i j)=p i) ∧
      (∀ j,(∑ i,w i j)=q j) ∧ (∀ i,w i i=d i) ∧
      ∀ i j,w i j≠0 → i≤j ∧ j.val ≤ i.val+h) ↔
        (∀ i,0≤d i ∧ d i≤min (p i) (q i)) ∧
          (∀ j : Fin n,V (j.val+1)≤U j.val) ∧ (∀ i : Fin n,U (i.val+1)≤V (i.val+h+1)) := by
  classical
  intro F U V
  have step v (i : Fin n) : F v (i.val+1)=F v i.val+v i := by
    have split (j : Fin n) : (if (j:Fin n).val < i.val+1 then v j else 0)=
        (if j.val < i.val then v j else 0)+(if j=i then v j else 0) := by
      by_cases eq : i=j
      · subst j; simp
      have ne : i.val≠j.val := fun e => eq (Fin.ext e)
      rw [ite_eq_right (Ne.symm eq),add_zero]; by_cases lt : j.val < i.val
      · simp [lt,show j.val < i.val+1 by omega]
      · simp [lt,show ¬j.val < i.val+1 by omega]
    dsimp only [F]; simp_rw [split]; rw [sum_add_distrib]; simp
  have mono v (nn : ∀ i,0≤v i) : Monotone (F v) := by
    intro k l le; apply sum_le_sum; intro i _; split_ifs <;> first | exact nn _ | rfl | omega
  have all v : F v n=∑ i,v i := by simp [F]
  have start v : F v 0=0 := by simp [F]
  have total : U n=V n := by
    dsimp only [U,V]; rw [all,all]; simp only [Pi.sub_apply,sum_sub_distrib,units.1,units.2]
  constructor
  · rintro ⟨w,nn,row,col,tie,band⟩
    let z := fun i j => if i=j then 0 else w i j
    have add i j : w i j=z i j+(if i=j then d i else 0) := by
      dsimp only [z]; split_ifs with eq
      · subst j; simp [tie]
      · ring
    have rr i : ∑ j,z i j=p i-d i := by
      have e := row i; simp_rw [add i] at e; simp [sum_add_distrib] at e
      linarith only [e]
    have cc j : ∑ i,z i j=q j-d j := by
      have e := col j; simp_rw [fun i => add i j] at e; simp [sum_add_distrib] at e
      linarith only [e]
    have support i j (nz : z i j≠0) : i<j ∧ j.val ≤ i.val+h := by
      have eq : i≠j := by rintro rfl; simp [z] at nz
      rw [show z i j=w i j by simp [z,eq]] at nz
      have l := band i j nz; exact ⟨lt_of_le_of_ne l.1 eq,l.2⟩
    have expand (a : ℕ) (v : Fin n → Fin n → ℝ) :
        (∑ i,if i.val<a then (∑ j,v i j) else 0)=∑ i,∑ j,if i.val<a then v i j else 0 := by
      apply sum_congr rfl; intro i _; by_cases l : i.val<a <;> simp [l]
    have zz i j : 0≤z i j := by dsimp only [z]; split_ifs <;> first | exact nn .. | rfl
    have cut (a b : ℕ) (cond : ∀ i j,z i j≠0 → (i:Fin n).val<a → (j:Fin n).val<b) : U a≤V b := by
      dsimp only [U,V,F,Pi.sub_apply]; simp_rw [←rr,←cc]; rw [expand,expand,sum_comm]
      apply sum_le_sum; intro j _; apply sum_le_sum; intro i _
      by_cases zero : z i j=0
      · simp [zero]
      · have inc := cond i j zero; split_ifs <;> first | rfl | exact zz _ _ | grind
    have cut' (a b : ℕ) (cond : ∀ i j,z i j≠0 → (j:Fin n).val<a → (i:Fin n).val<b) : V a≤U b := by
      dsimp only [U,V,F,Pi.sub_apply]; simp_rw [←rr,←cc]; rw [expand,expand,sum_comm]
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      by_cases zero : z i j=0
      · simp [zero]
      · have inc := cond i j zero; split_ifs <;> first | rfl | exact zz _ _ | grind
    refine ⟨?_,?_,?_⟩
    · intro i; rw [←tie]; refine ⟨nn ..,le_min ?_ ?_⟩
      · exact (single_le_sum (fun j _ => nn i j) (mem_univ i)).trans_eq (row i)
      · exact (single_le_sum (fun j _ => nn j i) (mem_univ i)).trans_eq (col i)
    · intro k; apply cut'; intro i j nz small; have l : i.val<j.val := (support _ _ nz).1; omega
    · intro k; apply cut; intro i j nz small; have l := (support _ _ nz).2; omega
  · rintro ⟨cap,lo,hi⟩
    have mu : Monotone U := mono _ fun i => sub_nonneg.mpr ((cap i).2.trans (min_le_left ..))
    have mv : Monotone V := mono _ fun i => sub_nonneg.mpr ((cap i).2.trans (min_le_right ..))
    let H := fun i j => min (U i) (V j)
    let z := fun (i j : Fin n) =>
      (H (i.val+1) (j.val+1)-H i.val (j.val+1))-(H (i.val+1) j.val-H i.val j.val)
    have telescope (f : ℕ → ℝ) (k : ℕ) : (∑ i : Fin k,(f (i.val+1)-f i.val))=f k-f 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simpa using
          (show (∑ i : Fin k,(f (i.val+1)-f i.val))+(f (k+1)-f k)=_ by rw [ih]; ring)
    have interval (x X y Y : ℝ) (l : x≤X) (r : y≤Y) :
        0≤(min X Y-min x Y)-(min X y-min x y) := by
      simp only [min_def]; split_ifs <;> linarith
    have zn (i j : Fin n) : 0≤z i j := by
      exact interval _ _ _ _ (mu (Nat.le_succ i.val)) (mv (Nat.le_succ j.val))
    have outside (i j : Fin n) (bad : j ≤ i ∨ i.val+h<j.val) : z i j=0 := by
      dsimp only [z,H]; have a := mu (Nat.le_succ i.val); have b := mv (Nat.le_succ j.val)
      rcases bad with l|r
      · have v := (lo j).trans (mu (show j.val ≤ i.val from l))
        rw [min_eq_right (v.trans a),min_eq_right v,min_eq_right (b.trans (v.trans a)),
          min_eq_right (b.trans v)]; ring
      · have v := (hi i).trans (mv (show i.val+h+1 ≤ j.val from r))
        rw [min_eq_left (v.trans b),min_eq_left (a.trans (v.trans b)),min_eq_left v,
          min_eq_left (a.trans v)]; ring
    have Hn k (bound : k≤n) : H k n=U k ∧ H n k=V k ∧ H k 0=0 ∧ H 0 k=0 := by
      dsimp only [H]; have a := mu bound; have b := mv bound
      have c := mu (Nat.zero_le k); have d := mv (Nat.zero_le k)
      change U 0≤U k at c; change V 0≤V k at d
      have u0 : U 0=0 := start _; have v0 : V 0=0 := start _
      rw [u0] at c; rw [v0] at d; rw [v0,u0]
      exact ⟨min_eq_left (a.trans_eq total),min_eq_right (b.trans_eq total.symm),
        min_eq_right c,min_eq_left d⟩
    let w := fun i j => z i j+(if i=j then d i else 0)
    refine ⟨w,fun i j => add_nonneg (zn i j) (by
      split_ifs <;> first | exact (cap i).1 | rfl),?_,?_,?_,?_⟩
    · intro i; dsimp only [w]; rw [sum_add_distrib]; simp only [sum_ite_eq,mem_univ,ite_true]
      have r := telescope (fun j => H (i.val+1) j-H i.val j) n
      change (∑ j,z i j)=_ at r; rw [r]
      rw [(Hn _ i.isLt).1,(Hn _ i.isLt.le).1,(Hn _ i.isLt).2.2.1,(Hn _ i.isLt.le).2.2.1,
        show U (i.val+1)=U i.val+(p i-d i) from step _ i]; ring
    · intro j; dsimp only [w]; rw [sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true]
      have id (i : Fin n) : z i j=
          (H (i.val+1) (j.val+1)-H (i.val+1) j.val)-(H i.val (j.val+1)-H i.val j.val) := by
        dsimp only [z]; ring
      simp_rw [id]; rw [telescope (fun k => H k (j.val+1)-H k j.val) n]
      rw [(Hn _ j.isLt).2.1,(Hn _ j.isLt.le).2.1,(Hn _ j.isLt).2.2.2,(Hn _ j.isLt.le).2.2.2,
        show V (j.val+1)=V j.val+(q j-d j) from step _ j]; ring
    · intro i; simp [w,outside i i (Or.inl le_rfl)]
    · intro i j nz; by_contra! bad
      have eq : i≠j := by rintro rfl; simp at bad
      have zero := outside i j (by omega); simp [w,zero,eq] at nz

end MathlibExt.Probability
