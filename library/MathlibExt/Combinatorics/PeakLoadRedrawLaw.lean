/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# One-key redraws and peak bucket load

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan bounds static
collisions. This calculation conditions on an entire background table and concerns changes of its
maximum, not counts of empty buckets.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PeakLoadRedrawLaw
open Finset
variable {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]

/-- **Peak after inserting one key.** Start with specified nonnegative loads counting
only the other keys. Increment the selected bucket and take the maximum over all buckets.
In particular an empty background is allowed on a nonempty table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan analyzes static
address tables. Here the statistic is the largest load after addressing a distinguished key. -/
def peak (l : B → ℕ) (i : B) := univ.sup (fun j ↦ l j+if j=i then 1 else 0)

/-- **Distribution of the peak change under an independent key redraw.** On a finite
nonempty table hold the other keys fixed. Let $u,v$ be the old and new address masses on
all buckets attaining the background maximum. The peak increases with probability $(1-u)v$
and decreases with probability $u(1-v)$; it stays unchanged otherwise. Thus the signed
mean change is $v-u$ and the second raw moment is $u+v-2uv$. When both address laws agree,
the signed mean change is $0$, and the up and down masses are both $u(1-u)$. Independence of
the two draws is used; normalization alone suffices for the algebra, nonnegativity for the
probability reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. The source bounds static
key collisions. This one-key redraw calculation concerns a change of the maximum under
conditional background loads, not a fresh placement of every key. -/
theorem redraw (l : B → ℕ) (p q : B → ℝ) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    let M := univ.sup l; let top := fun i ↦ l i=M
    let u := ∑ i,if top i then p i else 0; let v := ∑ i,if top i then q i else 0
    let Δ := fun i j ↦ (peak l j:ℝ)-peak l i
    let prob := fun (a : ℝ) ↦ ∑ i,∑ j,if Δ i j=a then p i*q j else 0
    (∀ i,peak l i=M+if top i then 1 else 0) ∧ prob 1=(1-u)*v ∧ prob (-1)=u*(1-v) ∧
      prob 0=1-(1-u)*v-u*(1-v) ∧ (∑ i,∑ j,p i*q j*Δ i j)=v-u ∧
      (∑ i,∑ j,p i*q j*(Δ i j)^2)=u+v-2*u*v := by
  classical
  intro M top u v Δ prob
  have cap i : l i ≤ M := le_sup (mem_univ i)
  have att : ∃ i,l i=M := by
    obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty l; exact ⟨i,eq.symm⟩
  have pk i : peak l i=M+if top i then 1 else 0 := by
    have bound j : l j+(if j=i then 1 else 0) ≤ M+if top i then 1 else 0 := by
      have h := cap j
      by_cases e : j=i
      · subst j; dsimp only [top]; split_ifs <;> omega
      · rw [ite_eq_right e,Nat.add_zero]; split_ifs <;> omega
    apply le_antisymm (Finset.sup_le (fun j _ ↦ bound j))
    by_cases t : top i
    · have h := le_sup (s := univ) (f := fun j ↦ l j+if j=i then 1 else 0) (mem_univ i)
      simpa [top,t,show l i=M from t,peak] using h
    · obtain ⟨j,eq⟩ := att
      have h := le_sup (s := univ) (f := fun j ↦ l j+if j=i then 1 else 0) (mem_univ j)
      rw [ite_eq_right t,Nat.add_zero]; exact le_trans (by omega : M ≤ l j+(if j=i then 1 else 0)) h
  let flag := fun i ↦ if top i then (1:ℝ) else 0
  have delta i j : Δ i j=flag j-flag i := by
    dsimp only [Δ,flag]; rw [pk,pk]; split_ifs <;> push_cast <;> ring
  let W := fun (s : Bool) (t : Bool) ↦ ∑ i,∑ j,
    if decide (top i)=s ∧ decide (top j)=t then p i*q j else 0
  have rect s t : W s t=(if s then u else 1-u)*(if t then v else 1-v) := by
    have neg (a : B → ℝ) (na : ∑ i,a i=1) :
        (∑ i,if top i then 0 else a i)=1-∑ i,if top i then a i else 0 := by
      have term i : (if top i then 0 else a i)=a i-(if top i then a i else 0) := by
        split_ifs <;> ring
      simp_rw [term,sum_sub_distrib,na]
    dsimp [W]; have term i j : (if decide (top i)=s ∧ decide (top j)=t then p i*q j else 0)=
        (if decide (top i)=s then p i else 0)*(if decide (top j)=t then q j else 0) := by
      split_ifs <;> simp_all
    simp_rw [term,← mul_sum,← sum_mul]; cases s <;> cases t <;> simp [u,v,neg p sp,neg q sq]
  have expand (F : ℝ → ℝ) : (∑ i,∑ j,p i*q j*F (Δ i j))=
      W false true*F 1+W true false*F (-1)+(W true true+W false false)*F 0 := by
    dsimp [W]; simp only [sum_mul,← sum_add_distrib]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; rw [delta]; dsimp [flag]; split_ifs <;> simp_all
  have atVal (a : ℝ) : prob a=
      W false true*(if 1=a then 1 else 0)+W true false*(if -1=a then 1 else 0)+
      (W true true+W false false)*(if 0=a then 1 else 0) := by
    have := expand (fun z ↦ if z=a then 1 else 0); simpa [prob,mul_ite] using this
  refine ⟨pk,?_,?_,?_,?_,?_⟩
  · rw [atVal,rect]; norm_num
  · rw [atVal,rect,rect]; norm_num
  · rw [atVal,rect,rect,rect,rect]; norm_num; ring
  · have h := expand id; norm_num [rect] at h; rw [h]; ring
  · have h := expand (fun z ↦ z^2); norm_num [rect] at h; rw [h]; ring

end MathlibExt.Combinatorics.PeakLoadRedrawLaw
