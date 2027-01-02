/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering orientation in unordered walk-step samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrix of a finite walk, pp. 35–37. Vadhan describes directed walk transition
matrices. The two-start unordered observation and circulation ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorderedStepStartContrasts
open Finset
variable {I : Type*} [Fintype I]

/-- **Unoriented weight of a single step.** For distinct states add the two weighted entries
$u_iP_{ij}$ and $u_jP_{ji}$; on the diagonal this is twice the weighted loop entry. For nonnegative
$u$ and a stochastic table $P$ these are the masses of the two directions of traversal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrix of a finite walk, pp. 35–37. Vadhan models a walk by directed
transitions. The observation forgetting time order is defined here. -/
noncomputable def readout (u : I → ℝ) (P : I → I → ℝ) (i j : I) := u i*P i j+u j*P j i

/-- **All undetectable changes under two weights.** Let $u$ be positive weights and $v$ real
weights, and take two finite real tables with row sums one. The two tables have identical unordered
observations for both weights exactly when their flow difference for $u$ is skew and vanishes across
unequal ratios $v_i/u_i$. The row sums of that difference necessarily vanish. If each ratio class
contains at most one other state besides the given state, both observations together identify the
table. The reading as a walk from two starting populations needs nonnegative tables and nonnegative
weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrix of a finite walk, pp. 35–37. Vadhan describes finite walk transitions.
The two-start observation and exact invisible-flow criterion are proved here. -/
theorem ambiguity (u v : I → ℝ) (pos : ∀ i, 0 < u i) (P Q : I → I → ℝ)
    (pr : ∀ i, (∑ j, P i j) = 1) (qr : ∀ i, (∑ j, Q i j) = 1) :
    let d := fun i j ↦ u i*(P i j-Q i j); let r := fun i ↦ v i/u i
    let eq := readout u P=readout u Q ∧ readout v P=readout v Q
    (∀ i,(∑ j,d i j)=0) ∧ (eq ↔ (∀ i j,d i j= -d j i) ∧ ∀ i j,r i≠r j → d i j=0) ∧
      ((∀ i j k,i≠j → i≠k → r i=r j → r i=r k → j=k) → eq → P=Q) := by
  classical
  intro d r eq
  have row i : (∑ j,d i j)=0 := by dsimp [d]; rw [← mul_sum,sum_sub_distrib,pr,qr,sub_self,mul_zero]
  have vrep i : v i=r i*u i := by dsimp [r]; field_simp [(pos i).ne']
  have first i j : readout u P i j-readout u Q i j=d i j+d j i := by dsimp [readout,d]; ring
  have second i j : readout v P i j-readout v Q i j=r i*d i j+r j*d j i := by
    dsimp only [readout,d]; rw [vrep i,vrep j]; ring
  have crit : eq ↔ (∀ i j,d i j= -d j i) ∧ ∀ i j,r i≠r j → d i j=0 := by
    constructor
    · rintro ⟨a,b⟩; have sk i j : d i j= -d j i := by
        have h := first i j; rw [a,sub_self] at h; linarith
      refine ⟨sk,?_⟩; intro i j ne; have h := second i j
      rw [b,sub_self,← neg_eq_iff_eq_neg.mpr (sk i j)] at h
      have zero : (r i-r j)*d i j=0 := by linarith only [h]
      exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne)
    · rintro ⟨sk,out⟩; constructor
      · funext i j; apply sub_eq_zero.mp; rw [first,sk i j]; ring
      · funext i j; apply sub_eq_zero.mp; rw [second]; by_cases same : r i=r j
        · rw [same,sk i j]; ring
        · rw [out i j same,out j i (Ne.symm same)]; ring
  refine ⟨row,crit,?_⟩; intro small ok; obtain ⟨sk,out⟩ := crit.mp ok
  funext i j; apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d i j=0 from ?_)).resolve_left (pos i).ne'
  have diag : d i i=0 := by linarith only [sk i i]
  by_cases same : r i=r j; swap; · exact out i j same
  by_cases e : i=j; · subst j; exact diag
  have only : (∑ k,d i k)=d i j := sum_eq_single j (fun k _ ne ↦ by
    by_cases t : k=i; · subst k; exact diag
    by_contra nz
    exact ne (small i k j (Ne.symm t) e (by by_contra h; exact nz (out _ _ h)) same)) (by simp)
  exact only.symm.trans (row i)

/-- **Three equal-ratio states can hide an oriented circulation.** At a strictly
positive finite row-stochastic kernel, if three distinct states have equal ratios $v_i/u_i$ of real
weights $v$ to positive weights $u$, a different positive kernel with row sums one gives the same
two unordered observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrix of a finite walk, pp. 35–37. Vadhan describes transition matrices. This
positive three-cycle obstruction is proved here. -/
theorem cycle (u v : I → ℝ) (pos : ∀ i, 0 < u i) (P : I → I → ℝ) (pp : ∀ i j, 0 < P i j)
    (pr : ∀ i, (∑ j, P i j) = 1) (a b c : I) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : v a / u a = v b / u b) (k : v b / u b = v c / u c) :
    ∃ Q : I → I → ℝ,Q≠P ∧ (∀ i j,0<Q i j) ∧ (∀ i,(∑ j,Q i j)=1) ∧
      readout u Q=readout u P ∧ readout v Q=readout v P := by
  classical
  let _ : Nonempty I := ⟨a⟩
  let mass := fun ij : I × I ↦ u ij.1*P ij.1 ij.2
  let e := univ.inf' univ_nonempty mass/2
  obtain ⟨pair,_,hit⟩ := exists_mem_eq_inf' univ_nonempty mass
  have eps : 0<e := by dsimp [e]; rw [hit]; exact half_pos (mul_pos (pos _) (pp _ _))
  have room i j : e<u i*P i j := by
    have le := inf'_le mass (mem_univ (i,j))
    change univ.inf' univ_nonempty mass≤u i*P i j at le
    dsimp only [e] at eps ⊢; linarith only [le,eps]
  let K := fun i j ↦ if i=a then (if j=b then e else 0)-(if j=c then e else 0) else
    if i=b then (if j=c then e else 0)-(if j=a then e else 0) else
    if i=c then (if j=a then e else 0)-(if j=b then e else 0) else 0
  let Q := fun i j ↦ P i j+K i j/u i
  have row i : (∑ j,Q i j)=1 := by
    dsimp [Q]; rw [sum_add_distrib,pr,← sum_div]
    suffices (∑ j,K i j)=0 by rw [this,zero_div,add_zero]
    dsimp [K]; split_ifs <;> simp [sum_sub_distrib]
  have positive i j : 0<Q i j := by
    have low : -e≤K i j := by dsimp [K]; split_ifs <;> linarith only [eps]
    have lt : -P i j<K i j/u i := (lt_div_iff₀ (pos i)).mpr (by linarith only [low,room i j])
    dsimp [Q]; linarith only [lt]
  have flow i j : u i*(Q i j-P i j)=K i j := by dsimp [Q]; field_simp [(pos i).ne']; ring
  have sym i j : K i j= -K j i := by dsimp [K]; split_ifs <;> simp_all
  have van i j (ne : v i/u i≠v j/u j) : K i j=0 := by
    have zeroRow (s l : I) (hz : s≠a ∧ s≠b ∧ s≠c) : K s l=0 := by
      simp [K,hz.1,hz.2.1,hz.2.2]
    have cases3 (s : I) : s=a ∨ s=b ∨ s=c ∨ (s≠a ∧ s≠b ∧ s≠c) := by tauto
    rcases cases3 i with rfl|rfl|rfl|out
    case inr.inr.inr => exact zeroRow _ _ out
    all_goals rcases cases3 j with rfl|rfl|rfl|out
    all_goals first | exact (ne rfl).elim | exact (ne h).elim | exact (ne h.symm).elim |
      exact (ne k).elim | exact (ne k.symm).elim | exact (ne (h.trans k)).elim |
      exact (ne (h.trans k).symm).elim | rw [sym,zeroRow _ _ out,neg_zero]
  have changed : Q≠P := by
    intro eq; have f := flow a b; rw [eq,sub_self,mul_zero] at f; simp [K,bc] at f; linarith
  refine ⟨Q,changed,positive,row,?_⟩
  apply ((ambiguity u v pos Q P row pr).2.1).mpr; simp_rw [flow]; exact ⟨sym,van⟩

end MathlibExt.Probability.UnorderedStepStartContrasts
