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
# Current and energy between two walk boundaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, hitting times and finite walk transitions, pp. 35–37; §4.1, cut traffic, pp. 88–90. Vadhan
describes hitting and crossing traffic in finite graphs. The conditional traffic, all-cut identity
and variational certificate between the two boundary sets are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReactiveCurrentEnergyCertificate
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Oriented reactive traffic.** Multiply the traffic of the edge from $i$ to $j$ by
$(1-h_i)h_j$. For a two-sided stationary reversible Markov chain that hits the marked union almost
surely in both time directions, with $h$ the probability of hitting the one boundary first, this
factor is the chance that the last marked set was the zero boundary at the departure state and
the next marked set will be the one boundary from the arrival state. The definition itself is
algebraic and assumes none of this.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, hitting times and finite walk transitions, pp. 35–37; §4.1, cut traffic, pp. 88–90.
Vadhan defines hitting times and walk matrices. The directional edge weights here distinguish two
marked sets. -/
noncomputable def reactive (c : I → I → ℝ) (h : I → ℝ) (i j : I) := c i j*(1-h i)*h j

/-- **Net reactive flux and exact Dirichlet excess.** Assume nonnegative symmetric
edge traffic and a profile equal to zero and one on the respective boundaries and
harmonic elsewhere. Across any cut containing the zero set and excluding the one set,
the net reactive flux equals half the squared-gradient energy. Every comparison profile
with the same boundary values increases the energy by exactly the energy of its
difference. Equality requires this difference to be constant across each positive edge;
no connectedness or normalization of the edge traffic is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, hitting times and finite walk transitions, pp. 35–37; §4.1, cut traffic, pp. 88–90.
Vadhan studies finite walks and traffic across graph cuts. The two-boundary reactive current and
all-cut variational certificate are proved here. -/
theorem certificate (c : I → I → ℝ) (nn : ∀ i j, 0 ≤ c i j) (sym : ∀ i j, c i j = c j i)
    (A B : Finset I) (h : I → ℝ) (z : ∀ i ∈ A, h i = 0) (o : ∀ i ∈ B, h i = 1)
    (harm : ∀ i, i ∉ A → i ∉ B → (∑ j, c i j * (h i - h j)) = 0) :
    let E := fun u : I → ℝ ↦ (∑ i,∑ j,c i j*(u i-u j)^2)/2
    (∀ i j,reactive c h i j-reactive c h j i=c i j*(h j-h i)) ∧
      (∀ S : Finset I,A ⊆ S → Disjoint S B →
        (∑ i ∈ S,∑ j ∈ Sᶜ,(reactive c h i j-reactive c h j i))=E h) ∧
      ∀ u : I → ℝ,(∀ i ∈ A,u i=0) → (∀ i ∈ B,u i=1) →
        E u=E h+E (fun i ↦ u i-h i) ∧ (E u=E h ↔ ∀ i j,0<c i j → u i-h i=u j-h j) := by
  classical
  intro E; let K := fun i j ↦ c i j*(h i-h j); let lap := fun i ↦ ∑ j,K i j
  have skew i j : K j i= -K i j := by dsimp [K]; rw [sym j i]; ring
  have green (v : I → ℝ) : (∑ i,∑ j,K i j*(v i-v j))=2*∑ i,v i*lap i := by
    have cell i j : K i j*(v i-v j)=v i*K i j+v j*K j i := by rw [skew]; ring
    simp_rw [cell,sum_add_distrib]; rw [sum_comm (f := fun i j ↦ v j*K j i)]
    simp_rw [← mul_sum]; dsimp [lap]; ring
  have energy : E h=∑ i,h i*lap i := by
    have t := green h; dsimp only [E]; apply (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr
    convert t.trans (mul_comm ..) using 1; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; dsimp [K]; ring
  have net i j : reactive c h i j-reactive c h j i=c i j*(h j-h i) := by
    dsimp [reactive]; rw [sym j i]; ring
  refine ⟨net,?_,?_⟩
  · intro S cover dis; let v := fun i ↦ if i ∈ S then (0:ℝ) else 1
    have eq i : v i*lap i=h i*lap i := by
      by_cases a : i ∈ A; · simp [v,cover a,z i a]
      by_cases b : i ∈ B; · have ns : i ∉ S := fun si ↦ disjoint_left.mp dis si b; simp [v,ns,o i b]
      rw [show lap i=0 from harm i a b]; ring
    let J := fun i j ↦ if i ∈ S ∧ j ∉ S then reactive c h i j-reactive c h j i else 0
    have both i j : K i j*(v i-v j)=J i j+J j i := by
      by_cases si : i ∈ S <;> by_cases sj : j ∈ S <;> simp [v,J,si,sj,net,K,sym j i]; ring
    have g := green v; simp_rw [both,sum_add_distrib,eq] at g
    rw [sum_comm (f := fun i j ↦ J j i)] at g
    have cut : (∑ i,∑ j,J i j)=∑ i ∈ S,∑ j ∈ Sᶜ,(reactive c h i j-reactive c h j i) := by
      have row i : (∑ j,J i j)=
          if i ∈ S then (∑ j ∈ Sᶜ,(reactive c h i j-reactive c h j i)) else 0 := by
        by_cases si : i ∈ S
        · dsimp only [J]; simp only [si,true_and,ite_true]; rw [← sum_filter]; congr 1; ext; simp
        · simp [J,si]
      simp_rw [row,← sum_filter]; simp
    rw [cut] at g; rw [energy]; linarith
  · intro u ua ub; let d := fun i ↦ u i-h i
    have orth i : d i*lap i=0 := by
      by_cases a : i ∈ A; · simp [d,ua i a,z i a]
      by_cases b : i ∈ B; · simp [d,ub i b,o i b]
      rw [show lap i=0 from harm i a b,mul_zero]
    have g := green d; simp_rw [orth,sum_const_zero,mul_zero] at g
    have cell i j : c i j*(u i-u j)^2=c i j*(h i-h j)^2+c i j*(d i-d j)^2+2*(K i j*(d i-d j)) := by
      dsimp [d,K]; ring
    have gap : E u=E h+E d := by dsimp only [E]; simp_rw [cell,sum_add_distrib,← mul_sum,g]; ring
    refine ⟨gap,?_⟩; rw [gap]; constructor
    · intro eq i j pos; have van : (∑ i,∑ j,c i j*(d i-d j)^2)=0 := by dsimp [E] at eq; linarith
      have ge i j := mul_nonneg (nn i j) (sq_nonneg (d i-d j))
      have row := (sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ sum_nonneg (fun j _ ↦ ge i j))).mp van i (mem_univ _)
      have elem := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ ge i j)).mp row j (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp elem).resolve_left pos.ne'))
    · intro eq; have zero i j : c i j*(d i-d j)^2=0 := by
        by_cases p : 0<c i j; · simp [d,eq i j p]
        rw [le_antisymm (le_of_not_gt p) (nn i j),zero_mul]
      dsimp only [E]; simp_rw [zero]; simp

end MathlibExt.Probability.ReactiveCurrentEnergyCertificate
