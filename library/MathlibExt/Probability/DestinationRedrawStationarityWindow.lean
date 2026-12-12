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
# Restoring a stationary law by destination-dependent redraws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37. Vadhan uses finite transition matrices to study walks. The
destination redraw rule and its feasible rejection budgets are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DestinationRedrawStationarityWindow
open Finset
variable {I : Type*} [Fintype I]

/-- **Redraw after seeing the proposal destination.** From proposal marginal $q$,
remove the fraction $h_j$ of arrivals at $j$. All removed mass is redrawn once from $r$.
For a walk, $q$ is the result of applying its proposal matrix to the intended stationary law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37. Vadhan describes walk transitions by matrices. This
arrival-dependent redraw is defined here. -/
def output (q r h : I → ℝ) (j : I) := q j*(1-h j)+(∑ i,q i*h i)*r j

/-- **Exact rejection window for restoring a target law.** On a finite nonempty set, fix
normalized proposal and target masses and a strictly positive redraw law $r$. Bound the total
redraw mass below by the largest target deficit divided by the corresponding redraw probability.
Bound it above by the smallest target-to-redraw ratio. Every budget in that closed interval is
attained, and outside it none is possible. For each fixed feasible total $t$, the rejection
fractions are unique where $q_j>0$; fractions at never-proposed destinations have no effect.
Only the rejection fractions may vary by destination. An empty interval means the repair is
impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37. Vadhan considers distributions advanced by transition matrices.
The sharp redraw interval and uniqueness on proposal support are proved here. -/
theorem window [Nonempty I] (q p r : I → ℝ) (nn : ∀ i, 0 ≤ q i) (rp : ∀ i, 0 < r i)
    (sq : (∑ i, q i) = 1) (sp : (∑ i, p i) = 1) (sr : (∑ i, r i) = 1) :
    let low := univ.sup' univ_nonempty (fun j ↦ (p j-q j)/r j)
    let high := univ.inf' univ_nonempty (fun j ↦ p j/r j)
    let ok := fun h : I → ℝ ↦ ∀ i,h i∈Set.Icc (0:ℝ) 1
    (∀ t : ℝ,(∃ h,ok h ∧ (∑ i,q i*h i)=t ∧ output q r h=p) ↔ low ≤ t ∧ t ≤ high) ∧
      (∀ h,output q r h=p → ∀ j,q j≠0 → h j=(q j+(∑ i,q i*h i)*r j-p j)/q j) := by
  classical
  intro low high ok
  have force (h : I → ℝ) (hit : output q r h=p) j : q j*h j=q j+(∑ i,q i*h i)*r j-p j := by
    have e := congrFun hit j; dsimp only [output] at e; linarith only [e]
  refine ⟨?_,fun h hit j nz ↦ (eq_div_iff nz).mpr (by rw [mul_comm,force _ hit])⟩
  intro t; constructor
  · rintro ⟨h,valid,mass,hit⟩; constructor
    · apply sup'_le; intro j _; apply (div_le_iff₀ (rp j)).mpr
      have e := force _ hit j; rw [mass] at e; linarith only [e,mul_nonneg (nn j) (valid j).1]
    · apply le_inf'; intro j _; apply (le_div_iff₀ (rp j)).mpr
      have e := force _ hit j; rw [mass] at e
      linarith only [e,mul_le_of_le_one_right (nn j) (valid j).2]
  · rintro ⟨a,b⟩; let v := fun j ↦ q j+t*r j-p j
    have bounds j : 0 ≤ v j ∧ v j ≤ q j := by
      have lo := (div_le_iff₀ (rp j)).mp ((le_sup' _ (mem_univ j)).trans a)
      have hi := (le_div_iff₀ (rp j)).mp (b.trans (inf'_le _ (mem_univ j)))
      dsimp [v]; constructor <;> linarith only [lo,hi]
    let h := fun j ↦ if q j=0 then 0 else v j/q j
    have prod j : q j*h j=v j := by
      dsimp [h]; split_ifs with z
      · have e := bounds j; rw [z] at e; linarith only [e.1,e.2]
      · field_simp
    have sum : (∑ i,q i*h i)=t := by
      simp_rw [prod]; dsimp [v]; rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sq,sr,sp]; ring
    refine ⟨h,?_,sum,?_⟩
    · intro j; dsimp [h]; split_ifs with z
      · exact ⟨le_rfl,zero_le_one⟩
      · have qp := (nn j).lt_of_ne (Ne.symm z)
        exact ⟨div_nonneg (bounds j).1 (nn j),(div_le_one qp).mpr (bounds j).2⟩
    · funext j; dsimp [output]; rw [sum,mul_sub,mul_one,prod]; dsimp [v]; ring

end MathlibExt.Probability.DestinationRedrawStationarityWindow
