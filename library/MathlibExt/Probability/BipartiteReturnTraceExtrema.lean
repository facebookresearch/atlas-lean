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
# Extrema of weighted bipartite return traces

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk matrices, pp. 35–37; §4.1, bipartite multigraphs, p. 82. Vadhan uses finite
walk matrices and bipartite incidences. The irregular conditional walk and the trace equality
cases are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BipartiteReturnTraceExtrema
open Finset
variable {L R : Type*} [Fintype L] [Fintype R]

/-- **Two-step return trace.** Sum the probabilities of returning to each starting
vertex after a conditional draw on the opposite side and a conditional draw back.
The sum is unweighted in the starting vertices, not averaged over their marginal.
For this reading $M$ is a joint probability table, and $p$ and $q$ are its row and column
margins, all strictly positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk matrices, pp. 35–37; §4.1, bipartite multigraphs, p. 82. Vadhan describes
walks on finite graphs and bipartite incidences. Here a joint table supplies both conditional
transition rules. -/
noncomputable def trace (M : L → R → ℝ) (p : L → ℝ) (q : R → ℝ) :=
  ∑ i,∑ j,(M i j / p i)*(M i j / q j)

/-- **Independent and deterministic endpoints of the return trace.** Assume a
nonnegative finite joint table of total mass one, with strictly positive row and
column margins. The excess of the two-step return trace over one is the sum of squared
independence discrepancies divided by the products of the margins. The trace is at most
each side size. It equals the row count exactly when every positive cell contains its
whole column mass; equivalently, the column determines the row. The symmetric criterion
characterizes equality at the column count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk matrices, pp. 35–37; §4.1, bipartite multigraphs, p. 82. Vadhan uses finite
walk matrices and bipartite graphs. The trace range and extremal laws for these conditional
transitions are proved here. -/
theorem extrema (M : L → R → ℝ) (p : L → ℝ) (q : R → ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (row : ∀ i, (∑ j, M i j) = p i) (col : ∀ j, (∑ i, M i j) = q j)
    (mass : (∑ i, p i) = 1) (pp : ∀ i, 0 < p i) (pq : ∀ j, 0 < q j) :
    let t := trace M p q
    t-1=(∑ i,∑ j,(M i j-p i*q j)^2/(p i*q j)) ∧
      (t=1 ↔ ∀ i j,M i j=p i*q j) ∧ t≤Fintype.card L ∧ t≤Fintype.card R ∧
      (t=Fintype.card L ↔ ∀ i j,0<M i j → M i j=q j) ∧
      (t=Fintype.card R ↔ ∀ i j,0<M i j → M i j=p i) := by
  intro t
  have mq : (∑ j,q j)=1 := by simp_rw [← col]; rw [sum_comm]; simp_rw [row,mass]
  let cell := fun i j ↦ M i j/p i*(M i j/q j)
  have dec i j : (M i j-p i*q j)^2/(p i*q j)=cell i j-2*M i j+p i*q j := by
    dsimp [cell]; field_simp [(pp i).ne',(pq j).ne']; ring
  have gap : t-1=(∑ i,∑ j,(M i j-p i*q j)^2/(p i*q j)) := by
    simp_rw [dec,sum_add_distrib,sum_sub_distrib,← mul_sum,row,mq,mul_one,mass]
    dsimp [t,trace,cell]; ring
  have allzero (v : L → R → ℝ) (hn : ∀ i j,0≤v i j) : (∑ i,∑ j,v i j)=0 ↔ ∀ i j,v i j=0 := by
    simp_rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ hn i j))]
    simp [sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn _ j)]
  have independent : t=1 ↔ ∀ i j,M i j=p i*q j := by
    rw [← sub_eq_zero,gap,allzero _ (fun i j ↦ div_nonneg (sq_nonneg _) (mul_pos (pp i) (pq j)).le)]
    simp [div_eq_zero_iff,(pp _).ne',(pq _).ne',sub_eq_zero]
  have capq i j : M i j≤q j := col j ▸ single_le_sum (fun i _ ↦ nn i j) (mem_univ i)
  have capp i j : M i j≤p i := row i ▸ single_le_sum (fun j _ ↦ nn i j) (mem_univ j)
  let loss := fun (a : ℝ) i j ↦ M i j*(a-M i j)/(p i*q j)
  have non i j a (h : M i j≤a) : 0≤loss a i j :=
    div_nonneg (mul_nonneg (nn i j) (sub_nonneg.mpr h))
      (mul_pos (pp i) (pq j)).le
  have r i j : loss (q j) i j=M i j/p i-cell i j := by
    dsimp [loss,cell]; field_simp [(pp i).ne',(pq j).ne']
  have c i j : loss (p i) i j=M i j/q j-cell i j := by
    dsimp [loss,cell]; field_simp [(pp i).ne',(pq j).ne']
  have rl : (∑ i,∑ j,loss (q j) i j)=(Fintype.card L:ℝ)-t := by
    simp_rw [r,sum_sub_distrib,← sum_div,row,div_self (pp _).ne']; simp [t,trace,cell]
  have cl : (∑ i,∑ j,loss (p i) i j)=(Fintype.card R:ℝ)-t := by
    simp_rw [c,sum_sub_distrib]; rw [sum_comm (f := fun i j ↦ M i j/q j)]
    simp_rw [← sum_div,col,div_self (pq _).ne']; simp [t,trace,cell]
  have eq0 i j a : loss a i j=0 ↔ (0<M i j → M i j=a) := by
    dsimp [loss]; rw [div_eq_zero_iff]; have hp := (mul_pos (pp i) (pq j)).ne'
    by_cases z : M i j=0; · simp [z]
    have pos := lt_of_le_of_ne (nn i j) (Ne.symm z)
    simp [hp,mul_eq_zero,z,sub_eq_zero,pos,eq_comm]
  refine ⟨gap,independent,?_,?_,?_,?_⟩
  · linarith [sum_nonneg (s := univ) (fun i _ ↦
      sum_nonneg (s := univ) (fun j _ ↦ non i j _ (capq i j)))]
  · linarith [sum_nonneg (s := univ) (fun i _ ↦
      sum_nonneg (s := univ) (fun j _ ↦ non i j _ (capp i j)))]
  · rw [eq_comm,← sub_eq_zero,← rl,allzero _ (fun i j ↦ non i j _ (capq i j))]; simp_rw [eq0]
  · rw [eq_comm,← sub_eq_zero,← cl,allzero _ (fun i j ↦ non i j _ (capp i j))]; simp_rw [eq0]

end MathlibExt.Probability.BipartiteReturnTraceExtrema
