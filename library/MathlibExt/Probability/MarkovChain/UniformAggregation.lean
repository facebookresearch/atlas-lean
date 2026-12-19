/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform aggregation of a column generator

Summing a vector over a finite cell gives its mass. Replacing that mass uniformly on the cell
is a right inverse, not in general a left inverse. The exactness criterion below concerns the
forward equation, not invariance of the space of uniform distributions.
-/

@[expose] public section

open Finset Matrix

namespace ProbabilityTheory.StateAggregation

variable {S T : Type*}

/-- For finite cells `C b` of states and real weights `p`, the mass in cell `b` is
`∑ x ∈ C b, p x`. For probability weights on a partition these are the bin probabilities.

Sources: Mirtabatabaei, Bullo and Khammash, arXiv:1104.1803v1, §III-A, operator `E`. -/
def cellMass (C : T → Finset S) (p : S → ℝ) (b : T) : ℝ := ∑ x ∈ C b, p x

/-- Given finite cells `C`, labels `π` and coarse weights `q`, assign to `x` the weight
`q (π x) / #(C (π x))`. On a partition the occupied cells are nonempty; division by zero
outside that interpretation uses the real-field convention.

Sources: Mirtabatabaei, Bullo and Khammash, arXiv:1104.1803v1, §III-A, equation (6). -/
noncomputable def uniformLift (C : T → Finset S) (π : S → T) (q : T → ℝ) (x : S) : ℝ :=
  q (π x) / (C (π x)).card

/-- For nonempty finite cells `C b` all of whose members have label `b`, summing the uniform
lift of any real coarse vector gives that vector back: `EF = I`.

Sources: Derived here from arXiv:1104.1803v1, §III-A, equation (6). -/
theorem cellMass_uniformLift (C : T → Finset S) (π : S → T) (hC : ∀ b, (C b).Nonempty)
    (hπ : ∀ b, ∀ x ∈ C b, π x = b) (q : T → ℝ) : cellMass C (uniformLift C π q) = q := by
  funext b
  have hn : ((C b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hC b).card_pos.ne'
  calc
    _ = ∑ _x ∈ C b, q b / (C b).card :=
      sum_congr rfl fun x hx => by rw [uniformLift, hπ b x hx]
    _ = q b := by rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn]

/-- Suppose each finite cell is nonempty and its members have its label. For a fine evolution
operator `A` on real vectors, the uniform closure is exact (`EA = EAFE`) exactly when fine
vectors of the same cell masses have the same cell masses after applying `A`.

Sources: Derived here from the closure in arXiv:1104.1803v1, §III-A, (6)–(7) and Remark 1. -/
theorem exact_iff (C : T → Finset S) (π : S → T) (hC : ∀ b, (C b).Nonempty)
    (hπ : ∀ b, ∀ x ∈ C b, π x = b) (A : (S → ℝ) → S → ℝ) :
    (∀ p, cellMass C (A p) = cellMass C (A (uniformLift C π (cellMass C p)))) ↔
      ∀ p r, cellMass C p = cellMass C r → cellMass C (A p) = cellMass C (A r) := by
  constructor
  · intro h p r hpr
    rw [h p, h r, hpr]
  · intro h p
    apply h
    exact (cellMass_uniformLift C π hC hπ _).symm

/-- For finite cells and a real fine matrix in the column convention, entry `(i,j)` of the
uniform block matrix is the sum of `A x y` over `x ∈ C i`, `y ∈ C j`, divided by the source
cell's size. The formula uses total real division if a cell is empty.

Sources: Mirtabatabaei, Bullo and Khammash, arXiv:1104.1803v1, §III-A, (7), `EAF`. -/
noncomputable def blockRate (C : T → Finset S) (A : Matrix S S ℝ) : Matrix T T ℝ :=
  fun i j => (∑ x ∈ C i, ∑ y ∈ C j, A x y) / (C j).card

private theorem sum_cells [Fintype S] [Fintype T] (C : T → Finset S) (π : S → T)
    (hC : ∀ b x, x ∈ C b ↔ π x = b) (f : S → ℝ) : ∑ j, ∑ x ∈ C j, f x = ∑ x, f x := by
  classical
  calc
    _ = ∑ j, ∑ x ∈ univ.filter (fun x => π x = j), f x := by
      apply sum_congr rfl
      intro j _
      have hj : C j = univ.filter (fun x => π x = j) := by ext x; simp [hC]
      rw [hj]
    _ = _ := sum_fiberwise univ π f

/-- For finite state and label types, let `C j` contain exactly the fine states with label
`j`. On every coarse real vector, the uniform block matrix acts by first redistributing,
then applying the fine matrix and summing over each destination cell: `A_block q = EAFq`.

Sources: arXiv:1104.1803v1, §III-A, (6)–(7); entrywise identity derived here. -/
theorem blockRate_mulVec [Fintype S] [Fintype T] (C : T → Finset S) (π : S → T)
    (hC : ∀ b x, x ∈ C b ↔ π x = b) (A : Matrix S S ℝ) (q : T → ℝ) :
    blockRate C A *ᵥ q = cellMass C (A *ᵥ uniformLift C π q) := by
  classical
  funext i
  change (∑ j, ((∑ x ∈ C i, ∑ y ∈ C j, A x y) / ((C j).card : ℝ)) * q j) =
    ∑ x ∈ C i, ∑ y, A x y * uniformLift C π q y
  calc
    _ = ∑ j, ∑ x ∈ C i, ∑ y ∈ C j, A x y * uniformLift C π q y := by
      refine sum_congr rfl fun j _ => ?_
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
      rw [uniformLift, (hC j y).mp hy, div_eq_mul_inv]; ac_rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_cells C π hC (fun y => A x y * uniformLift C π q y)

/-- On finite state and label spaces let the finite cells `C` be the fibers of `π`. Suppose
the total fine rate into each destination cell is the same for any two source states with the
same label. Then the uniform block generator acts exactly on the cell masses of every real
fine vector, without requiring the vector to be uniform on the cells.

Sources: Derived here from the generator exactness condition in arXiv:1104.1803v1, §III-A,
Remark 1, in the forward column convention. -/
theorem exact_of_equal_block_rates [Fintype S] [Fintype T] (C : T → Finset S) (π : S → T)
    (hC : ∀ j y, y ∈ C j ↔ π y = j) (A : Matrix S S ℝ)
    (hL : ∀ i y z, π y = π z → (∑ x ∈ C i, A x y) = ∑ x ∈ C i, A x z) (p : S → ℝ) :
    cellMass C (A *ᵥ p) = blockRate C A *ᵥ cellMass C p := by
  have entry (i : T) (y : S) : blockRate C A i (π y) = ∑ x ∈ C i, A x y := by
    have hn : ((C (π y)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr ⟨y, (hC _ _).mpr rfl⟩).ne'
    unfold blockRate
    rw [sum_comm (f := fun x z => A x z)]
    have he := sum_congr (s₁ := C (π y)) rfl fun z hz => hL i z y ((hC _ _).mp hz)
    rw [he, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  funext i
  change (∑ x ∈ C i, ∑ y, A x y * p y) = ∑ j, blockRate C A i j * (∑ y ∈ C j, p y)
  rw [sum_comm (f := fun x y => A x y * p y)]
  simp_rw [← sum_mul, mul_sum]
  rw [← sum_cells C π hC (fun y => (∑ x ∈ C i, A x y) * p y)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y hy => by
    rw [← entry i y, (hC j y).mp hy]

/-- On finite state and label types, let `C b` be the full fiber of a labeling `π`. If the
fine real matrix has nonnegative off-diagonal entries and zero column sums, then its uniform
block matrix has the same properties. An unused label has a zero column by total division.

Sources: Derived here from arXiv:1104.1803v1, §III-A, (7), in the column convention. -/
theorem isRateMatrix_blockRate_transpose [Fintype S] [Fintype T] (C : T → Finset S)
    (π : S → T) (hC : ∀ b x, x ∈ C b ↔ π x = b) (A : Matrix S S ℝ)
    (hA : IsRateMatrix Aᵀ) : IsRateMatrix (blockRate C A)ᵀ := by
  classical
  constructor
  · intro j i hji
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg fun x hx => sum_nonneg fun y hy => ?_
    apply hA.nonneg_of_ne (i := y) (j := x)
    intro hyx
    exact hji (((hC j y).mp hy).symm.trans (hyx ▸ (hC i x).mp hx))
  · intro j
    change (∑ i, (∑ x ∈ C i, ∑ y ∈ C j, A x y) / ((C j).card : ℝ)) = 0
    rw [← sum_div]
    rw [sum_cells C π hC (fun x => ∑ y ∈ C j, A x y), sum_comm (f := fun x y => A x y)]
    simp [show ∀ y, ∑ x, A x y = 0 from hA.sum_row]

end ProbabilityTheory.StateAggregation
