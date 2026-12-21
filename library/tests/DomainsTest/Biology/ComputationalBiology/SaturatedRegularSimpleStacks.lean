/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! Tests for saturated regular simple stacks.

* `arcs`, `IsNoncrossing`, `degree`: the arcs on $[3]$, a nesting and a crossing pair of arcs,
  degrees in a diagram with two arcs at vertex $1$.
* `isStructure_unit_iff` and the decidability it gives: a nested 2-regular simple stack on $[5]$
  as a secondary structure on five unit bases, and structures that fail by hairpin length, by a
  shared position, by a crossing and by a position outside the sequence.
* `structures_unit_eq`: the four 2-regular simple stacks on $[4]$ and the nine 1-regular simple
  stacks on $[4]$.
* `IsExtendedRegularSimpleStack`: two arcs at the terminal vertex $1$ are allowed, two arcs at an
  inner vertex are not.
* `IsSaturated`: $\{(1, 3), (1, 4)\}$ is a saturated extended 2-regular simple stack on $[4]$,
  $\{(1, 3)\}$ is not (the arc $(1, 4)$ can be added) and $\{(1, 2)\}$ is not a stack.
* The counts, evaluated from the definitions after `structures_unit_eq`: $R_s(4, 1; 2) = 3$,
  $R_s(5, 1; 2) = 4$, $R_s(5, 2; 2) = 1$, $R_s(3, 1; 1) = 3$ and $R_s(4, 0; 2) = 0$; the largest
  numbers of arcs $\lfloor (n + 1 - m)/2 \rfloor$ from `maxArcs_eq`; $LO_0(4) = 3$ and
  $LO_2(4) = 0$; $ELO(4, 2) = 2$ while $R_s(4, 2; 2) = 0$, and $ELO(4, 1) = 0$.
* The coefficient formula: constant coefficients of `stackNumerator` and `stackSeries`, the value
  $1 = R_s(0, 0; 1)$ at $m = 1$, the value $0 \ne 1 = R_s(0, 0; 2)$ at $m = 2$ (the formula is
  stated for $n \ge m - 1$), and $0$ for $2k > n$.
* `intChoose`, `saturatedFormulaTwo`: binomials with negative and too large lower index; the
  values $4$, $1$, $3$ and $6$ of the binomial formula agree with $R_s(5, 1; 2)$,
  $R_s(5, 2; 2)$, $R_s(4, 1; 2)$ and $R_s(6, 2; 2)$, while at $n = 0$ it gives $0 \ne 1$.
* `extendedP1`, ..., `extendedP4`, `extendedFormula`: values of the weights, the factor $t - 1$
  of $P_4$, the zero denominators at $k \le 2$, and $ELO(6, 3) = 3$, $ELO(7, 3) = 18$,
  $ELO(8, 4) = 5$, $ELO(9, 3) = 73$ and $ELO(6, 4) = 0$ from the formula (these values agree with
  a direct enumeration of the stacks).
* The proved results at concrete arguments. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks MvPowerSeries
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

/-! ### Arcs, crossings and degrees -/

example : arcs 3 = {(1, 2), (1, 3), (2, 3)} := by decide

example : (1, 1) ∉ arcs 3 ∧ (2, 1) ∉ arcs 3 ∧ (1, 4) ∉ arcs 3 ∧ (0, 2) ∉ arcs 3 := by decide

example : IsNoncrossing {(1, 4), (2, 3)} := by decide

example : ¬ IsNoncrossing {(1, 3), (2, 4)} := by decide

example : degree {(1, 4), (1, 6)} 1 = 2 ∧ degree {(1, 4), (1, 6)} 4 = 1 ∧
    degree {(1, 4), (1, 6)} 2 = 0 := by decide

/-! ### Stacks

A 2-regular simple stack on $[n]$ is a secondary structure on `List.replicate n ()` with minimum
hairpin `2 - 1 = 1`, the position $i$ standing for the vertex $i + 1$. -/

/-- The nested arcs $(1, 5)$ and $(2, 4)$ on $[5]$. -/
example : IsStructure (fun _ _ : Unit => True) 1 (List.replicate 5 ()) {(0, 4), (1, 3)} := by decide

/-- An arc of length $1$ is not 2-regular. -/
example : ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 5 ()) {(0, 1)} := by decide

/-- Two arcs at vertex $1$ break simplicity. -/
example : ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 5 ())
    {(0, 2), (0, 4)} := by decide

/-- A crossing pair of arcs is not a stack. -/
example : ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 4 ())
    {(0, 2), (1, 3)} := by decide

/-- A position outside the sequence is not a vertex of $[n]$. -/
example : ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 4 ()) {(0, 4)} := by decide

example : IsStructure (fun _ _ : Unit => True) 0 (List.replicate 2 ()) {(0, 1)} ∧
    ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 2 ()) {(0, 1)} := by decide

example : IsExtendedRegularSimpleStack 2 6 {(1, 3), (1, 6)} ∧
    ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate 6 ()) {(0, 2), (0, 5)} := by decide

example : (structures (fun _ _ : Unit => True) 1 (List.replicate 4 ())).card = 4 := by
  rw [structures_unit_eq]
  decide

example : (structures (fun _ _ : Unit => True) 0 (List.replicate 4 ())).card = 9 := by
  rw [structures_unit_eq]
  decide

/-- Inner vertices keep degree at most $1$ in an extended stack. -/
example : ¬ IsExtendedRegularSimpleStack 2 6 {(2, 4), (2, 6)} := by decide

example : IsExtendedRegularSimpleStack 2 6 {(1, 6), (1, 3), (4, 6)} := by decide

example : ¬ IsExtendedRegularSimpleStack 2 6 {(1, 6), (1, 4), (2, 6)} := by decide

/-! ### Saturation -/


example : IsSaturated (IsExtendedRegularSimpleStack 2 4) 4 {(1, 3), (1, 4)} := by decide

/-- On $[4]$ the arc $(1, 4)$ can be added to $\{(1, 3)\}$ in an extended stack. -/
example : ¬ IsSaturated (IsExtendedRegularSimpleStack 2 4) 4 {(1, 3)} := by decide

/-- A diagram outside the class is not saturated in it. -/
example : ¬ IsSaturated (IsExtendedRegularSimpleStack 2 4) 4 {(1, 2)} := by decide

/-! ### Counts -/

example : saturatedCount 2 4 1 = 3 := by
  simp only [saturatedCount, structures_unit_eq]
  decide

example : saturatedCount 2 4 0 = 0 ∧ saturatedCount 2 4 2 = 0 := by
  simp only [saturatedCount, structures_unit_eq]
  decide

example : saturatedCount 2 5 1 = 4 ∧ saturatedCount 2 5 2 = 1 := by
  simp only [saturatedCount, structures_unit_eq]
  decide +kernel

example : saturatedCount 1 3 1 = 3 := by
  simp only [saturatedCount, structures_unit_eq]
  decide

example : maxArcs 2 4 = 1 := by rw [maxArcs_eq (by norm_num)]

example : maxArcs 2 5 = 2 ∧ maxArcs 2 0 = 0 ∧ maxArcs 3 9 = 3 ∧ maxArcs 4 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [maxArcs_eq (by norm_num)]

example : maxArcs 2 4 ≠ 2 := by rw [maxArcs_eq (by norm_num)]; decide

example : kSaturatedCount 0 4 = 3 := by
  simp only [kSaturatedCount, structures_unit_eq, maxArcs_eq (by norm_num : 1 ≤ 2)]
  decide

example : kSaturatedCount 2 4 = 0 := by
  simp only [kSaturatedCount, structures_unit_eq, maxArcs_eq (by norm_num : 1 ≤ 2)]
  decide

example : extendedSaturatedCount 4 2 = 2 ∧ extendedSaturatedCount 4 1 = 0 := by decide

/-! ### The coefficient formula -/

example : constantCoeff (stackNumerator 1) = 1 := by
  simp [stackNumerator]

example : constantCoeff (stackNumerator 2) = 0 := by
  simp [stackNumerator]

example : constantCoeff (stackSeries 1 0) = 1 := by
  simp [stackSeries, stackNumerator, constantCoeff_inv]

example : constantCoeff (stackSeries 2 0) = 0 := by
  simp [stackSeries, stackNumerator, constantCoeff_inv]

/-- At $m = 1$ and $n = k = 0$ the formula gives $1 = R_s(0, 0; 1)$. -/
example : saturatedFormula 1 0 0 = 1 ∧ saturatedCount 1 0 0 = 1 := by
  refine ⟨?_, by simp only [saturatedCount, structures_unit_eq]; decide⟩
  simp [saturatedFormula, coeff_zero_eq_constantCoeff_apply, stackSeries, stackNumerator,
    constantCoeff_inv]

/-- At $m = 2$ and $n = 0 < m - 1$ the formula gives $0$, while $R_s(0, 0; 2) = 1$. -/
example : saturatedFormula 2 0 0 = 0 ∧ saturatedCount 2 0 0 = 1 :=
  ⟨saturatedFormula_eq_zero (by norm_num) 0, by
    simp only [saturatedCount, structures_unit_eq]
    decide⟩

example : saturatedFormula 1 1 1 = 0 := by
  simp [saturatedFormula]

/-! ### The binomial formula for `m = 2` -/

example : intChoose 4 2 = 6 ∧ intChoose 4 (-1) = 0 ∧ intChoose 2 3 = 0 := by decide

example : saturatedFormulaTwo 5 1 = 4 ∧ saturatedFormulaTwo 5 2 = 1 ∧
    saturatedFormulaTwo 4 1 = 3 ∧ saturatedFormulaTwo 6 2 = 6 := by decide +kernel

example : saturatedFormulaTwo 5 1 = saturatedCount 2 5 1 := by
  simp only [saturatedCount, structures_unit_eq]
  decide +kernel

/-- At $n = 0$ the binomial formula gives $0$, while $R_s(0, 0; 2) = 1$. -/
example : saturatedFormulaTwo 0 0 = 0 ∧ saturatedCount 2 0 0 = 1 := by
  simp only [saturatedCount, structures_unit_eq]
  decide +kernel

/-! ### The extended formula -/

example : extendedP1 3 1 = 1 / 2 ∧ extendedP2 3 1 = 7 / 4 ∧ extendedP3 3 1 = 1 / 2 := by
  decide +kernel

example : extendedP1 3 2 = 5 / 21 ∧ extendedP2 3 2 = 1 / 2 ∧ extendedP3 3 2 = 1 / 7 ∧
    extendedP4 3 2 = 1 / 42 := by decide +kernel

example : extendedP2 4 2 = 53 / 80 ∧ extendedP4 4 2 = 3 / 80 := by decide +kernel

/-- The factor $t - 1$ makes $P_4(k, 1) = 0$. -/
example : extendedP4 3 1 = 0 ∧ extendedP4 5 1 = 0 := by decide +kernel

/-- For $k = 2$ the falling factorial $(k + 1)_4$ is $0$. -/
example : extendedP2 2 1 = 0 ∧ extendedP4 2 2 = 0 := by decide +kernel

example : extendedFormula 6 3 = 3 ∧ extendedFormula 7 3 = 18 := by decide +kernel

example : extendedFormula 8 4 = 5 ∧ extendedFormula 9 3 = 73 ∧ extendedFormula 6 4 = 0 := by
  decide +kernel

/-! ### The proved results at concrete arguments -/

example : saturatedCount 5 4 0 = 1 ∧ saturatedCount 5 4 2 = 0 :=
  ⟨saturatedCount_zero_of_le (by norm_num), saturatedCount_succ_of_le (by norm_num) 1⟩

example : saturatedFormula 7 3 2 = 0 := saturatedFormula_eq_zero (by norm_num) 2

example : kSaturatedCount 1 6 = saturatedCount 2 6 1 := kSaturatedCount_eq 1 6 (by norm_num)

example : kSaturatedCount 3 6 = 0 := kSaturatedCount_eq_zero (by norm_num)

example (P : Finset (ℕ × ℕ))
    (hP : IsStructure (fun _ _ : Unit => True) (3 - 1) (List.replicate 3 ()) P) : P = ∅ :=
  eq_empty_of_le le_rfl hP

example : 2 * ({(0, 4), (1, 3)} : Finset (ℕ × ℕ)).card + (2 - 1) ≤ 5 :=
  card_le_of_isStructure (by decide) ⟨(0, 4), by decide⟩

example : ∀ p ∈ ({(0, 4), (1, 3)} : Finset (ℕ × ℕ)), p.1 + 1 < p.2 ∧ p.2 < 5 :=
  ((isStructure_unit_iff 1 5 _).1 (by decide)).1

example : kSaturatedCount 0 0 = 1 := kSaturatedCount_small.1

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
