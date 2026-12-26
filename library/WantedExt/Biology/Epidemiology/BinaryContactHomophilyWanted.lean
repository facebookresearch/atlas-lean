/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Reciprocity and homophily in contact matrices

The binary attribute splits each group into two, possibly empty, subgroups. The homophily
constraint uses counts rather than proportions so that it also makes sense with no contacts.
-/

public section

namespace WantedExt.Biology.Epidemiology.BinaryContactHomophily

open Set

/-- **Reciprocity and feasible homophily.** The ATLAS formulation of Kadelka's claims takes
finitely many groups of sizes `N i > 0` and nonnegative mean contact rates `C i j`. Write
`T = ∑ i j, N i * C i j`. Averaging each directed count with its reverse and dividing by the
source group size gives a nonnegative reciprocal matrix with the same `T`. If `C` is reciprocal
(the two counts agree), counting each pair of distinct groups in one direction under any linear
order and halving within-group counts gives `T / 2` contacts.

For binary prevalences `P i ∈ [0, 1]`, split each size in proportions `1 - P i, P i`. A refinement
is nonnegative and reciprocal for those sizes, preserves each row total for both attribute
values and recovers each entry of `C` by averaging over the source split and summing over the
target split. The row totals fix the directed total at `T`. Write `S` for the directed count
between equal values and `B` for that count under random mixing (split each entry of `C` by the
target proportions). The prescribed count is `B * (1 - h) + T * h` for `h ≥ 0` and `B * (1 + h)`
otherwise. This is the linear constraint even at `T = 0`, including the empty index set.

At constant prevalence `p`, `B = T * (p² + (1 - p)²)`. For reciprocal `C`, random mixing is a
refinement at `h = 0`, and the feasible `h ∈ [-1, 1]` form a closed interval containing zero.
The page's two equal groups with prevalences zero and one, diagonal `C` and `T > 0` have
`S = B = T` for every refinement. Using the population prevalence in the constant-prevalence
formula would give a fraction of `1/2` and permit only `h = 1`.

Source: [C. Kadelka, *Projecting social contact matrices to populations stratified by binary
attributes with known homophily* (Theorem 2.1, Corollary 2.2, §3, Definition 4.1 and
Theorem 4.2)][kadelka2022projecting] (not read; unverified). -/
theorem_wanted reciprocity_and_feasible_homophily {A : Type*} [Fintype A]
    (N : A → ℝ) (C : Matrix A A ℝ) (hN : ∀ i, 0 < N i) (hC : ∀ i j, 0 ≤ C i j) :
    let total (M : Matrix A A ℝ) := ∑ i, ∑ j, N i * M i j
    let reciprocal (M : Matrix A A ℝ) := ∀ i j, N i * M i j = N j * M j i
    let avg := Matrix.of fun i j => (N i * C i j + N j * C j i) / (2 * N i)
    ((∀ i j, 0 ≤ avg i j) ∧ reciprocal avg ∧ total avg = total C) ∧
    (reciprocal C → ∀ [LinearOrder A],
      (∑ i, (N i * C i i / 2 + ∑ j with i < j, N i * C i j)) = total C / 2) ∧
    ∀ P : A → ℝ, (∀ i, P i ∈ Icc 0 1) →
    let share (i : A) (v : Bool) := if v then P i else 1 - P i
    let size (x : A × Bool) := share x.1 x.2 * N x.1
    let C₀ : Matrix (A × Bool) (A × Bool) ℝ := Matrix.of fun x y => share y.1 y.2 * C x.1 y.1
    let rows (D : Matrix (A × Bool) (A × Bool) ℝ) :=
      ∀ x, (∑ y, D x y) = ∑ j, C x.1 j
    let refines (D : Matrix (A × Bool) (A × Bool) ℝ) :=
      (∀ x y, 0 ≤ D x y) ∧ (∀ x y, size x * D x y = size y * D y x) ∧ rows D ∧
      ∀ i j, (∑ v, size (i, v) / N i * ∑ w, D (i, v) (j, w)) = C i j
    let same (D : Matrix (A × Bool) (A × Bool) ℝ) :=
      ∑ i, ∑ j, ∑ v, size (i, v) * D (i, v) (j, v)
    let prescribed (b h : ℝ) := if 0 ≤ h then b * (1 - h) + total C * h else b * (1 + h)
    let admissible D h := refines D ∧ same D = prescribed (same C₀) h
    let agreement (p : ℝ) := p ^ 2 + (1 - p) ^ 2
    (∀ D, rows D → (∑ x, ∑ y, size x * D x y) = total C) ∧
    (∀ p, (∀ i, P i = p) → same C₀ = total C * agreement p) ∧
    (reciprocal C →
      admissible C₀ 0 ∧
      (∀ i j, P i = 0 → P j = 1 → N i = N j → (∀ k, k = i ∨ k = j) →
        (∀ k l, k ≠ l → C k l = 0) → 0 < total C →
        let p := (∑ k, P k * N k) / ∑ k, N k
        agreement p = 1 / 2 ∧ same C₀ = total C ∧
        ∀ D, refines D → same D = total C ∧
          ∀ h ∈ Icc (-1) 1, same D = prescribed (total C * agreement p) h ↔ h = 1) ∧
      ∃ lo hi : ℝ, -1 ≤ lo ∧ lo ≤ 0 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
        ∀ h ∈ Icc (-1) 1, (∃ D, admissible D h) ↔ h ∈ Icc lo hi)

end WantedExt.Biology.Epidemiology.BinaryContactHomophily
