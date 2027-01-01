/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Combinatorics.SimplexDictionary

/-!
# Bland's anti-cycling theorem for the simplex method

For the standard-form program of maximizing `c ⬝ᵥ x` subject to `A *ᵥ x = b` and `0 ≤ x`, the
statement below says that the simplex method with Bland's smallest-index rule, started at a
feasible basis, never visits the same basis twice, has no infinite run, and reaches a basis
where it stops, either with an optimal basic feasible solution or with an unboundedness
certificate.

Bases, basic coordinates, reduced costs, pivot columns and the ratio test are written as in
`MathlibExt.Analysis.Convex.LPSimplex.simplex_optimality_unboundedness_improvement_criteria`
and `MathlibExt.Combinatorics.SimplexDictionaryWanted.simplexDictionary`, reusing
`IsFeasibleBasis` and `IsLeavingIndex`.
-/

namespace MathlibExt.Analysis.Convex.LPSimplex

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted

/-- **Bland's anti-cycling theorem for the simplex method.** Let $A$ be a real $m\times n$
matrix of full row rank $m$ (so $m\le n$), let $b\in\mathbb{R}^m$ and $c\in\mathbb{R}^n$, and let
$P=\{x\in\mathbb{R}^n : Ax=b,\ x\ge 0\}$ be the feasible set of the program of maximizing
$c^\top x$ over $P$; inequalities between vectors are componentwise. A basis is an injective
map $B$ from the positions $0,\dots,m-1$ to the columns of $A$; its image, the set of basic
columns, is also written $B$, and the columns outside it are nonbasic. For a basis $B$ let
$A_B$ be the $m\times m$ matrix whose column $r$ is column $B(r)$ of $A$, let
$\bar b=A_B^{-1}b$ (the basic coordinates), let $x^B$ be the basic solution, with
$x^B_{B(r)}=\bar b_r$ for every position $r$ and $x^B_k=0$ for every nonbasic column $k$, let
$\bar c=c-A^\top(A_B^\top)^{-1}c_B$ be the reduced costs, where $c_B=(c_{B(r)})_r$, and for a
column $j$ let $d=A_B^{-1}A_j$ be its pivot column, where $A_j$ is column $j$ of $A$. A position
$r$ is a minimum-ratio leaving position for $j$ when $d_r>0$ and $\bar b_r/d_r\le\bar b_s/d_s$
for every position $s$ with $d_s>0$ (`IsLeavingIndex`).

A **Bland pivot** from a basis $B$ to a basis $B'$ is a step at which $A_B$ is invertible and
$\bar b\ge 0$ (`IsFeasibleBasis`), the entering column $j$ is the smallest nonbasic column with
$\bar c_j>0$, the leaving position $r$ is a minimum-ratio leaving position for $j$ whose
column $B(r)$ is the smallest among the columns of all minimum-ratio leaving positions for
$j$, and $B'$ puts $j$ at position $r$ and keeps $B'(s)=B(s)$ for every position $s\ne r$, so
that the set $B'$ is $(B\setminus\{B(r)\})\cup\{j\}$. Columns are compared by their indices.

Let $B_0$ be a basis with $A_{B_0}$ invertible and $A_{B_0}^{-1}b\ge 0$. Then:

1. (No basis is visited twice.) For every $k$ and every sequence of bases
   $B_0,B_1,\dots,B_k$ starting at $B_0$ in which each $B_{t+1}$ is obtained from $B_t$ by a
   Bland pivot, the sets $B_0,\dots,B_k$ of basic columns are pairwise distinct.
2. (No infinite run.) There is no infinite sequence of bases starting at $B_0$ in which each
   term is obtained from the previous one by a Bland pivot.
3. (Termination.) There are $k$ and a sequence of bases $B_0,\dots,B_k$ starting at $B_0$, each
   obtained from the previous one by a Bland pivot, such that $A_{B_k}$ is invertible,
   $A_{B_k}^{-1}b\ge 0$, and Bland's rule stops at $B_k$ in one of two ways:
   - (optimal) $\bar c_j\le 0$ for every nonbasic column $j$ of $B_k$, and the basic solution
     $x^{B_k}$ lies in $P$ and maximizes $c^\top x$ over $P$;
   - (unbounded) the smallest nonbasic column $j$ of $B_k$ with $\bar c_j>0$ has pivot column
     $d\le 0$, and $c^\top x$ is not bounded above on $P$.

The hypotheses $m\le n$ and $\operatorname{rank}A=m$ are included; both already follow from the
invertibility of $A_{B_0}$.

Sources: R. G. Bland, *New finite pivoting rules for the simplex method*, Mathematics of
Operations Research 2(2) (1977), 103–107 (Theorem 1.1); A. Schrijver, *Theory of Linear and
Integer Programming*, Wiley, 1986 (Ch. 11, §11.3). -/
public theorem_wanted bland_anti_cycling {m n : ℕ} (_hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (_hfull : A.rank = m)
    (B₀ : Fin m ↪ Fin n) (hB₀ : IsUnit (A.submatrix id B₀).det)
    (hfeas₀ : IsFeasibleBasis ((A.submatrix id B₀)⁻¹ *ᵥ b)) :
    let P : Set (Fin n → ℝ) := {x | A *ᵥ x = b ∧ 0 ≤ x}
    let bbar : (Fin m ↪ Fin n) → Fin m → ℝ := fun B => (A.submatrix id B)⁻¹ *ᵥ b
    let xB : (Fin m ↪ Fin n) → Fin n → ℝ := fun B => Function.extend B (bbar B) 0
    let cbar : (Fin m ↪ Fin n) → Fin n → ℝ := fun B =>
      c - Aᵀ *ᵥ (((A.submatrix id B)ᵀ)⁻¹ *ᵥ fun r => c (B r))
    let d : (Fin m ↪ Fin n) → Fin n → Fin m → ℝ := fun B j =>
      (A.submatrix id B)⁻¹ *ᵥ fun k => A k j
    let IsBlandEntering : (Fin m ↪ Fin n) → Fin n → Prop := fun B j =>
      j ∉ Set.range B ∧ 0 < cbar B j ∧ ∀ k, k ∉ Set.range B → 0 < cbar B k → j ≤ k
    let IsBlandLeaving : (Fin m ↪ Fin n) → Fin n → Fin m → Prop := fun B j r =>
      IsLeavingIndex (bbar B) (d B j) r ∧
        ∀ s, IsLeavingIndex (bbar B) (d B j) s → B r ≤ B s
    let IsBlandPivot : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Prop := fun B B' =>
      IsUnit (A.submatrix id B).det ∧ IsFeasibleBasis (bbar B) ∧
        ∃ j r, IsBlandEntering B j ∧ IsBlandLeaving B j r ∧ B' r = j ∧
          ∀ s, s ≠ r → B' s = B s
    (∀ (k : ℕ) (Bs : ℕ → Fin m ↪ Fin n), Bs 0 = B₀ →
        (∀ t < k, IsBlandPivot (Bs t) (Bs (t + 1))) →
        ∀ s ≤ k, ∀ t ≤ k, Set.range (Bs s) = Set.range (Bs t) → s = t) ∧
      (¬∃ Bs : ℕ → Fin m ↪ Fin n, Bs 0 = B₀ ∧ ∀ t, IsBlandPivot (Bs t) (Bs (t + 1))) ∧
      ∃ (k : ℕ) (Bs : ℕ → Fin m ↪ Fin n), Bs 0 = B₀ ∧
        (∀ t < k, IsBlandPivot (Bs t) (Bs (t + 1))) ∧
        IsUnit (A.submatrix id (Bs k)).det ∧ IsFeasibleBasis (bbar (Bs k)) ∧
        (((∀ j, j ∉ Set.range (Bs k) → cbar (Bs k) j ≤ 0) ∧
            xB (Bs k) ∈ P ∧ IsMaxOn (fun x => c ⬝ᵥ x) P (xB (Bs k))) ∨
          ∃ j, IsBlandEntering (Bs k) j ∧ d (Bs k) j ≤ 0 ∧
            ¬BddAbove ((fun x => c ⬝ᵥ x) '' P))

end MathlibExt.Analysis.Convex.LPSimplex
