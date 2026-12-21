/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Analysis.Convex.LinearProgrammingBasic
public import MathlibExt.Analysis.Convex.LinearProgrammingSimplexCriteria

/-!
# Simplex dictionaries

Split each row and the objective into their basic and nonbasic parts. The same split that
solves for the basic variables shows that a kernel vector supported on the basis vanishes.
For the exchange, apply the pivot criterion to each minimizer of the ratio test.

The namespace and the explicit size and rank hypotheses of `simplexDictionary` are retained
from the target statement. The embedding already implies `m ≤ n`, and its invertible minor
implies full row rank. The dictionary identities themselves need only `A *ᵥ x = b`, not `0 ≤ x`.
-/

@[expose] public section

open Matrix MathlibExt.Analysis.Convex

namespace MathlibExt.Combinatorics.SimplexDictionaryWanted

/-- A basis is feasible when all of its basic coordinates are nonnegative. -/
def IsFeasibleBasis {m : ℕ} (bbar : Fin m → ℝ) : Prop :=
  0 ≤ bbar

/-- A basis is nondegenerate when all of its basic coordinates are strictly positive. -/
def IsNondegenerateBasis {m : ℕ} (bbar : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, 0 < bbar i

/-- For basic coordinates $\bar b$ and pivot column $d$, row $i$ is a leaving index if and only if
$d_i>0$ and $\bar b_i/d_i\leq\bar b_k/d_k$ for every row $k$ with $d_k>0$. Ties are allowed. -/
def IsLeavingIndex {m : ℕ} (bbar d : Fin m → ℝ) (i : Fin m) : Prop :=
  0 < d i ∧ ∀ k : Fin m, 0 < d k → bbar i / d i ≤ bbar k / d k

/-- **Simplex dictionary, reduced costs, and pivot step.** The dictionary of a basis for the
standard-form program maximizing `c ⬝ᵥ x` subject to `A *ᵥ x = b` and `0 ≤ x` consists of the basic
coordinates, the basic solution, and the reduced costs, returned in that order. Write $M=A_B$ and
let $N$ be the nonbasic indices. The components are $\bar b=M^{-1}b$, the basic solution $x^B$ with
$x^B_B=\bar b$ and $x^B_N=0$, and the reduced costs $r=c-A^\top(M^\top)^{-1}c_B$, with $r_B=0$. The
basic solution satisfies $Ax^B=b$, and no nonzero vector in the kernel of $A$ is supported on the
support of $x^B$.

The embedding `B` enumerates exactly `m` distinct basic columns, and `hB` requires their square
submatrix to be invertible. The nonbasis is the complement of their set. Feasibility means
nonnegative basic coordinates; nondegeneracy means strictly positive basic coordinates. For every
feasible $x$, $x_B=\bar b-M^{-1}A_Nx_N$ and $c^\top x=c_B^\top\bar b+r_N^\top x_N$. At a feasible
basis, an entering nonbasic index with positive reduced cost admits a minimum-ratio leaving index
whenever its pivot column has a positive coordinate. Every such leaving index specifies an
invertible exchanged basis and a nonnegative step, which may be zero. Ties are allowed, and
nondegeneracy is not required for a pivot.

Sources: A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986,
Ch. 11, §11.1; V. Chvátal, *Linear Programming*, W. H. Freeman, 1983, Chs. 2–3,
pp. 13–38; D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*,
Athena Scientific, 1997, §§3.2–3.3. -/
noncomputable def simplexDictionary
    (m n : ℕ) (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (hfull : A.rank = m)
    (B : Fin m ↪ Fin n) (hB : IsUnit (A.submatrix id B).det) :
    let basis := Finset.univ.map B
    let nonbasis := basisᶜ
    let N := ↥nonbasis
    let M := A.submatrix id B
    let AN : Matrix (Fin m) N ℝ := A.submatrix id Subtype.val
    let cB : Fin m → ℝ := fun i => c (B i)
    let cN : N → ℝ := fun j => c j
    {data : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) //
      let bbar := data.1
      let xB := data.2.1
      let reduced := data.2.2
      let cbar : N → ℝ := fun j => reduced j
      basis.card = m ∧
        (∀ k : Fin n, k ∈ nonbasis ↔ k ∉ basis) ∧
        bbar = M⁻¹ *ᵥ b ∧
        (∀ i : Fin m, xB (B i) = bbar i) ∧
        (∀ j : N, xB j = 0) ∧
        A *ᵥ xB = b ∧
        MathlibExt.Analysis.Convex.LPBasic.IsBasicPt (Matrix.mulVecLin A) xB ∧
        (0 ≤ xB ↔ IsFeasibleBasis bbar) ∧
        (IsNondegenerateBasis bbar ↔ ∀ i : Fin m, 0 < xB (B i)) ∧
        cbar = cN - ANᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ cB) ∧
        reduced = c - Aᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ cB) ∧
        (∀ i : Fin m, reduced (B i) = 0) ∧
        (∀ x : Fin n → ℝ, A *ᵥ x = b → 0 ≤ x →
          let xN : N → ℝ := fun j => x j
          (fun i : Fin m => x (B i)) = bbar - M⁻¹ *ᵥ (AN *ᵥ xN) ∧
            c ⬝ᵥ x = cB ⬝ᵥ bbar + cbar ⬝ᵥ xN) ∧
        (IsFeasibleBasis bbar → ∀ j : N, 0 < cbar j →
          let d := M⁻¹ *ᵥ (fun k : Fin m => A k j)
          (∃ k : Fin m, 0 < d k) →
            (∃ i : Fin m, IsLeavingIndex bbar d i) ∧
            (∀ i : Fin m, IsLeavingIndex bbar d i →
              let θ := bbar i / d i
              0 ≤ θ ∧
                ∃ B' : Fin m ↪ Fin n, B' i = j ∧
                  (∀ k : Fin m, k ≠ i → B' k = B k) ∧
                  Finset.univ.map B' = insert (j : Fin n) (basis.erase (B i)) ∧
                  IsUnit (A.submatrix id B').det))} := by
  -- Keep the named size and rank assumptions, already implied by the choice of basis.
  have _ := hmn
  have _ := hfull
  intro basis nonbasis N M AN cB cN
  let bbar := M⁻¹ *ᵥ b
  let xB : Fin n → ℝ := Function.extend B bbar 0
  let y := (Mᵀ)⁻¹ *ᵥ cB
  let reduced := c - Aᵀ *ᵥ y
  refine ⟨(bbar, xB, reduced), ?_⟩
  have hsplit (v x : Fin n → ℝ) : v ⬝ᵥ x =
      (fun i => v (B i)) ⬝ᵥ (fun i => x (B i)) + (fun j : N => v j) ⬝ᵥ (fun j : N => x j) := by
    unfold dotProduct
    rw [← Finset.sum_add_sum_compl basis, Finset.sum_map]
    exact congrArg (_ + ·) (Finset.sum_attach nonbasis (fun j => v j * x j)).symm
  have hAx (x : Fin n → ℝ) : A *ᵥ x =
      M *ᵥ (fun i => x (B i)) + AN *ᵥ (fun j : N => x j) := by
    funext k
    exact hsplit (fun j => A k j) x
  have hsolve (x : Fin n → ℝ) : (fun i => x (B i)) =
      M⁻¹ *ᵥ (A *ᵥ x) - M⁻¹ *ᵥ (AN *ᵥ fun j : N => x j) := by
    rw [hAx, mulVec_add, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul M hB, one_mulVec]
  have hon (i : Fin m) : xB (B i) = bbar i := B.injective.extend_apply bbar 0 i
  have hoff (j : N) : xB j = 0 := by
    have hj : ¬∃ i, B i = j := by
      rintro ⟨i, hi⟩
      exact Finset.mem_compl.mp j.property (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    exact Function.extend_apply' _ _ _ hj
  refine ⟨by simp [basis], fun _ => Finset.mem_compl, rfl, hon, hoff, ?_, ?_, ?_, ?_,
    rfl, rfl, ?_, ?_, ?_⟩
  · have hxN : (fun j : N => xB j) = 0 := funext hoff
    rw [hAx, funext hon, hxN, mulVec_zero, add_zero]
    unfold bbar
    rw [mulVec_mulVec, mul_nonsing_inv M hB, one_mulVec]
  · intro z hz hsupp
    have hzN : (fun j : N => z j) = 0 := funext fun j => hsupp j (hoff j)
    have hzB := hsolve z
    rw [mulVecLin_apply] at hz
    rw [hz, hzN, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero] at hzB
    funext k
    by_cases hk : k ∈ basis
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk
      exact congrFun hzB i
    · exact congrFun hzN ⟨k, Finset.mem_compl.mpr hk⟩
  · change 0 ≤ xB ↔ 0 ≤ bbar
    constructor
    · intro hx i
      rw [← hon i]
      exact hx (B i)
    · intro hb k
      by_cases hk : k ∈ basis
      · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk
        rw [hon]
        exact hb i
      · exact le_of_eq (hoff ⟨k, Finset.mem_compl.mpr hk⟩).symm
  · simp only [IsNondegenerateBasis, hon]
  · intro i
    have hy : Mᵀ *ᵥ y = cB := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose M hB), one_mulVec]
    exact sub_eq_zero.mpr (congrFun hy i).symm
  · intro x hx _hx0 xN
    have hbasic := hsolve x
    rw [hx] at hbasic
    refine ⟨hbasic, ?_⟩
    change c ⬝ᵥ x = cB ⬝ᵥ bbar + (cN - ANᵀ *ᵥ y) ⬝ᵥ xN
    rw [hsplit, hbasic, dotProduct_sub, sub_dotProduct]
    have hcost : cB ⬝ᵥ M⁻¹ *ᵥ (AN *ᵥ xN) = (ANᵀ *ᵥ y) ⬝ᵥ xN := by
      simp only [y, ← transpose_nonsing_inv, mulVec_transpose, dotProduct_mulVec]
    rw [hcost, sub_add_eq_add_sub, add_sub_assoc]
  · intro hb j hj d hd
    constructor
    · let s := Finset.univ.filter fun k => 0 < d k
      have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hd
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun k => bbar k / d k) hs
      exact ⟨i, (Finset.mem_filter.mp hi).2, fun k hk => hmin k (by simp [s, hk])⟩
    · intro i hi θ
      refine ⟨div_nonneg (hb i) hi.1.le, ?_⟩
      obtain ⟨B', heq, hkeep, himage, hunit, -⟩ :=
        (LPSimplex.simplex_optimality_unboundedness_improvement_criteria A b c B hB hb).2.2
          j j.property hj i hi.1 hi.2
      exact ⟨B', heq, hkeep, himage, hunit⟩

end MathlibExt.Combinatorics.SimplexDictionaryWanted
