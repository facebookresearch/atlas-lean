/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

@[expose] public section

/-!
# Weak infeasibility and nonzero duality gaps in semidefinite programming

Two explicit semidefinite programs show that closedness of `𝒜(𝒦)` in conic Farkas' lemma and
Slater's condition in conic strong duality cannot be dropped:

* the `2 × 2` system `X ⪰ 0`, `x₁₁ = 0`, `2 x₁₂ = 1` is infeasible (`not_exists_feasible`),
  `b = (0, 1)` lies in the closure of `𝒜(𝕊²₊)` but not in `𝒜(𝕊²₊)` (`mem_closure_not_mem_image`,
  via the matrices `approxFeasible ε`), and it has no strong Farkas certificate
  (`not_exists_farkas`): every `y` with `−𝒜^* y ⪰ 0` has `⟨b, y⟩ = 0`;
* the `3 × 3` program `min X₂₂` subject to `X ⪰ 0`, `X₁₁ = 0`, `X₂₂ + 2 X₁₃ = 1` has attained
  primal value `1` and attained dual value `0` (`duality_gap`), and no feasible point is positive
  definite (`not_posDef_of_primalFeasible`).

Matrices are indexed from `0` in Lean, so the page's entry `x_{ij}` is `X (i - 1) (j - 1)`.

## References

* M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
  infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
  Example 1, (1.1)–(1.4), read in arXiv:1507.00290 (version of March 26, 2022): the `2 × 2`
  example, with right-hand side `(0, −1)`; the sign here differs by conjugation with
  `diag(1, −1)`.
* L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95, §3.1,
  the first example after (33), p. 65: the `3 × 3` gap, in other coordinates.
* G. Pataki, "Strong duality in conic linear programming: facial reduction and extended duals",
  in Computational and Analytical Mathematics, Springer (2013): background on constraint
  qualifications; its §2 example has a zero gap with an unattained dual infimum, not this one.
-/

open Matrix Set Filter
open scoped Topology

namespace MathlibExt.Analysis.Convex.SDPPathology

/-- In a real positive semidefinite matrix, a zero diagonal entry `A j j = 0` forces the whole
column `j` to vanish: `A i j = 0` for every `i`.

Derived here, from `Matrix.PosSemidef.dotProduct_mulVec_zero_iff` at the basis vector `e_j`. -/
theorem apply_eq_zero_of_diag_eq_zero {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {j : n} (hjj : A j j = 0) (i : n) : A i j = 0 := by
  classical
  have := Fintype.ofFinite n
  have h0 : star (Pi.single j 1 : n → ℝ) ⬝ᵥ A *ᵥ Pi.single j 1 = 0 := by
    simp [mulVec_single, hjj]
  have := congrFun (hA.dotProduct_mulVec_zero_iff.mp h0) i
  simpa [mulVec_single] using this

/-- In a real positive semidefinite matrix, a zero diagonal entry `A j j = 0` forces the whole
row `j` to vanish.

Derived here, from `apply_eq_zero_of_diag_eq_zero` and symmetry. -/
theorem apply_eq_zero_of_diag_eq_zero' {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {j : n} (hjj : A j j = 0) (i : n) : A j i = 0 := by
  have hsym : A j i = A i j := by simpa using (hA.1.apply j i).symm
  rw [hsym]; exact apply_eq_zero_of_diag_eq_zero hA hjj i

/-! ### The weakly infeasible `2 × 2` system -/

/-- The constraint map `𝒜(X) = (x₁₁, 2 x₁₂)` of the system `x₁₁ = 0`, `2 x₁₂ = 1`.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
def constraintMap (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ := (X 0 0, 2 * X 0 1)

/-- The adjoint `𝒜^* y = [[y₁, y₂], [y₂, 0]]` of `constraintMap` for the trace inner product.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
def adjointMap (y : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![y.1, y.2; y.2, 0]

/-- `𝒜^*` is the adjoint of `𝒜` for the trace inner product on symmetric matrices:
`⟨𝒜 X, y⟩ = ∑ᵢⱼ Xᵢⱼ (𝒜^* y)ᵢⱼ`.

Derived here. -/
theorem inner_constraintMap {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) (y : ℝ × ℝ) :
    (constraintMap X).1 * y.1 + (constraintMap X).2 * y.2 =
      ∑ i, ∑ j, X i j * adjointMap y i j := by
  have h10 : X 1 0 = X 0 1 := (hX.apply 1 0).symm
  simp [constraintMap, adjointMap, Fin.sum_univ_two, h10]
  ring

/-- **The system is infeasible.** No positive semidefinite `X` has `x₁₁ = 0` and `2 x₁₂ = 1`.

Derived here: `x₁₁ = 0` forces `x₁₂ = 0`.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
theorem not_exists_feasible :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosSemidef ∧ constraintMap X = (0, 1) := by
  rintro ⟨X, hX, hA⟩
  simp only [constraintMap, Prod.mk.injEq] at hA
  have := apply_eq_zero_of_diag_eq_zero' hX hA.1 1
  linarith [hA.2]

/-- The approximately feasible matrices `X_ε = [[ε, 1/2], [1/2, 1/(4ε)]]`.

Derived here for this sign convention (the rank-one matrices approaching the system). -/
noncomputable def approxFeasible (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ε, 1 / 2; 1 / 2, 1 / (4 * ε)]

/-- For `ε > 0`, `X_ε` is positive semidefinite with `𝒜(X_ε) = (ε, 1)`.

Derived here: `4ε · x^T X_ε x = (2ε x₁ + x₂)²`. -/
theorem approxFeasible_spec {ε : ℝ} (hε : 0 < ε) :
    (approxFeasible ε).PosSemidef ∧ constraintMap (approxFeasible ε) = (ε, 1) := by
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [approxFeasible]
  · simp only [dotProduct, Pi.star_apply, star_trivial, mulVec, approxFeasible, one_div,
      _root_.mul_inv_rev, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
      cons_val_zero, cons_val_one]
    have h : 0 ≤ (2 * ε * x 0 + x 1) ^ 2 / (4 * ε) := by positivity
    convert h using 1
    field_simp
    ring
  · simp [constraintMap, approxFeasible]

/-- **Weak infeasibility.** `b = (0, 1)` lies in the closure of `𝒜(𝕊²₊)` but not in `𝒜(𝕊²₊)`.

Derived here: `𝒜(X_ε) = (ε, 1) → (0, 1)` as `ε → 0⁺`.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
theorem mem_closure_not_mem_image :
    ((0 : ℝ), (1 : ℝ)) ∈ closure (constraintMap '' {X | X.PosSemidef}) ∧
      ((0 : ℝ), (1 : ℝ)) ∉ constraintMap '' {X | X.PosSemidef} := by
  refine ⟨?_, fun ⟨X, hX, hA⟩ => not_exists_feasible ⟨X, hX, hA⟩⟩
  have ht : Tendsto (fun ε : ℝ => (ε, (1 : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ), (1 : ℝ))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).prodMk_nhds
      tendsto_const_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact ⟨approxFeasible ε, (approxFeasible_spec hε).1, (approxFeasible_spec hε).2⟩

/-- **No strong Farkas certificate.** Every `y` with `−𝒜^* y` positive semidefinite has
`⟨b, y⟩ = y₂ = 0`; so no `y` has `−𝒜^* y ⪰ 0` and `⟨b, y⟩ > 0`.

Derived here: the `(2, 2)` entry of `−𝒜^* y` is `0`, forcing its off-diagonal entry `−y₂` to vanish.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
theorem farkas_value_eq_zero {y : ℝ × ℝ} (hy : (-adjointMap y).PosSemidef) :
    0 * y.1 + 1 * y.2 = 0 := by
  have := apply_eq_zero_of_diag_eq_zero hy (j := 1) (by simp [adjointMap]) 0
  simp [adjointMap] at this
  simp [this]

/-- No strong Farkas certificate exists for the weakly infeasible system.

Derived here, from `farkas_value_eq_zero`.

Source: M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak
infeasibility in conic linear programming", Mathematical Programming 167 (2018), 435–480,
Example 1, (1.1) with `α = 0` (read in arXiv:1507.00290, version of March 26, 2022), which has
right-hand side `(0, −1)`; conjugating by `diag(1, −1)` flips the off-diagonal sign and gives
this system. -/
theorem not_exists_farkas :
    ¬ ∃ y : ℝ × ℝ, (-adjointMap y).PosSemidef ∧ 0 < 0 * y.1 + 1 * y.2 := by
  rintro ⟨y, hy, hpos⟩
  rw [farkas_value_eq_zero hy] at hpos
  exact lt_irrefl _ hpos

/-! ### The `3 × 3` program with a nonzero duality gap -/

/-- The primal feasible set: `X ⪰ 0`, `X₁₁ = 0` and `X₂₂ + 2 X₁₃ = 1`.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
def PrimalFeasible (X : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  X.PosSemidef ∧ X 0 0 = 0 ∧ X 1 1 + 2 * X 0 2 = 1

/-- The dual slack `S(y) = C − y₁ A₁ − y₂ A₂ = [[−y₁, 0, −y₂], [0, 1 − y₂, 0], [−y₂, 0, 0]]` for
the objective `C = E₂₂` and the constraints `A₁ = E₁₁`, `A₂ = E₂₂ + E₁₃ + E₃₁`.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
def dualSlack (y : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-y.1, 0, -y.2; 0, 1 - y.2, 0; -y.2, 0, 0]

/-- The dual slack is `C − y₁ A₁ − y₂ A₂`.

Derived here. -/
theorem dualSlack_eq (y : ℝ × ℝ) :
    dualSlack y = !![0, 0, 0; 0, 1, 0; 0, 0, 0] - y.1 • !![1, 0, 0; 0, 0, 0; 0, 0, 0] -
      y.2 • !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dualSlack]

/-- For a symmetric `X`, the trace inner products with `C`, `A₁`, `A₂` are `X₂₂`, `X₁₁` and
`X₂₂ + 2 X₁₃`.

Derived here. -/
theorem inner_data {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsSymm) :
    (∑ i, ∑ j, X i j * !![(0 : ℝ), 0, 0; 0, 1, 0; 0, 0, 0] i j) = X 1 1 ∧
      (∑ i, ∑ j, X i j * !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0] i j) = X 0 0 ∧
      (∑ i, ∑ j, X i j * !![(0 : ℝ), 0, 1; 0, 1, 0; 1, 0, 0] i j) = X 1 1 + 2 * X 0 2 := by
  have h20 : X 2 0 = X 0 2 := (hX.apply 2 0).symm
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, h20]
  ring

/-- **The primal value is one.** Every primal feasible `X` has `X₂₂ = 1`, and `diag(0, 1, 0)` is
feasible; so the primal optimal value `p* = 1` is attained.

Derived here: `X₁₁ = 0` forces `X₁₃ = 0`.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
theorem primal_isLeast :
    IsLeast {v : ℝ | ∃ X, PrimalFeasible X ∧ X 1 1 = v} 1 := by
  refine ⟨⟨!![0, 0, 0; 0, 1, 0; 0, 0, 0], ⟨?_, by simp, by simp⟩, by simp⟩, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have e : star x ⬝ᵥ (!![(0 : ℝ), 0, 0; 0, 1, 0; 0, 0, 0] *ᵥ x) = x 1 * x 1 := by
        simp [dotProduct, mulVec, Fin.sum_univ_three]
      rw [e]; exact mul_self_nonneg _
  · rintro v ⟨X, ⟨hX, h00, h1⟩, rfl⟩
    have := apply_eq_zero_of_diag_eq_zero' hX h00 2
    linarith

/-- **The dual value is zero.** Every `y` with `S(y) ⪰ 0` has `y₂ = 0`, and `y = (0, 0)` is
feasible; so the dual optimal value `d* = 0` is attained.

Derived here: `S(y)₃₃ = 0` forces `S(y)₁₃ = −y₂ = 0`.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
theorem dual_isGreatest :
    IsGreatest {v : ℝ | ∃ y : ℝ × ℝ, (dualSlack y).PosSemidef ∧ y.2 = v} 0 := by
  refine ⟨⟨(0, 0), ?_, rfl⟩, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [dualSlack]
    · have e : star x ⬝ᵥ (dualSlack (0, 0) *ᵥ x) = x 1 * x 1 := by
        simp [dualSlack, dotProduct, mulVec, Fin.sum_univ_three]
      rw [e]; exact mul_self_nonneg _
  · rintro v ⟨y, hy, rfl⟩
    have := apply_eq_zero_of_diag_eq_zero hy (j := 2) (by simp [dualSlack]) 0
    simp [dualSlack] at this
    linarith

/-- **A nonzero finite duality gap.** The program is primal and dual feasible with attained
optimal values `p* = 1` and `d* = 0`, so `d* < p*`.

Derived here, from `primal_isLeast` and `dual_isGreatest`.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
theorem duality_gap :
    IsLeast {v : ℝ | ∃ X, PrimalFeasible X ∧ X 1 1 = v} 1 ∧
      IsGreatest {v : ℝ | ∃ y : ℝ × ℝ, (dualSlack y).PosSemidef ∧ y.2 = v} 0 ∧ (0 : ℝ) < 1 :=
  ⟨primal_isLeast, dual_isGreatest, one_pos⟩

/-- **Slater's condition fails.** No primal feasible `X` is positive definite, since `X₁₁ = 0`.

Derived here.

Source: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38 (1996), 49–95,
§3.1, the first example after (33), p. 65, which minimizes `x₁` subject to
`[[0, x₁, 0], [x₁, x₂, 0], [0, 0, 1 + x₁]] ⪰ 0` with `p* = 0`, `d* = −1`; permuting the coordinates
to `(2, 3, 1)` and writing `y₁ = −x₂`, `y₂ = −x₁` turns it into the slack problem here, with the
primal and dual roles exchanged and the same gap. -/
theorem not_posDef_of_primalFeasible {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : PrimalFeasible X) :
    ¬ X.PosDef := fun h => by
  have := h.diag_pos (i := 0)
  rw [hX.2.1] at this
  exact lt_irrefl _ this

end MathlibExt.Analysis.Convex.SDPPathology
