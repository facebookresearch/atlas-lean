/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import MathlibExt.Analysis.Convex.LinearProgrammingCertificate
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Reciprocal linear programs for positive matrix games

The variables in the two unit-bound programs are nonnegative vectors, not mixed strategies.
Their optimal coordinate sums agree, and dividing each vector by that sum gives the players'
strategies.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf), lecture notes of 8 September 2016, §7.4, Theorem 7.4, pp. 185–187.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PositiveGameReciprocalLP

open Matrix Convexity ZeroSumOptimal ZeroSumLP

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- **Column optimum.** The vector $x$ maximizes $\sum_j x_j$ subject to $x\ge 0$ and $Ax\le 1$,
with both inequalities taken coordinatewise.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf), lecture notes of 8 September 2016, §7.4, Theorem 7.4, pp. 185–187. -/
def IsColumnOptimum (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  0 ≤ x ∧ A *ᵥ x ≤ 1 ∧ ∀ x' : Fin n → ℝ, 0 ≤ x' → A *ᵥ x' ≤ 1 → ∑ j, x' j ≤ ∑ j, x j

/-- **Row optimum.** The vector $y$ minimizes $\sum_i y_i$ subject to $y\ge 0$ and $A^\top y\ge 1$,
with both inequalities taken coordinatewise.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf), lecture notes of 8 September 2016, §7.4, Theorem 7.4, pp. 185–187. -/
def IsRowOptimum (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Prop :=
  0 ≤ y ∧ 1 ≤ Aᵀ *ᵥ y ∧ ∀ y' : Fin m → ℝ, 0 ≤ y' → 1 ≤ Aᵀ *ᵥ y' → ∑ i, y i ≤ ∑ i, y' i

private theorem exists_optima (hm : 0 < m) (hA : ∀ i j, 0 < A i j) :
    ∃ x y, IsColumnOptimum A x ∧ IsRowOptimum A y ∧ ∑ j, x j = ∑ i, y i := by
  let i : Fin m := ⟨0, hm⟩
  have hb : ∃ M : ℝ, ∀ x : Fin n → ℝ, 0 ≤ x → A *ᵥ x ≤ 1 → (1 : Fin n → ℝ) ⬝ᵥ x ≤ M := by
    refine ⟨∑ j, 1 / A i j, ?_⟩
    intro x hx hAx
    simp only [dotProduct, Pi.one_apply, one_mul]
    refine Finset.sum_le_sum fun j _ => (le_div_iff₀ (hA i j)).2 ?_
    rw [mul_comm]
    exact (Finset.single_le_sum (f := fun k => A i k * x k)
      (fun k _ => mul_nonneg (hA i k).le (hx k)) (Finset.mem_univ j)).trans (hAx i)
  obtain ⟨x, y, hx, hAx, hy, hAy, heq⟩ :=
    Analysis.Convex.LPDuality.strong_linear_programming_duality A 1 1
      ⟨0, fun _ => le_rfl, by simp⟩ hb
  obtain ⟨hmax, hmin⟩ := Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal
    A 1 1 hx hAx hy hAy heq
  simp only [dotProduct, Pi.one_apply, one_mul] at heq hmax hmin
  exact ⟨x, y, ⟨hx, hAx, hmax⟩, ⟨hy, hAy, hmin⟩, heq⟩

private theorem row_sum_pos (hn : 0 < n) {y : Fin m → ℝ} (hy : IsRowOptimum A y) :
    0 < ∑ i, y i := by
  by_contra! h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy.1 i)).1
    (le_antisymm h (Finset.sum_nonneg fun i _ => hy.1 i))
  have hy0 : y = 0 := funext fun i => hz i (Finset.mem_univ i)
  have hcol : (1 : ℝ) ≤ (Aᵀ *ᵥ y) ⟨0, hn⟩ := hy.2.1 _
  norm_num [hy0] at hcol

private theorem exists_scaled_strategy {k : ℕ} (w : Fin k → ℝ) (hw : 0 ≤ w)
    {s : ℝ} (hs : 0 < s) (ht : ∑ i, w i = s) :
    ∃ p : StdSimplex ℝ (Fin k), ⇑p.weights = s⁻¹ • w := by
  let f := Finsupp.equivFunOnFinite.symm (s⁻¹ • w)
  refine ⟨⟨f, fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hw i), ?_⟩, rfl⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change ∑ i, s⁻¹ * w i = 1
  rw [← Finset.mul_sum, ht, inv_mul_cancel₀ hs.ne']

/-- **Reciprocal normalization for positive matrix games.** Let $A$ be a real matrix with positive
entries and at least one row and column. Both the column program $\max\{\sum_j x_j:x\ge0,Ax\le1\}$
and the row program $\min\{\sum_i y_i:y\ge0,A^\top y\ge1\}$ attain their optima.
Every column maximizer $x$ and row minimizer $y$ have the same positive sum
$s=\sum_j x_j=\sum_i y_i$. The game has value $1/s$, and $p=y/s$ and $q=x/s$
are respectively maximin and minimax mixed strategies forming a Nash equilibrium.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf), lecture notes of 8 September 2016, §7.4, Theorem 7.4, pp. 185–187. -/
theorem positive_game_reciprocal_lp (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 < A i j) :
    (∃ x y, IsColumnOptimum A x ∧ IsRowOptimum A y) ∧
      ∀ x y, IsColumnOptimum A x → IsRowOptimum A y →
        (∑ j, x j) = ∑ i, y i ∧ 0 < ∑ j, x j ∧ matrixGameValue A = (∑ j, x j)⁻¹ ∧
        ∃ (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)),
          (∀ i, p.weights i = y i / ∑ j, x j) ∧ (∀ j, q.weights j = x j / ∑ k, x k) ∧
          IsMaximinStrategy A p ∧ IsMinimaxStrategy A q ∧
          MixedNashExistence.IsMixedNash (zeroSumPayoffs A) (zeroSumProfile p q) := by
  obtain ⟨x₀, y₀, hx₀, hy₀, heq₀⟩ := exists_optima hm hA
  refine ⟨⟨x₀, y₀, hx₀, hy₀⟩, ?_⟩
  intro x y hx hy
  let s := ∑ j, x j
  have heq : s = ∑ i, y i := calc
    s = ∑ j, x₀ j := le_antisymm (hx₀.2.2 x hx.1 hx.2.1) (hx.2.2 x₀ hx₀.1 hx₀.2.1)
    _ = ∑ i, y₀ i := heq₀
    _ = ∑ i, y i := le_antisymm (hy₀.2.2 y hy.1 hy.2.1) (hy.2.2 y₀ hy₀.1 hy₀.2.1)
  have hs : 0 < s := heq ▸ row_sum_pos hn hy
  obtain ⟨p, hp⟩ := exists_scaled_strategy y hy.1 hs heq.symm
  obtain ⟨q, hq⟩ := exists_scaled_strategy x hx.1 hs rfl
  have hpBound (j) : s⁻¹ ≤ (p.weights ᵥ* A) j := by
    rw [hp, smul_vecMul, ← mulVec_transpose]
    simpa using mul_le_mul_of_nonneg_left (hy.2.1 j) (inv_nonneg.mpr hs.le)
  have hqBound (i) : (A *ᵥ q.weights) i ≤ s⁻¹ := by
    rw [hq, mulVec_smul]
    simpa using mul_le_mul_of_nonneg_left (hx.2.1 i) (inv_nonneg.mpr hs.le)
  obtain ⟨hval, hmax, hmin⟩ := matrixGameValue_eq_of_certificate p q hpBound hqBound
  refine ⟨heq, hs, hval, p, q, ?_, ?_, hmax, hmin,
    matrixGame_isMixedNash_of_optimal hm hn hmax hmin⟩
  · intro i
    simpa [s, div_eq_inv_mul] using congrFun hp i
  · intro j
    simpa [s, div_eq_inv_mul] using congrFun hq j

end MathlibExt.GameTheory.PositiveGameReciprocalLP
