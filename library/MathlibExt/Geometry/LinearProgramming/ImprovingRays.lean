/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.LinearProgramming
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Improving rays for a primal and dual linear program

`ImprovingRays.both` gives a direction of strict improvement on the feasible side of an
inequality-form pair when the other side is infeasible.
-/

open Matrix MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

namespace ImprovingRays

variable {m n : ℕ}

private lemma certificate_of_empty (P : LinearProgram n m) (h : P.feasible = ∅) :
    ∃ y, 0 ≤ y ∧ 0 ≤ P.Aᵀ *ᵥ y ∧ P.b ⬝ᵥ y < 0 := by
  by_contra! hnonneg
  obtain ⟨x, hx, hAx⟩ := (Matrix.exists_nonneg_mulVec_le_iff P.A P.b).mpr hnonneg
  exact Set.not_nonempty_iff_eq_empty.mpr h ⟨x, hAx, hx⟩

private lemma mem_feasible_add_smul (P : LinearProgram n m) {u x : Fin n → ℝ} {t : ℝ}
    (hu : 0 ≤ u) (hAu : P.A *ᵥ u ≤ 0) (hx : x ∈ P.feasible) (ht : 0 ≤ t) :
    x + t • u ∈ P.feasible := by
  refine ⟨?_, add_nonneg hx.2 (smul_nonneg ht hu)⟩
  rw [mulVec_add, mulVec_smul]
  exact (add_le_of_nonpos_right (smul_nonpos_of_nonneg_of_nonpos ht hAu)).trans hx.1

/-- **Improving rays when one linear program is infeasible.** For a real $m$ by $n$ matrix
$A$, maximize $c^T x$ over $P$ given by $Ax \le b$, $x \ge 0$. The program with data
$(-b,-c,-A^T)$ has feasible region $D$ given by $A^T y \ge c$, $y \ge 0$. On $D$ the
objective to minimize is $b^T y$. All vector inequalities are componentwise.

If $P$ is empty and $D$ is nonempty, some $v \ge 0$ satisfies $A^T v \ge 0$ and $b^T v < 0$.
For every $y \in D$ and $t \ge 0$, $y+tv$ lies in $D$ with value $b^T y + t b^T v$.
If $D$ is empty and $P$ is nonempty, some $u \ge 0$ satisfies $Au \le 0$ and $c^T u > 0$.
For every $x \in P$ and $t \ge 0$, $x+tu$ lies in $P$ with value $c^T x + t c^T u$.
Nonemptiness ensures there is a starting point, but the direction does not depend on it.

Source: [D. P. Williamson, *Mathematical Programming I, Lecture 7* (Theorems 1–2, p. 7-1,
and proof of Theorem 3, Cases 1–2, p. 7-3)][williamson2008orie6300lecture7] (not read; unverified).

Source: [A. Schrijver, *A Course in Combinatorial Optimization* (§2.3, Corollary 2.5a,
pp. 31–32)][schrijver2017course] (not read; unverified). -/
public theorem both (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    let P : LinearProgram n m := ⟨c, b, A⟩
    let D : LinearProgram m n := ⟨-b, -c, -Aᵀ⟩
    (∀ y, y ∈ D.feasible ↔ c ≤ Aᵀ *ᵥ y ∧ 0 ≤ y) ∧
    (P.feasible = ∅ → D.feasible.Nonempty → ∃ v, 0 ≤ v ∧ 0 ≤ Aᵀ *ᵥ v ∧ b ⬝ᵥ v < 0 ∧
      ∀ y ∈ D.feasible, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ D.feasible ∧
        b ⬝ᵥ (y + t • v) = b ⬝ᵥ y + t * (b ⬝ᵥ v)) ∧
    (D.feasible = ∅ → P.feasible.Nonempty → ∃ u, 0 ≤ u ∧ A *ᵥ u ≤ 0 ∧ 0 < c ⬝ᵥ u ∧
      ∀ x ∈ P.feasible, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ P.feasible ∧
        c ⬝ᵥ (x + t • u) = c ⬝ᵥ x + t * (c ⬝ᵥ u)) := by
  intro P D
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ((-Aᵀ) *ᵥ y ≤ -c ∧ 0 ≤ y) ↔ _
    rw [neg_mulVec, neg_le_neg_iff]
  · intro hP _hD
    obtain ⟨v, hv, hAv, hb⟩ := certificate_of_empty P hP
    refine ⟨v, hv, hAv, hb, ?_⟩
    intro y hy t ht
    refine ⟨mem_feasible_add_smul D hv ?_ hy ht, ?_⟩
    · change (-Aᵀ) *ᵥ v ≤ 0
      rwa [neg_mulVec, neg_nonpos]
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  · intro hD _hP
    obtain ⟨u, hu, hAu, hc⟩ := certificate_of_empty D hD
    change 0 ≤ (-Aᵀ)ᵀ *ᵥ u at hAu
    rw [transpose_neg, transpose_transpose, neg_mulVec, neg_nonneg] at hAu
    change (-c) ⬝ᵥ u < 0 at hc
    rw [neg_dotProduct, neg_lt_zero] at hc
    refine ⟨u, hu, hAu, hc, ?_⟩
    intro x hx t ht
    refine ⟨mem_feasible_add_smul P hu hAu hx ht, ?_⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

end ImprovingRays
