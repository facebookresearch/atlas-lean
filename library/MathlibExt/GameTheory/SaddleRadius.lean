/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.SaddlePoint
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# The distance to a pure saddle in a finite zero-sum game

When the greatest row minimum is smaller than the least column maximum, there is no pure saddle.
Their gap also measures how far the matrix lies from having one. Each entry may be perturbed
separately in either direction; the bound is on the largest absolute change, not the total change.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.SaddleRadius

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private def rowFloor (A : I → J → ℝ) (i : I) := univ.inf' univ_nonempty (A i)
private def colCeiling (A : I → J → ℝ) (j : J) := univ.sup' univ_nonempty (fun i => A i j)

omit [Fintype I] [Nonempty I] in
private theorem below (A : I → J → ℝ) (i : I) (j : J) : rowFloor A i ≤ A i j :=
  inf'_le _ (mem_univ _)

omit [Fintype J] [Nonempty J] in
private theorem above (A : I → J → ℝ) (i : I) (j : J) : A i j ≤ colCeiling A j :=
  le_sup' (fun u => A u j) (mem_univ i)

private theorem gap_le {A B : I → J → ℝ} {i : I} {j : J} {d : ℝ} (h : ∀ u v, |B u v - A u v| ≤ d)
    (hs : IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i) :
    colCeiling A j - rowFloor A i ≤ 2 * d := by
  obtain ⟨r, _, hr⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) (fun u => A u j)
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' (univ_nonempty (α := J)) (A i)
  rw [show colCeiling A j = A r j from hr, show rowFloor A i = A i c from hc]
  have order : B r j ≤ B i c := hs c (Set.mem_univ _) r (Set.mem_univ _)
  linarith [(abs_le.mp (h r j)).1, (abs_le.mp (h i c)).2]

private theorem make_saddle (A : I → J → ℝ) (i : I) (j : J) {d : ℝ}
    (gap : colCeiling A j - rowFloor A i ≤ 2 * d) :
    ∃ B : I → J → ℝ, (∀ u v, |B u v - A u v| ≤ d) ∧
      IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i := by
  classical
  let t := (colCeiling A j + rowFloor A i) / 2
  have d0 : 0 ≤ d := by linarith [below A i j, above A i j]
  have upper (u : I) : A u j ≤ t + d := by dsimp [t]; linarith [above A u j]
  have lower (v : J) : t - d ≤ A i v := by dsimp [t]; linarith [below A i v]
  let B := fun u v => if u = i then (if v = j then t else max t (A u v))
                      else if v = j then min t (A u v) else A u v
  refine ⟨B, ?_, ?_⟩
  · intro u v; rw [abs_le]; by_cases hu : u = i <;> by_cases hv : v = j
    · subst u; subst v; simp only [B, ↓reduceIte]; constructor <;> linarith [upper i, lower j]
    · subst u; simp [B, hv, max_def]; split <;> constructor <;> linarith [lower v]
    · subst v; simp [B, hu, min_def]; split <;> constructor <;> linarith [upper u]
    · simp [B, hu, hv, d0]
  · intro v _ u _; change B u j ≤ B i v
    apply le_trans (b := t)
    · by_cases e : u = i <;> simp [B, e]
    · by_cases e : v = j <;> simp [B, e]

/-- **Entrywise error budget for a prescribed pure saddle.** In a nonempty finite real
zero-sum matrix, the row player maximizes and the column player minimizes. Fix row $i$ and
column $j$. Some matrix within absolute error $d$ at every entry has a pure saddle at $(i,j)$
if and only if the largest entry of column $j$ minus the smallest of row $i$ is at most $2d$.
The bound includes equality, and no choice of a particular extremizer is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.6, p. 51, and Appendix D, pp. 349–350, compare
row minima and column maxima in the original matrix. The perturbation criterion and the
attaining construction on an arbitrary finite rectangle are proved here. -/
theorem repair_cell_iff (A : I → J → ℝ) (i : I) (j : J) (d : ℝ) :
    (∃ B : I → J → ℝ, (∀ u v, |B u v - A u v| ≤ d) ∧
      IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i) ↔
    univ.sup' univ_nonempty (fun u => A u j) - univ.inf' univ_nonempty (A i) ≤ 2 * d :=
  ⟨fun ⟨_, h, hs⟩ => gap_le h hs, make_saddle A i j⟩

/-- **Minimum entrywise change needed for some pure saddle.** For a real matrix with finite
nonempty row and column sets, take the least column maximum and subtract the greatest row
minimum. Half this nonnegative gap is the least uniform entrywise error permitting a matrix
with a pure saddle. A minimizing modification exists, including when the gap is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §2.2 and Exercise 2.6, pp. 36 and 51, with its solution in
Appendix D, pp. 349–350, use the pure security levels and the saddle test. The exact distance
to the set of matrices with a pure saddle is proved here. -/
theorem least_repair (A : I → J → ℝ) :
    let L := univ.sup' univ_nonempty (fun i => univ.inf' univ_nonempty (A i))
    let U := univ.inf' univ_nonempty (fun j => univ.sup' univ_nonempty (fun i => A i j))
    IsLeast {d : ℝ | ∃ (i : I) (j : J) (B : I → J → ℝ),
      (∀ u v, |B u v - A u v| ≤ d) ∧ IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i}
      ((U - L) / 2) := by
  intro L U
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) (rowFloor A)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := J)) (colCeiling A)
  change L = rowFloor A i at hi; change U = colCeiling A j at hj
  constructor
  · refine ⟨i, j, make_saddle A i j ?_⟩; rw [← hi, ← hj]; linarith
  · rintro d ⟨u, v, B, h, hs⟩; have g := gap_le h hs
    have lo : rowFloor A u ≤ L := le_sup' (rowFloor A) (mem_univ u)
    have up : U ≤ colCeiling A v := inf'_le (colCeiling A) (mem_univ v)
    linarith

/-- **Pure saddle in the five-by-five payoff table.** For the displayed real matrix with rows
maximizing, columns minimizing, and indices starting at zero, the unique pure saddle is row two,
column three; its payoff is six. The minimum and maximum tests include ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.6, p. 51, and Appendix D, pp. 349–350. The
solution identifies the entry 6 at the third row and fourth column by marking row minima and
column maxima. Uniqueness for this table is verified here. -/
theorem five_by_five (i j : Fin 5) :
    let A : Matrix (Fin 5) (Fin 5) ℝ :=
      !![20, 1, 4, 3, 1; 2, 3, 8, 4, 4; 10, 8, 7, 6, 9; 5, 6, 1, 2, 2; 3, 7, 9, 1, 5]
    (IsSaddlePointOn Set.univ Set.univ (Function.swap A) j i ↔ i = 2 ∧ j = 3) ∧ A 2 3 = 6 := by
  intro A
  have point (u v : Fin 5) : IsSaddlePointOn Set.univ Set.univ (Function.swap A) v u ↔
      (∀ a, A a v ≤ A u v) ∧ (∀ b, A u v ≤ A u b) := by
    constructor
    · intro h; exact ⟨fun a => h v (Set.mem_univ _) a (Set.mem_univ _),
        fun b => h b (Set.mem_univ _) u (Set.mem_univ _)⟩
    · rintro ⟨h₁, h₂⟩ b _ a _; exact (h₁ a).trans (h₂ b)
  rw [point]; fin_cases i <;> fin_cases j <;> norm_num [A, Fin.forall_fin_succ]

/-- **The game $((0,4),(3,1))$ has distinct entries, no pure saddle, and repair radius one.**
For row payoff matrix $((0,4),(3,1))$, all four entries are different and there is no pure saddle.
Changing entries independently by at most one can create a saddle, but no smaller entrywise
budget suffices. Row maximizes and column minimizes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.7, p. 51, asks for a saddle-free two-player
zero-sum example, including one in which entries are all distinct. This specific game and
its exact repair radius are proved here. -/
theorem four_distinct_entries :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 3, 1]
    Function.Injective (fun p : Fin 2 × Fin 2 => A p.1 p.2) ∧
      (¬ ∃ i j, IsSaddlePointOn Set.univ Set.univ (Function.swap A) j i) ∧
      IsLeast {d : ℝ | ∃ (i j : Fin 2) (B : Fin 2 → Fin 2 → ℝ),
        (∀ u v, |B u v - A u v| ≤ d) ∧
          IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i} 1 := by
  intro A
  have lower {B : Fin 2 → Fin 2 → ℝ} {d : ℝ} (i j : Fin 2) (h : ∀ u v, |B u v - A u v| ≤ d)
      (hs : IsSaddlePointOn Set.univ Set.univ (Function.swap B) j i) : 1 ≤ d := by
    have cross (u v : Fin 2) : A u j - A i v ≤ 2 * d := by
      have order : B u j ≤ B i v := hs v (Set.mem_univ _) u (Set.mem_univ _)
      linarith [(abs_le.mp (h u j)).1, (abs_le.mp (h i v)).2]
    have h₀ := cross 0 0; have h₁ := cross 0 1; have h₂ := cross 1 0; have h₃ := cross 1 1
    fin_cases i <;> fin_cases j <;> norm_num [A] at h₀ h₁ h₂ h₃ <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨u, v⟩
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> norm_num [A]
  · rintro ⟨i, j, h⟩; have := lower (d := 0) i j (B := A) (by simp) h; linarith
  · let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 2, 2]
    refine ⟨1, 0, B, ?_, ?_⟩
    · intro u v; fin_cases u <;> fin_cases v <;> norm_num [A, B]
    · intro v _ u _; fin_cases u <;> fin_cases v <;> norm_num [Function.swap, B]
  · rintro d ⟨i, j, B, h, hs⟩; exact lower i j h hs

end MathlibExt.GameTheory.SaddleRadius
