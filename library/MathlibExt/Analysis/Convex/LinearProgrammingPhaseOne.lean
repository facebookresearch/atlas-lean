/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimplexDictionary

/-!
# The Phase I auxiliary program

Phase I of the simplex method looks for a feasible basis of a system $Ax = b$, $x \ge 0$, for a
real $m \times n$ matrix $A$ and $b \in \mathbb{R}^m$, by solving the auxiliary linear program

$$
\max\; w' = -\sum_{i=1}^{m} x^a_i \quad \text{subject to} \quad A x + I x^a = b, \quad x \ge 0,
\quad x^a \ge 0,
$$

with one artificial variable $x^a_i$ for each constraint, where $I$ is the $m \times m$ identity
matrix.

## Main results

* `MathlibExt.Analysis.Convex.LPPhaseOne.phaseOneObjective_dotProduct_eq_of_feasible`: for
  $b \ge 0$, on every feasible solution the objective equals $-e^\top b + (e^\top A)x$.
* `MathlibExt.Analysis.Convex.LPPhaseOne.phaseOneObjective_dotProduct_eq`: the same identity on
  every solution of $Ax + Ix^a = b$.
* `MathlibExt.Analysis.Convex.LPPhaseOne.exists_isFeasibleBasis_artificialVariables`: for
  $b \ge 0$, the artificial variables form a feasible basis whose basic solution is $x = 0$,
  $x^a = b$.

## Conventions

* A standard-form program is a real constraint matrix with columns `Fin n'`, a right-hand side and
  an objective vector to maximize; a basis is an embedding of `Fin m` into the columns whose
  selected $m \times m$ submatrix is invertible.
* The variables of the auxiliary program are `Fin (n + m)`, the original variables first and the
  artificial variables last (Mathlib's `Fin.append`); the artificial variables are
  `artificialVariables n m`, Mathlib's `Fin.natAddEmb n`.
* None of the definitions depends on $b$ or needs $b \ge 0$.

Related declarations: `Matrix.fromCols`, `MathlibExt.Algorithms.SlackForm.SlackFeasible`,
`MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram` and
`MathlibExt.Combinatorics.SimplexDictionaryWanted.simplexDictionary`.

## References

* [M. Goemans, *Linear programming*
  (§2.5, p. LP-15)][goemans2013linearprogramming] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LPPhaseOne

variable {m n : ℕ}

/-- **Constraint matrix of the Phase I auxiliary program.** Let $A$ be a real $m \times n$ matrix
and $b \in \mathbb{R}^m$. The Phase I auxiliary program of the system $Ax = b$, $x \ge 0$ has the
variables $x \in \mathbb{R}^n$ and one artificial variable $x^a_i$ for each constraint
$i = 1, \dots, m$, and its constraints are $Ax + Ix^a = b$, $x \ge 0$ and $x^a \ge 0$, where $I$
is the $m \times m$ identity matrix. Its constraint matrix is the $m \times (n + m)$ matrix
$[A \mid I]$, whose first $n$ columns are the columns of $A$ and whose last $m$ columns are the
columns of $I$. The definition does not need $b \ge 0$.

Source: [M. Goemans, *Linear programming* (§2.5, p. LP-15) (not read;
unverified)][goemans2013linearprogramming]. -/
noncomputable def phaseOneMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin (n + m)) ℝ :=
  Matrix.of fun i => Fin.append (A i) ((1 : Matrix (Fin m) (Fin m) ℝ) i)

/-- **Objective of the Phase I auxiliary program.** For $m, n \in \mathbb{N}$, the Phase I
auxiliary program of a system of $m$ linear equations in $n$ variables maximizes
$w' = -\sum_{i=1}^{m} x^a_i$, the negated sum of its artificial variables $x^a_1, \dots, x^a_m$.
With its $n$ original variables first and its $m$ artificial variables last, its objective vector
is $(0, -e) \in \mathbb{R}^{n + m}$, where $e \in \mathbb{R}^m$ is the vector of ones.

Source: [M. Goemans, *Linear programming* (§2.5, p. LP-15) (not read;
unverified)][goemans2013linearprogramming]. -/
noncomputable def phaseOneObjective (n m : ℕ) : Fin (n + m) → ℝ :=
  Fin.append (0 : Fin n → ℝ) fun _ => -1

/-- **Artificial variables of the Phase I auxiliary program.** For $m, n \in \mathbb{N}$, the
Phase I auxiliary program of a system of $m$ linear equations in $n$ variables has the $n + m$
variables $x_1, \dots, x_n, x^a_1, \dots, x^a_m$, with one artificial variable $x^a_i$ for each
constraint $i$. Its artificial variables are given by the map that sends each constraint $i$ to
the position $n + i$ of its artificial variable $x^a_i$ among these variables.

Source: [M. Goemans, *Linear programming* (§2.5, p. LP-15) (not read;
unverified)][goemans2013linearprogramming]. -/
abbrev artificialVariables (n m : ℕ) : Fin m ↪ Fin (n + m) :=
  Fin.natAddEmb n

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted in
/-- **Objective of the Phase I auxiliary program on solutions of its equality constraints.** Let
$A$ be a real $m \times n$ matrix, $b \in \mathbb{R}^m$, $I$ the $m \times m$ identity matrix and
$e \in \mathbb{R}^m$ the vector of ones. If $x \in \mathbb{R}^n$ and $x^a \in \mathbb{R}^m$ satisfy
$Ax + Ix^a = b$, then the objective $w' = -\sum_{i=1}^{m} x^a_i$ of the Phase I auxiliary program
equals $-e^\top b + (e^\top A) x$. For $m = 0$ the hypothesis is vacuous and both sides are $0$.

The page *Phase I auxiliary program* states this on the feasible solutions, for $b \ge 0$.

Source: derived here. -/
theorem phaseOneObjective_dotProduct_eq {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} {xa : Fin m → ℝ} (h : phaseOneMatrix A *ᵥ Fin.append x xa = b) :
    phaseOneObjective n m ⬝ᵥ Fin.append x xa = -(1 ⬝ᵥ b) + ((1 : Fin m → ℝ) ᵥ* A) ⬝ᵥ x := by
  have hA : phaseOneMatrix A *ᵥ Fin.append x xa = A *ᵥ x + xa := by
    funext i
    simp [phaseOneMatrix, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]
  have hw : phaseOneObjective n m ⬝ᵥ Fin.append x xa = -∑ i, xa i := by
    simp [phaseOneObjective, dotProduct, Fin.sum_univ_add]
  rw [hw, ← dotProduct_mulVec, ← h, hA, dotProduct_add, one_dotProduct xa]
  ring

open Matrix in
/-- **Objective of the Phase I auxiliary program on its feasible solutions.** Let $A$ be a real
$m \times n$ matrix and $b \in \mathbb{R}^m$ with $b \ge 0$. On every feasible solution of the
Phase I auxiliary program, that is, for $x \in \mathbb{R}^n$ and $x^a \in \mathbb{R}^m$ with
$Ax + Ix^a = b$, $x \ge 0$ and $x^a \ge 0$, its objective $w' = -\sum_{i=1}^{m} x^a_i$ equals
$-e^\top b + (e^\top A) x$, where $e \in \mathbb{R}^m$ is the vector of ones. The result holds
without $b \ge 0$, $x \ge 0$ and $x^a \ge 0$.

This is `MathlibExt.Analysis.Convex.LPPhaseOne.phaseOneObjective_dotProduct_eq` on the feasible
solutions.

Source: [M. Goemans, *Linear programming* (§2.5, p. LP-15)][goemans2013linearprogramming]
(not read; unverified). -/
theorem phaseOneObjective_dotProduct_eq_of_feasible {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {xa : Fin m → ℝ} (_hb : 0 ≤ b) (_hx : 0 ≤ x) (_hxa : 0 ≤ xa)
    (h : phaseOneMatrix A *ᵥ Fin.append x xa = b) :
    phaseOneObjective n m ⬝ᵥ Fin.append x xa = -(1 ⬝ᵥ b) + ((1 : Fin m → ℝ) ᵥ* A) ⬝ᵥ x :=
  phaseOneObjective_dotProduct_eq h

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted in
/-- **The artificial basis of the Phase I auxiliary program.** Let $A$ be a real $m \times n$
matrix, $b \in \mathbb{R}^m$ with $b \ge 0$, and $I$ the $m \times m$ identity matrix. The
constraint matrix $[A \mid I]$ of the Phase I auxiliary program has rank $m$, and its columns for
the artificial variables form an invertible $m \times m$ submatrix. The simplex dictionary of the
basis formed by the artificial variables has basic coordinates $b$; this basis is feasible, and
its basic solution is $x = 0$, $x^a = b$.

Source: [M. Goemans, *Linear programming* (§2.5, p. LP-15)][goemans2013linearprogramming]
(not read; unverified). -/
theorem exists_isFeasibleBasis_artificialVariables (A : Matrix (Fin m) (Fin n) ℝ)
    {b : Fin m → ℝ} (hb : 0 ≤ b) :
    ∃ (hfull : (phaseOneMatrix A).rank = m)
      (hB : IsUnit ((phaseOneMatrix A).submatrix id (artificialVariables n m)).det),
      let D := simplexDictionary m (n + m) (Nat.le_add_left m n) (phaseOneMatrix A) b
        (phaseOneObjective n m) hfull (artificialVariables n m) hB
      D.val.1 = b ∧ IsFeasibleBasis D.val.1 ∧ D.val.2.1 = Fin.append 0 b := by
  -- The artificial columns form the identity matrix: full rank and an invertible minor.
  have hI : (phaseOneMatrix A).submatrix id (artificialVariables n m) = 1 := by
    ext i k
    simp [phaseOneMatrix, artificialVariables]
  refine ⟨(phaseOneMatrix A).rank_le_height.antisymm ?_, by rw [hI, det_one]; exact isUnit_one, ?_⟩
  · simpa [hI] using (phaseOneMatrix A).rank_submatrix_le id (artificialVariables n m)
  intro D
  obtain ⟨-, -, hbar, hon, hoff, -⟩ := D.property
  -- The basic coordinates are the identity's inverse applied to `b`, that is `b`, so the basis is
  -- feasible exactly because `b ≥ 0`.
  have hb' : D.val.1 = b := by
    rw [hbar, hI, inv_one, one_mulVec]
  refine ⟨hb', by rw [hb']; exact hb, ?_⟩
  -- The basic solution is `0` on the original variables (nonbasic) and `b` on the artificial ones.
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have hk : Fin.castAdd m k ∈ (Finset.univ.map (artificialVariables n m))ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg Fin.val hi
      simp [artificialVariables] at this
      omega
    rw [Fin.append_left]
    exact hoff ⟨_, hk⟩
  · rw [Fin.append_right]
    exact (hon k).trans (congrFun hb' k)

end MathlibExt.Analysis.Convex.LPPhaseOne
