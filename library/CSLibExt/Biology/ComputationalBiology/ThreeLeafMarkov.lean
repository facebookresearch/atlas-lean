/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.GeneralMarkovFlattening
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import MathlibExt.LinearAlgebra.Matrix.SylvesterCriterion
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring

/-!
# The general Markov model on a three-leaf star

The root is `none` and the three leaves are `some e`. The leaf distribution is a mixture of
products of rows of the three transition matrices. The tests on this distribution use Cayley's
quartic and the principal minors of matrices formed from its slices and two-leaf marginals.
-/

@[expose] public section

namespace Cslib.Biology.ThreeLeafMarkov

open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted
open SimpleGraph Matrix

variable {k : ℕ}

/-- The fibre of a real three-leaf tensor $P$ consists of a root probability vector and three
row-stochastic matrices giving $P$ as their leaf law. In strict mode every root weight and
matrix entry must be positive. Only the three outgoing matrices are part of a parameter tuple.

Source: [E. S. Allman, J. A. Rhodes and A. Taylor, *A semialgebraic description of the general
Markov model on phylogenetic trees* (§2.1) (not read; unverified)][allmanRhodesTaylor2012]. -/
def realizations (strict : Bool) (P : (Fin 3 → Fin k) → ℝ) :
    Set ((Fin k → ℝ) × (Fin 3 → Matrix (Fin k) (Fin k) ℝ)) :=
  {p | let G := starGraph (none : Option (Fin 3))
       let M := fun (_ b : Option (Fin 3)) => b.elim 0 p.2
       IsStochastic G none p.1 M ∧ leafDist G some none p.1 M = P ∧
       (strict = true → (∀ i, 0 < p.1 i) ∧ ∀ e i j, 0 < p.2 e i j)}

/-- For a root vector and three edge matrices, nonsingularity means that the root vector and
all three leaf marginals have no zero entries and each matrix has nonzero determinant.

Source: [E. S. Allman, J. A. Rhodes and A. Taylor, *A semialgebraic description of the general
Markov model on phylogenetic trees* (§2.3) (not read; unverified)][allmanRhodesTaylor2012]. -/
def Nonsingular (p : (Fin k → ℝ) × (Fin 3 → Matrix (Fin k) (Fin k) ℝ)) : Prop :=
  (∀ i, p.1 i ≠ 0) ∧ ∀ e, (p.2 e).det ≠ 0 ∧ ∀ j, ∑ i, p.1 i * p.2 e i j ≠ 0

/-- On the three-leaf star, for each assignment of leaf states, the leaf law sums over the
root state the root weight times the product of the three corresponding transition entries.
This formula holds for arbitrary real weights and matrices. -/
theorem leafDist_star (π : Fin k → ℝ) (M : Fin 3 → Matrix (Fin k) (Fin k) ℝ)
    (u : Fin 3 → Fin k) :
    leafDist (starGraph (none : Option (Fin 3))) some none π (fun _ b => b.elim 0 M) u =
      ∑ i, π i * ∏ e, M e i (u e) := by
  classical
  symm
  unfold leafDist
  refine Finset.sum_bij (fun i _ => fun b : Option (Fin 3) => b.elim i u) ?_ ?_ ?_ ?_
  · intro i hi
    simp
  · intro i hi j hj h
    exact congrFun h none
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ none, Finset.mem_univ _, ?_⟩
    funext b
    cases b with
    | none => rfl
    | some e => exact (hσ e).symm
  · intro i hi
    unfold treeJoint
    congr 1
    refine Finset.prod_bij (fun e _ => (none, some e)) ?_ ?_ ?_ ?_
    · intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp
      · rw [SimpleGraph.dist_self, zero_add, dist_eq_one_iff_adj]
        simp
    · intro e he f hf h
      exact Option.some.inj (congrArg Prod.snd h)
    · rintro ⟨a, b⟩ h
      obtain ⟨hadj, hd⟩ := (Finset.mem_filter.mp h).2
      cases a <;> cases b <;> simp_all
    · intro e he
      rfl

/-- Cayley's hyperdeterminant of a real binary three-way tensor. If $A,B$ are its two slices
in the first index, this is the discriminant of $\det(x A + y B)$.

Source: [E. S. Allman, J. A. Rhodes and A. Taylor, *A semialgebraic description of the general
Markov model on phylogenetic trees* (§3) (not read; unverified)][allmanRhodesTaylor2012]. -/
noncomputable def cayleyDelta (P : (Fin 3 → Fin 2) → ℝ) : ℝ :=
  let a := P ![0, 0, 0]
  let b := P ![0, 0, 1]
  let c := P ![0, 1, 0]
  let d := P ![0, 1, 1]
  let e := P ![1, 0, 0]
  let f := P ![1, 0, 1]
  let g := P ![1, 1, 0]
  let h := P ![1, 1, 1]
  (a * h + d * e - b * g - c * f) ^ 2 - 4 * (a * d - b * c) * (e * h - f * g)

private theorem transform_first (P : (Fin 3 → Fin 2) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cayleyDelta (fun x => ∑ i, P ![i, x 1, x 2] * A i (x 0)) = A.det ^ 2 * cayleyDelta P := by
  simp [cayleyDelta, Fin.sum_univ_two, det_fin_two]
  ring

private theorem transform_second (P : (Fin 3 → Fin 2) → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    cayleyDelta (fun x => ∑ i, P ![x 0, i, x 2] * B i (x 1)) = B.det ^ 2 * cayleyDelta P := by
  simp [cayleyDelta, Fin.sum_univ_two, det_fin_two]
  ring

private theorem transform_third (P : (Fin 3 → Fin 2) → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    cayleyDelta (fun x => ∑ i, P ![x 0, x 1, i] * C i (x 2)) = C.det ^ 2 * cayleyDelta P := by
  simp [cayleyDelta, Fin.sum_univ_two, det_fin_two]
  ring

/-- Acting on a real binary three-way tensor by three real two-by-two matrices, one on each
index, multiplies Cayley's hyperdeterminant by the product of their squared determinants. -/
theorem cayleyDelta_transform (P : (Fin 3 → Fin 2) → ℝ) (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    cayleyDelta (fun x => ∑ i, ∑ j, ∑ l,
      P ![i, j, l] * A i (x 0) * B j (x 1) * C l (x 2)) =
      A.det ^ 2 * B.det ^ 2 * C.det ^ 2 * cayleyDelta P := by
  let Q := fun x : Fin 3 → Fin 2 => ∑ l, P ![x 0, x 1, l] * C l (x 2)
  let R := fun x : Fin 3 → Fin 2 => ∑ j, Q ![x 0, j, x 2] * B j (x 1)
  calc
    _ = cayleyDelta (fun x => ∑ i, R ![i, x 1, x 2] * A i (x 0)) := by
      congr 1
      funext x
      simp [R, Q, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [transform_first, show cayleyDelta R = _ from transform_second Q B,
        show cayleyDelta Q = _ from transform_third P C]
      ring

/-- For a real three-way tensor $P$ with $k$ states, write $A,B,C$ for the marginal matrices
on leaves $12,13,23$ respectively, in that order. Require all three determinants to be nonzero
and the leading principal minors of $\det(A) C^T \operatorname{adj}(A) B$ to be positive.
For each state $i$, write $X,Y,Z$ for the slices fixing respectively the first, second and
third index at $i$, with the other indices in their original order. Require nonnegative
principal minors of $\det(A) X^T \operatorname{adj}(A) B$,
$\det(A) C^T \operatorname{adj}(A) Y$ and $\det(C) B \operatorname{adj}(C) Z^T$;
in strict mode require positive leading principal minors instead.

Source: [E. S. Allman, J. A. Rhodes and A. Taylor, *A semialgebraic description of the general
Markov model on phylogenetic trees* (§3) (not read; unverified)][allmanRhodesTaylor2012]. -/
def MarginalTests (strict : Bool) (P : (Fin 3 → Fin k) → ℝ) : Prop :=
  let X := fun i => Matrix.of fun j l => P ![i, j, l]
  let Y := fun j => Matrix.of fun i l => P ![i, j, l]
  let Z := fun l => Matrix.of fun i j => P ![i, j, l]
  let A := ∑ l, Z l
  let B := ∑ j, Y j
  let C := ∑ i, X i
  let leading := fun D : Matrix (Fin k) (Fin k) ℝ =>
    ∀ n (hn : n ≤ k), 0 < (D.leadingPrincipalSubmatrix n hn).det
  let test := fun D : Matrix (Fin k) (Fin k) ℝ =>
    if strict then leading D else
      ∀ s : Finset (Fin k), 0 ≤ (D.submatrix (Subtype.val : s → Fin k) Subtype.val).det
  A.det ≠ 0 ∧ B.det ≠ 0 ∧ C.det ≠ 0 ∧ leading (A.det • (Cᵀ * A.adjugate * B)) ∧
    ∀ i, test (A.det • ((X i)ᵀ * A.adjugate * B)) ∧
         test (A.det • (Cᵀ * A.adjugate * Y i)) ∧
         test (C.det • (B * C.adjugate * (Z i)ᵀ))

end Cslib.Biology.ThreeLeafMarkov
