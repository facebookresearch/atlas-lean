/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Set.Basic

/-!
# The logic MS of distance spaces

The terms of MS denote regions. A distance operator takes one witness in a region and tests
its distance from the current point. In particular, the open annulus operator tests both
bounds on the same witness. Formulas compare regions by inclusion and combine these
comparisons with Boolean connectives.

See Kontchakov, Kurucz, Wolter, and Zakharyaschev, [*Spatial logic + temporal logic = ?*]
(https://kuag19.github.io/homepage/st.pdf), Sections 3.1 and 3.3.
-/

@[expose] public section

namespace SpatialDistanceLogic

open scoped NNReal

universe u v w

/-- A distance space has a nonnegative distance that vanishes exactly on the diagonal.
Unlike a metric space, it need not be symmetric or satisfy the triangle inequality. -/
structure DistanceSpace (X : Type w) where
  /-- The domain is nonempty. -/
  nonempty : Nonempty X
  /-- The distance from the first point to the second. -/
  dist : X → X → ℝ≥0
  /-- Zero distance is equivalent to equality of points. -/
  dist_eq_zero : ∀ x y, dist x y = 0 ↔ x = y

/-- A distance space is metric if it also satisfies symmetry and the triangle inequality. -/
def DistanceSpace.IsMetric {X : Type w} (D : DistanceSpace X) : Prop :=
  (∀ x y, D.dist x y = D.dist y x) ∧ (∀ x y z, D.dist x z ≤ D.dist x y + D.dist y z)

/-- An MS model assigns a region to every variable and a point to every nominal. -/
structure Model (V : Type u) (N : Type v) (X : Type w) where
  /-- The underlying distance space. -/
  space : DistanceSpace X
  /-- The regions interpreting the variables. -/
  region : V → Set X
  /-- The points named by nominals. -/
  point : N → X

/-- The four distance tests of MS, with nonnegative rational bounds. -/
inductive DistanceTest
  | exact (a : ℚ≥0)
  | less (a : ℚ≥0)
  | greater (a : ℚ≥0)
  | annulus (a b : ℚ≥0) (h : a < b)

/-- A test holds if the nonnegative real distance meets its rational bounds. -/
def DistanceTest.Holds (q : DistanceTest) (r : ℝ≥0) : Prop :=
  match q with
  | .exact a => (r : ℝ) = ((a : ℚ) : ℝ)
  | .less a => (r : ℝ) < ((a : ℚ) : ℝ)
  | .greater a => ((a : ℚ) : ℝ) < (r : ℝ)
  | .annulus a b _ => ((a : ℚ) : ℝ) < (r : ℝ) ∧ (r : ℝ) < ((b : ℚ) : ℝ)

/-- The region-valued terms of MS. -/
inductive Term (V : Type u) (N : Type v)
  | var : V → Term V N
  | nominal : N → Term V N
  | compl : Term V N → Term V N
  | inter : Term V N → Term V N → Term V N
  | somewhere : DistanceTest → Term V N → Term V N

namespace Term

variable {V : Type u} {N : Type v} {X : Type w}

/-- Interpret a term as a region of the model. The distance is directed from the current point
`x` to the witness `y`. -/
def denote (M : Model V N X) : Term V N → Set X
  | .var p => M.region p
  | .nominal i => {M.point i}
  | .compl t => (denote M t)ᶜ
  | .inter t s => denote M t ∩ denote M s
  | .somewhere q t => {x | ∃ y ∈ denote M t, q.Holds (M.space.dist x y)}

/-- The universal distance operator is dual to the existential one. -/
def everywhere (q : DistanceTest) (t : Term V N) : Term V N := .compl (.somewhere q (.compl t))

/-- The dual operator tests every point at a distance satisfying `q`. -/
theorem mem_denote_everywhere (M : Model V N X) (q : DistanceTest) (t : Term V N) (x : X) :
    x ∈ (everywhere q t).denote M ↔ ∀ y, q.Holds (M.space.dist x y) → y ∈ t.denote M := by
  change (¬ ∃ y, y ∉ t.denote M ∧ q.Holds (M.space.dist x y)) ↔ _
  constructor
  · intro h y hy
    by_contra hmem
    exact h ⟨y, hmem, hy⟩
  · rintro h ⟨y, hmem, hy⟩
    exact hmem (h y hy)

end Term

/-- MS formulas are Boolean combinations of region inclusion statements. -/
inductive Formula (V : Type u) (N : Type v)
  | subset : Term V N → Term V N → Formula V N
  | neg : Formula V N → Formula V N
  | conj : Formula V N → Formula V N → Formula V N

namespace Formula

variable {V : Type u} {N : Type v}

/-- Truth of an MS formula in a distance model. -/
def Holds {X : Type w} (M : Model V N X) : Formula V N → Prop
  | .subset t s => t.denote M ⊆ s.denote M
  | .neg φ => ¬ Holds M φ
  | .conj φ ψ => Holds M φ ∧ Holds M ψ

/-- Satisfiability in a model based on a metric space in universe `w`. -/
def MetricSatisfiable (φ : Formula V N) : Prop :=
  ∃ (X : Type w) (M : Model V N X), M.space.IsMetric ∧ Holds M φ

end Formula
end SpatialDistanceLogic
