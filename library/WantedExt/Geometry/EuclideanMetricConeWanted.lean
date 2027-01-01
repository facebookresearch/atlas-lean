/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic

public section

namespace WantedExt.Geometry.EuclideanMetricConeWanted

open scoped NNReal

/-- **Euclidean metric cone.** For a nonempty metric space $(S,d_S)$, the Euclidean
cone is the quotient of $[0,\infty)\times S$ in which $(r,u)$ and $(s,v)$ are
identified exactly when they are equal or $r=s=0$. Writing $[r,u]$ for the
class of $(r,u)$, its vertex is $o=[0,u]$ for every $u\in S$, and its metric is
$d_C([r,u],[s,v])=\sqrt{r^2+s^2-2rs\cos\!\bigl(\min\{\pi,d_S(u,v)\}\bigr)}$.
The nonemptiness of $S$ guarantees that the vertex $o$ exists.

Sources: S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry:
foundations* (2023), §6E, p. 67; Yu. Burago, M. Gromov and G. Perelman,
*A. D. Alexandrov spaces with curvature bounded below* (1992), §4.2.1, p. 13. -/
def_wanted euclideanMetricCone (S : Type*) [MetricSpace S] [_h : Nonempty S] :
    let R : (ℝ≥0 × S) → (ℝ≥0 × S) → Prop :=
      fun p q => p = q ∨ (p.1 = 0 ∧ q.1 = 0)
    let C := Quot R
    let pt : ℝ≥0 → S → C := fun r u => Quot.mk R (r, u)
    { cone : MetricSpace C × C //
      letI : MetricSpace C := cone.1
      (∀ u : S, pt 0 u = cone.2) ∧
        ∀ (r s : ℝ≥0) (u v : S),
          dist (pt r u) (pt s v) =
            Real.sqrt ((r : ℝ) ^ 2 + (s : ℝ) ^ 2 -
              2 * (r : ℝ) * (s : ℝ) * Real.cos (min Real.pi (dist u v))) }

end WantedExt.Geometry.EuclideanMetricConeWanted
