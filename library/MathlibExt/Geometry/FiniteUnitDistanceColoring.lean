/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Basic
import Mathlib.Combinatorics.Compactness

/-!
# Finite witnesses for colorability of the unit-distance plane

Finite colorings need not extend one another. Rado's selection lemma gives a global assignment
which agrees, on any pair of points, with one of the finite colorings that contains both points.
-/

namespace EuclideanGeometry

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Finite subsets detect colorability of the unit-distance plane.** Fix a positive integer
$k$. The Euclidean plane can be colored with $k$ colors so that points one unit apart have
different colors if and only if every finite subset admits such a coloring. On each subset the
condition applies to every pair at distance one; colors may be unused and measurability is not
required.

Sources:
- N. G. de Bruijn and P. Erdős, *A colour problem for infinite graphs and a problem in the
  theory of relations*, [§1, Theorem 1, p. 371](https://pure.tue.nl/ws/files/4237754/597497.pdf#page=2),
  for the general finite-palette compactness theorem with choice.
- J. Chybowska-Sokół, K. Junosza-Szaniawski and K. Węsek, *Coloring distance graphs on the plane*,
  Discrete Math. 346 (2023), 113441, [§1, p. 3 of the arXiv preprint (v1)](https://arxiv.org/pdf/2201.04499v1#page=3),
  for the application to the plane and the distinction from measurable colorings. -/
public theorem unitDistanceColorable_iff_forall_finite (k : ℕ+) :
    (∃ c : EuclideanSpace ℝ (Fin 2) → Fin k, ∀ x y, dist x y = 1 → c x ≠ c y) ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite →
        ∃ c : S → Fin k, ∀ x y : S, dist x.val y.val = 1 → c x ≠ c y := by
  constructor
  · rintro ⟨c, hc⟩ S _
    exact ⟨fun x => c x.val, fun x y => hc x.val y.val⟩
  · intro h
    classical
    choose g hg using h
    obtain ⟨c, hc⟩ := Set.Finite.rado_selection_subtype (β := fun _ : Plane => Fin k) g
    refine ⟨c, fun x y hxy => ?_⟩
    obtain ⟨T, ht, hsub, hagree⟩ := hc {x, y} (Set.toFinite _)
    let a : ↥({x, y} : Set Plane) := ⟨x, by simp⟩
    let b : ↥({x, y} : Set Plane) := ⟨y, by simp⟩
    exact fun heq => hg T ht (Set.inclusion hsub a) (Set.inclusion hsub b) hxy
      ((hagree a).symm.trans (heq.trans (hagree b)))

end EuclideanGeometry
