/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Discrete Fréchet distance

For two nonempty finite sequences in the same metric space, `discreteFrechet` minimizes
the maximum point distance along a grid walk in which exactly one index advances at each step.
The book uses Euclidean distance; the definition uses the distance of an arbitrary metric space.

## References

* Sariel Har-Peled, *Geometric Approximation Algorithms*, revised online chapter 33,
  [Fréchet distance: How to walk your dog](https://sarielhp.org/book/chapters/frechet.pdf),
  Definitions 33.1.1 and 33.1.2, p. 628.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Discrete Fréchet distance (one advance per step).** Let `p` and `q` be sequences of
`n + 1` and `m + 1` points in the same metric space (`n, m : ℕ`); empty sequences are not inputs.
A walk visits `n + m + 1` cells, starting at `(0, 0)` and ending at `(n, m)` in zero-based
indices. At each step one index increases by one and the other is unchanged, with no wrapping,
backward moves, or simultaneous advances. The leash length is the maximum of `dist (p i) (q j)`
over all visited cells `(i, j)`, including both endpoints. The distance is the minimum leash
length over all walks; at least one walk exists, even when either sequence is a singleton.
The tests prove that the value for two copies of `(0, 10)` in `ℝ` is `10`. Allowing
simultaneous advances would instead give `0`; this declaration does not formalize or prove that
comparison.

This is the variant of Sariel Har-Peled, *Geometric Approximation Algorithms*, revised online
chapter 33, Definitions 33.1.1–33.1.2 (p. 628), with `dist` in place of Euclidean distance. -/
noncomputable def discreteFrechet {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) : ℝ := by
  classical
  let walks := (Finset.univ : Finset (Fin (n + m + 1) → Fin (n + 1) × Fin (m + 1))).filter
    fun w => w 0 = (0, 0) ∧ w (Fin.last (n + m)) = (Fin.last n, Fin.last m) ∧
      ∀ t : Fin (n + m),
        ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧ (w t.succ).2 = (w t.castSucc).2) ∨
        ((w t.succ).1 = (w t.castSucc).1 ∧ (w t.succ).2.val = (w t.castSucc).2.val + 1)
  have hWalks : walks.Nonempty := by
    -- Advance along the first sequence until it ends, then along the second.
    refine ⟨fun t => (⟨min t.val n, by omega⟩, ⟨t.val - n, by have := t.isLt; omega⟩), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨?_, ?_, fun t => ?_⟩
    · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · by_cases h : t.val < n
      · exact Or.inl ⟨by dsimp; omega, Fin.ext (by dsimp; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp; omega), by dsimp; omega⟩
  exact walks.inf' hWalks fun w =>
    Finset.univ.sup' Finset.univ_nonempty fun t => dist (p (w t).1) (q (w t).2)

end Cslib.Algorithms.Lean.Geometry
