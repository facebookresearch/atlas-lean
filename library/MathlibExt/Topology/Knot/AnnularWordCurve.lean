/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Subpath

/-!
# Polygonal word curves in a union of annuli and a square

`AnnularComplex.wordCurve` is the oriented loop for an unreduced signed word and a choice
of strictly increasing interior heights. Its base point is the top left corner of the square.
-/

open unitInterval

public noncomputable section

/-- For an integer $n \ge 0$, the annular complex is the quotient of $n + 1$ disjoint unit
squares numbered $0$ through $n$. In each square other than square zero, both vertical sides
at each height $y \in [0,1]$ are glued to the point $(y,1)$ of square zero. For $n = 0$ there
are no identifications.

Source: [John C. Stillwell, *Unsolvability of the knot problem for surface complexes*,
Bull. Austral. Math. Soc. 20 (1979), 131–137 (proof of Theorem 1, p. 134)
(not read; unverified)][stillwell1979knot]. -/
abbrev AnnularComplex (n : ℕ) :=
  Quot fun p q : Fin (n + 1) × I × I =>
    p.1 ≠ 0 ∧ (p.2.1 = 0 ∨ p.2.1 = 1) ∧ q = (0, p.2.2, 1)

namespace AnnularComplex

/-- The oriented polygonal word curve for a list of signed generators of `Fin n`, without
free reduction, and a strictly increasing sequence of interior heights, one more than the
number of letters. Starting at the top left of square zero, the loop follows the top edge
to the first height. Each letter crosses its generator's square along a straight segment
between consecutive heights, from left to right for `true` and right to left for `false`.
The loop continues along the top edge to the right corner, then down, left and up around
square zero. For the empty word, including when `n = 0`, it traces the whole boundary.

Source: [John C. Stillwell, *Unsolvability of the knot problem for surface complexes*,
Bull. Austral. Math. Soc. 20 (1979), 131–137 (proof of Theorem 1, p. 134)
(not read; unverified)][stillwell1979knot]. -/
abbrev wordCurve {n : ℕ} (w : List (Fin n × Bool))
    (t : Fin (w.length + 1) ↪o Set.Ioo (0 : I) 1) :
    Path (Quot.mk _ (0, 0, 1) : AnnularComplex n) (Quot.mk _ (0, 0, 1)) :=
  let point (i : Fin (n + 1)) (x y : I) : AnnularComplex n := Quot.mk _ (i, x, y)
  let line (i : Fin (n + 1)) (x y x' y' : I) : Path (point i x y) (point i x' y') :=
    ((Path.id.subpath x x').prod (Path.id.subpath y y')).map
      (f := fun p => (Quot.mk _ (i, p) : AnnularComplex n))
      (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))
  let h (k : Fin (w.length + 1)) : I := (t k).val
  let step (k : Fin w.length) : Path (point 0 (h k.castSucc) 1) (point 0 (h k.succ) 1) :=
    let a := w.get k
    (line a.1.succ (if a.2 then 0 else 1) (h k.castSucc) (if a.2 then 1 else 0) (h k.succ)).cast
      (Eq.symm (Quot.sound ⟨a.1.succ_ne_zero, by split <;> simp, rfl⟩))
      (Eq.symm (Quot.sound ⟨a.1.succ_ne_zero, by split <;> simp, rfl⟩))
  -- Start the fold with a genuine edge, so there is no constant initial subpath.
  let across := Fin.dfoldl w.length (fun k => Path (point 0 0 1) (point 0 (h k) 1))
    (fun k p => p.trans (step k)) (line 0 0 1 (h 0) 1)
  across.trans ((line 0 (h (Fin.last w.length)) 1 1 1).trans
    ((line 0 1 1 1 0).trans ((line 0 1 0 0 0).trans (line 0 0 0 0 1))))

end AnnularComplex
