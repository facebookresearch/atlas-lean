/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.AlignmentFilterTime

/-!
# Running time of the alignment filter including event sorting

The range criterion and correctness of the abstract sweep are
`DominatedIntervalFilter.not_isRedundant_iff_exists_eventRange` and
`DominatedIntervalFilter.sweep_marked_eq_goodSet`. The target here concerns the cost of a
concrete implementation rather than the fixed charges in `DominatedIntervalFilter.sweepCost`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime

open MathlibExt.Algorithms.DominatedIntervalFilter

/-- **Time of the plane-sweep alignment filter.** There is a positive constant `C` such that,
for any `n` closed integer segments with scores in a linear order (ties allowed), `filterT`
returns the good indices, those not everywhere covered by strictly higher scores. With
`L = C * (⌊log₂ n⌋ + 1)`, its total cost including event sorting is at most `n * L`. Each
insertion or deletion in the active AVL tree costs at most `L`. After processing all events at
one coordinate, a walk marking `m` new indices costs at most `(m + 1) * L`. Skipped walks cost
zero. Costs count event creation and dispatch, merge-sort comparisons, counted AVL operations,
walk steps, node visits and comparisons in maximum and predecessor searches, and score tests.
The empty input costs zero (`Nat.log 2 0 = 0`).

Source: ATLAS, *Plane-sweep filtering of dominated alignment segments*, statement 2, citing
[C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, *A fast adaptive algorithm for
computing whole-genome homology maps* (Bioinformatics, 2018,
§2.2)][jain2018homology] (not read; unverified). The specific cost units and output
representation are choices here. -/
theorem_wanted filterT_time :
    ∃ C : ℕ, 0 < C ∧ ∀ {α : Type*} [LinearOrder α] (n : ℕ) (S : Fin n → Segment α),
      let r := filterT S
      let L := C * (Nat.log 2 n + 1)
      (AvlTree.inorder r.ret.1).toFinset = goodSet S ∧ r.time ≤ n * L ∧
        ∀ s ∈ r.ret.2, s.updateTime ≤ L ∧
          s.walk.time ≤ ((AvlTree.inorder s.walk.ret).toFinset \
            (AvlTree.inorder s.oldMarks).toFinset).card.succ * L

end Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime
