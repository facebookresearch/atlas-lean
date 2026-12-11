/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Tree.LeafChain
import MathlibExt.Combinatorics.Tree.SplitAgreement

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree SplitAgreement

example (G : SimpleGraph Bool) (huv : G.Adj false true) :
    ([false, false, true, true].destutter (· ≠ ·)).IsChain G.Adj := by
  apply isChain_destutter_adj
  simp [huv]

example : ¬ ([false, true, false, true].destutter (· ≠ ·)).Nodup := by decide

example : ([false, false, true, true].destutter (· ≠ ·)).Nodup := by decide

example : ¬ FeasibleOn (fun _ : Unit => ({∅} : Finset (Finset Bool))) {false} 0 := by
  rintro ⟨c, -⟩
  exact Fin.elim0 (c ⟨false, by decide⟩)

private def mixed : Bool → Finset (Finset Bool)
  | false => {∅}
  | true => ∅

-- With no active taxa there is no occupied color, even when the bound is positive.
example : FeasibleOn mixed ∅ 0 ∧ FeasibleOn mixed ∅ 1 := by
  have h : FeasibleOn mixed ∅ 0 :=
    ⟨fun x => (Finset.notMem_empty x.val x.property).elim, fun _ _ b => Fin.elim0 b,
      fun _ b => Fin.elim0 b⟩
  exact ⟨h, h.mono_bound (by decide)⟩

-- Once a color is occupied, the empty system cannot match the other system's side.
example : ¬ FeasibleOn mixed {false} 1 := by
  intro h
  obtain ⟨B, hB, -⟩ := (feasibleOn_one_iff _ _).mp h (Finset.singleton_nonempty false)
    false true ∅ (by decide)
  exact Finset.notMem_empty B hB

end
