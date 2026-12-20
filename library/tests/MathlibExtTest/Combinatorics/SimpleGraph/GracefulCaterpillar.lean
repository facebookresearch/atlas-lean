/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GracefulCaterpillar

namespace GracefulCaterpillarTest
open SimpleGraph SimpleGraph.GracefulCaterpillar

-- A nonpath caterpillar: 0 and 3 are adjacent spine vertices of degree three. Each has
-- two additional leaves. The move onto 3 reflects the old labels before adding leaves 4,5.
private def doubleStar : SimpleGraph (Fin 6) := fromRel (fun a b =>
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 3 ∧ (b = 4 ∨ b = 5)))
private instance instDecidableRelDoubleStarAdj : DecidableRel doubleStar.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
private def legs (a : Fin 6) : List (Fin 6) :=
  if a = 0 then [1, 2] else if a = 3 then [4, 5] else []
private abbrev state := run (start (0 : Fin 6)) (commands legs 0 [3])
example : state.size = 5 ∧ state.cut = 2 ∧ List.ofFn state.lab = [3, 2, 1, 0, 4, 5] := by
  decide +kernel
example : Alpha doubleStar 5 state.cut state.lab := (checkAlpha_iff ..).mp (by decide +kernel)
example : checkAlpha doubleStar 5 3 state.lab = false := by decide +kernel
example : checkAlpha doubleStar 5 2 (fun x => x.val) = false := by decide +kernel

-- A two-edge path starter in K₅. The wrap-around pair {4,1} has forward difference two;
-- in either input order it comes uniquely from {0,2} at shift 4. Loops have no owner.
private def path : SimpleGraph (Fin 3) := fromRel (fun a b => a = 0 ∧ b ≠ 0)
private instance instDecidableRelPathAdj : DecidableRel path.Adj := fun _ _ =>
    inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
private theorem alphaPath : Alpha path 2 0 Fin.val := (checkAlpha_iff ..).mp (by decide +kernel)
example : shortPair (m := 2) 1 4 = (4, 1) ∧
    decode path 2 Fin.val 4 1 = {(4, s(0, 2))} ∧
    decode path 2 Fin.val 1 4 = {(4, s(0, 2))} ∧ decode path 2 Fin.val 2 2 = ∅ := by decide +kernel
example : ∀ x y : ZMod 5, x ≠ y → (decode path 2 Fin.val x y).card = 1 := by decide +kernel
example (e : (⊤ : SimpleGraph (ZMod 5)).edgeSet) :
    ∃! t, e.val ∈ (copy alphaPath.1 t).edgeSet :=
  (cyclic_decomposition alphaPath.1 (by decide)).2.2.1 e
example (t : ZMod 5) : Nonempty (path ≃g (copy alphaPath.1 t).coe) := ⟨copyIso alphaPath.1 t⟩

-- Size zero is a labeling boundary, not a family of distinct nonempty cyclic blocks.
example : Alpha (⊥ : SimpleGraph (Fin 1)) 0 0 (fun _ => 0) :=
  (checkAlpha_iff ..).mp (by decide +kernel)

-- A four-cycle uses vertex labels 0,1,2,4. The edge differences, not the vertex labels,
-- must exhaust their respective positive interval.
private def square : SimpleGraph (Fin 4) := fromRel (fun a b => a.val < 2 ∧ 2 ≤ b.val)
private instance instDecidableRelSquareAdj : DecidableRel square.Adj := fun _ _ =>
    inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
private def squareLabel (v : Fin 4) := if v = 3 then 4 else v.val
example : checkAlpha square 4 1 squareLabel = true ∧ ∀ v, squareLabel v ≠ 3 := by decide +kernel

-- The raw fold does not reject a reused root. It yields size one but still only one
-- vertex, with a diagonal pair as its recorded edge and a nonzero label at its tip.
private abbrev repeated := run (start (0 : Fin 1)) [(0, false)]
example : repeated.size = 1 ∧ repeated.seen.card = 1 ∧ repeated.lab repeated.root = 1 ∧
    s((0 : Fin 1), 0) ∈ repeated.edges := by decide +kernel

end GracefulCaterpillarTest
