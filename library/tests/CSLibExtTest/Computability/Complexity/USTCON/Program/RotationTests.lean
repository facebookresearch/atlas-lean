/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Rotation
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Rotation

/-! Tests for the rotation evaluator: the numeric recursion, the stack machine and the term,
compared with `reingoldFamily` on a small `H` on `Fin 16` and a small `G₀` on `Fin 3`. -/

namespace Cslib.Complexity.USTCON.Program.RotationTests

open Cslib.Complexity.LogReg

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

/-- A rotation map on `Fin 16` with labels `Fin 2`: label `0` reverses, label `1` adds `8`. -/
def testH : RotationMap (Fin (2 ^ 4)) (Fin 2) where
  rot p := (if p.2.val = 0 then p.1.rev else ⟨(p.1.val + 8) % 16, by omega⟩, p.2)
  rot_rot := by decide

/-- A rotation map on `Fin 3` with labels `Fin 2 × Fin 2`: the labels are swapped, and the
vertex is reversed unless the two labels agree. -/
def testG : RotationMap (Fin 3) (Fin 2 × Fin 2) where
  rot p := (if p.2.1 = p.2.2 then p.1 else p.1.rev, (p.2.2, p.2.1))
  rot_rot := by decide

/-- The rotation map of `testG` on numbers, by a table on `4 V + L`. -/
def testGFun (j : Fin 2) (r : ℕ) : ℕ :=
  if h : r / 4 < 3 ∧ r % 4 / 2 < 2 ∧ r % 2 < 2 then
    if j = 0 then (testG.rot (⟨r / 4, h.1⟩, (⟨r % 4 / 2, h.2.1⟩, ⟨r % 2, h.2.2⟩))).1.val
    else (finProdFinEquiv (testG.rot (⟨r / 4, h.1⟩, (⟨r % 4 / 2, h.2.1⟩, ⟨r % 2, h.2.2⟩))).2).val
  else 0

/-- Terms for the base rotation of `testG`. -/
def testBase (j : Fin 2) : Tm 2 :=
  Tm.app (Tm.table (testGFun j) 12) ![Tm.add (Tm.mul (Tm.v 0) (Tm.const 4)) (Tm.v 1)]

-- The base terms compute `testG`.
#guard ∀ v : Fin 3, ∀ l : Fin 2 × Fin 2,
  Tm.eval (testBase 0) [] ![v.val, (finProdFinEquiv l).val] = (testG.rot (v, l)).1.val ∧
    Tm.eval (testBase 1) [] ![v.val, (finProdFinEquiv l).val] =
      (finProdFinEquiv (testG.rot (v, l)).2).val

-- The table of `H`.
#guard ∀ k : Fin (2 ^ 4), ∀ i : Fin 2,
  Tm.eval (hTable testH) [] ![k.val * 2 + i.val] =
    (testH.rot (k, i)).1.val * 2 + (testH.rot (k, i)).2.val

-- The label numbers of the numeric recursion stay below `4` at levels `0`, `1` and `2`.
#guard ∀ t ∈ [0, 1, 2], ∀ V < 3 * 16 ^ t, ∀ L < 4,
  (rotN 2 (baseFun testBase []) (tabFun (hTable testH) []) t V L).2 < 4

-- The numeric recursion agrees with `reingoldFamily` at levels `0`, `1` and `2`.
#guard ∀ v : ReingoldVertex (Fin 3) (Fin (2 ^ 4)) 0, ∀ l : Fin 2 × Fin 2,
  rotN 2 (baseFun testBase []) (tabFun (hTable testH) []) 0 (vtxNum 0 v) (finProdFinEquiv l).val =
    (vtxNum 0 ((reingoldFamily testG testH (labelEquiv 2) 0).rot (v, l)).1,
      (finProdFinEquiv ((reingoldFamily testG testH (labelEquiv 2) 0).rot (v, l)).2).val)

#guard ∀ v : ReingoldVertex (Fin 3) (Fin (2 ^ 4)) 1, ∀ l : Fin 2 × Fin 2,
  rotN 2 (baseFun testBase []) (tabFun (hTable testH) []) 1 (vtxNum 1 v) (finProdFinEquiv l).val =
    (vtxNum 1 ((reingoldFamily testG testH (labelEquiv 2) 1).rot (v, l)).1,
      (finProdFinEquiv ((reingoldFamily testG testH (labelEquiv 2) 1).rot (v, l)).2).val)

#guard ∀ v : ReingoldVertex (Fin 3) (Fin (2 ^ 4)) 2, ∀ l : Fin 2 × Fin 2,
  rotN 2 (baseFun testBase []) (tabFun (hTable testH) []) 2 (vtxNum 2 v) (finProdFinEquiv l).val =
    (vtxNum 2 ((reingoldFamily testG testH (labelEquiv 2) 2).rot (v, l)).1,
      (finProdFinEquiv ((reingoldFamily testG testH (labelEquiv 2) 2).rot (v, l)).2).val)

-- The stack machine of `rotT` computes `reingoldFamily` on every vertex and label of levels `1`
-- and `2` in `2^(t + 2)` steps. (`Tm.eval` keeps loop accumulators as closures, so the term
-- itself is not evaluated here; `eval_rotStepTm` and `eval_rotT_of` connect it to the machine.)
#guard ∀ v : ReingoldVertex (Fin 3) (Fin (2 ^ 4)) 1, ∀ l : Fin 2 × Fin 2,
  let s := (rotStep 2 1 (baseFun testBase []) (tabFun (hTable testH) []))^[2 ^ 3]
    (rotInit 1 (vtxNum 1 v) (finProdFinEquiv l).val)
  s.mode = 1 ∧ s.lvl = 1 ∧ s.stk = 0 ∧
    s.vtx = vtxNum 1 ((reingoldFamily testG testH (labelEquiv 2) 1).rot (v, l)).1 ∧
    s.lab = (finProdFinEquiv ((reingoldFamily testG testH (labelEquiv 2) 1).rot (v, l)).2).val

#guard ∀ v : ReingoldVertex (Fin 3) (Fin (2 ^ 4)) 2, ∀ l : Fin 2 × Fin 2,
  let s := (rotStep 2 2 (baseFun testBase []) (tabFun (hTable testH) []))^[2 ^ 4]
    (rotInit 2 (vtxNum 2 v) (finProdFinEquiv l).val)
  s.mode = 1 ∧ s.lvl = 2 ∧ s.stk = 0 ∧
    s.vtx = vtxNum 2 ((reingoldFamily testG testH (labelEquiv 2) 2).rot (v, l)).1 ∧
    s.lab = (finProdFinEquiv ((reingoldFamily testG testH (labelEquiv 2) 2).rot (v, l)).2).val

-- A call at level `2` returns after `rotSteps 2 = 13` steps.
#guard ((rotStep 2 2 (baseFun testBase []) (tabFun (hTable testH) []))^[rotSteps 2]
    ⟨0, 2, 100, 3, 0⟩).mode = 1

end Cslib.Complexity.USTCON.Program.RotationTests

#print axioms Cslib.Complexity.USTCON.Program.vtxNum_mk
#print axioms Cslib.Complexity.USTCON.Program.val_base
#print axioms Cslib.Complexity.USTCON.Program.vtxNum_injective
#print axioms Cslib.Complexity.USTCON.Program.rotN_spec
#print axioms Cslib.Complexity.USTCON.Program.rotStep_iterate_call
#print axioms Cslib.Complexity.USTCON.Program.rotInv_rotStep
#print axioms Cslib.Complexity.USTCON.Program.eval_hTable
#print axioms Cslib.Complexity.USTCON.Program.eval_rotT
#print axioms Cslib.Complexity.USTCON.Program.bounded_rotT
