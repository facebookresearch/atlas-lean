/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.CBCMACReduction

open Cslib.Crypto.Framework Cslib.Crypto.Modes

variable {X : Type} [grp : AddCommGroup X] (O : X → X) (x y : X)

example : (cbcMacReduction id (.liftBind [] (fun t => .pure t) :
    OracleComp (List X) X X)).queries O = [] := rfl

example : (cbcMacReduction id (.liftBind [x, y] (fun t => .liftBind [t] .pure) :
    OracleComp (List X) X X)).queries O = [0 + x, O (0 + x) + y, 0 + O (O (0 + x) + y)] := rfl

example {d : ℕ} (D : OracleComp (Fin d → X) X Bool) :
    (cbcMacReduction List.ofFn D).run O = D.run (cbcMac O) := by
  simp only [run_cbcMacReduction, cbcMacList_ofFn]

example {q d : ℕ} (D : OracleComp (Fin d → X) X Bool) (hD : FreeM.IsQueryBounded q D) :
    FreeM.IsQueryBounded (q * d) (cbcMacReduction List.ofFn D) :=
  isQueryBounded_cbcMacReduction List.ofFn (fun _ => by simp) hD
