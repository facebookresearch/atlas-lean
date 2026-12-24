/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ImplicitReader
meta import CSLibExt.Complexity.ImplicitReader

/-! # Execute the compiled directory on repeated, shifted and out-of-range reads -/

open Cslib.Complexity.ImplicitReader

private def fuel {Q R} (P : Reader Q R) (x : List Bool) : ℕ → Q → (R → ℕ) → Option (Option Bool)
  | 0, _, _ => none
  | d+1, q, v => match P.code q with
    | .ret b => some b
    | .set f z => fuel P x d z (fun i => value v (f i))
    | .test i k => fuel P x d (k (v i = 0)) v
    | .read i k => fuel P x d (k x[v i]?) v
-- The inner machine exposes the tail of the real word. The outer reads two consecutive
-- positions and returns their inequality, with end-of-word propagated at either read.
private def inner : Reader (Fin 2 ⊕ Option Bool) Unit := ⟨.inl 0, fun
  | .inl q => if q = 0 then .set (fun _ => .up ()) (.inl 1) else .read () Sum.inr
  | .inr b => .ret b⟩
private def outer : Reader (Option Bool ⊕ Bool ⊕ Option Bool) Unit := ⟨.inl none, fun
  | .inl none => .read () (fun b => b.elim (.inr (.inr none)) (fun v => .inl (some v)))
  | .inl (some b) => .set (fun _ => .up ()) (.inr (.inl b))
  | .inr (.inl b) => .read () (fun c => .inr (.inr (c.map (xor b))))
  | .inr (.inr v) => .ret v⟩
private def test (w : List Bool) (j : ℕ) :=
  let P := compose inner outer
  fuel P w 30 P.start (fun _ => j)
#guard test [true,false,true,false] 0 == some (some true)
#guard test [true,false,false,true] 0 == some (some false)
#guard test [true,false,false,true] 1 == some (some true)
#guard test [true,false,false,true] 2 == some none
#guard test [] 17 == some none
