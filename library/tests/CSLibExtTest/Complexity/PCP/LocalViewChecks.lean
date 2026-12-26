/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.LocalViewChecks
meta import CSLibExt.Complexity.PCP.LocalViewChecks
import Mathlib.Tactic.NormNum

open Cslib.Complexity.LocalView MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

-- The predicate requests opposite values at two slots naming the very same variable.
private def contrary : Instance 1 1 2 := ⟨fun _ _ ↦ 0, fun _ w ↦ decide (w 0 ≠ w 1)⟩

#guard compile contrary ==
  (2, 4, [(1, 0, [(1, 1), (2, 0)]), (1, 0, [(1, 0), (2, 1)])])

-- No choice of values for the new auxiliary variable can pass both incidence checks.
example (s : Fin 2 → Fin 4) : cspVal (compile contrary) s ≤ 1 / 2 := by
  have h := compile_sound contrary (by decide) (by decide) (ε := 1) (by
    intro u; norm_num [contrary, Function.comp_def]) s
  norm_num at h ⊢; exact h

-- An everywhere-false local table still emits its checks, with no allowed label pairs.
example (v : Fin 1 → Fin 2) :
    (compile (Instance.mk (m := 1) (fun _ ↦ v) (fun _ _ ↦ false))).2.2.length = 1 :=
  (compile_complete _ (by decide)).2.1
