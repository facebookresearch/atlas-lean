/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourBitRunOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b c d : ℚ) :
    let E := fun (p : ℚ) (f : Bool → ℚ) => (1-p)*f false+p*f true
    let flag := fun u : Bool => if u then (1:ℚ) else 0
    let run := fun i j k l : Bool => (i && j && k) || (j && k && l)
    let avg := fun f : Bool → Bool → Bool → Bool → ℚ =>
      E a fun i => E b fun j => E c fun k => E d fun l => f i j k l
    avg (fun i j k l => flag (run i j k l))=a*b*c+b*c*d-a*b*c*d ∧
      avg (fun i j k l => flag (run (!i) (!j) (!k) (!l)))=
        (1-b)*(1-c)*((1-a)+(1-d)-(1-a)*(1-d)) ∧
      avg (fun i j k l => flag (i && j)+flag (j && k)+flag (k && l))=a*b+b*c+c*d := by
  intro E flag run avg; dsimp [avg,E,flag,run]; exact ⟨by ring,by ring,by ring⟩
