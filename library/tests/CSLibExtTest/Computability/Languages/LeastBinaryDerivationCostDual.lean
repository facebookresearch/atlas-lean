/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.LeastBinaryDerivationCostDual
public meta import CSLibExt.Computability.Languages.LeastBinaryDerivationCostDual

open ParsePotential Tree
private def t : Tree Bool := fork false 1 (leaf true 2) (leaf true 3)
#guard cost t == 6
#guard slacks (fun b => if b then 2 else 4) t == [1,0,1]
#guard slacks (fun b => if b then 0 else 1) (fork false 1 (leaf true 0) (leaf true 0)) == [0,0,0]
example : Feasible (fun a c => a=true ∧ 2≤c) (fun a l r c => a=false ∧ l=true ∧ r=true ∧ 1≤c)
    (fun a => if a then 2 else 5) := by constructor <;> grind
