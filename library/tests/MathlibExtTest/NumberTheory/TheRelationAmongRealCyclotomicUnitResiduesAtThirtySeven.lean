/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheRelationAmongRealCyclotomicUnitResiduesAtThirtySeven

open Polynomial Finset MetaMathlibExt

example :
    let F := ZMod 37
    let z := AdjoinRoot.root (cyclotomic 37 F)
    let u (i : Fin 17) :=
      let k := i.val + 2
      (z ^ (((38 - k) * 19) % 37) * ∑ j ∈ range k, z ^ j) ^ 36
    Nat.card (Set.range (fun v : Fin 17 → F ↦ ∏ i, u i ^ (v i).val)) = 37 ^ 16 :=
  relation_among_real_cyclotomic_unit_residues_at_thirty_seven.2.2.1

example :
    let F := ZMod 37
    let z := AdjoinRoot.root (cyclotomic 37 F)
    let exps : Fin 17 → F := ![34, 1, 26, 10, 16, 10, 9, 7, 12, 9, 34, 26, 12, 33, 33, 7, 1]
    let u (i : Fin 17) :=
      let k := i.val + 2
      (z ^ (((38 - k) * 19) % 37) * ∑ j ∈ range k, z ^ j) ^ 36
    (∏ i, u i ^ (exps i).val) = 1 := by
  apply (relation_among_real_cyclotomic_unit_residues_at_thirty_seven.2.2.2 _).mpr
  exact ⟨1, (one_smul _ _).symm⟩
