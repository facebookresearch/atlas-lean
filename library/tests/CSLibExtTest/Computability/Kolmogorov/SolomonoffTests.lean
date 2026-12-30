/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff

open Cslib.Solomonoff Cslib.Decidability

variable {X : Type} [Fintype X] [Primcodable X] [Nontrivial X] (U : Machine X) (hu : Universal U)

noncomputable example : {v : Values X // Laws U v} := solomonoffPrior U hu

example (x y : List X) :
    (solomonoffPrior U hu).val.condBar x y = mixture U (x ++ y) / mixture U x :=
  rfl

example (x : List X) : 0 < (solomonoffPrior U hu).val.M x := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := (solomonoffPrior U hu).property
  exact (h x).1.trans_le (h x).2

example :
    let v := (solomonoffPrior U hu).val
    LowerSemicomputable v.M ∧ LimitComputable v.M ∧ TM2Recognizable (strictCut v.M) ∧
      ¬ UniformlyComputable v.M := by
  obtain ⟨_, _, _, _, _, _, _, _, hs, hd, hr, hn⟩ := (solomonoffPrior U hu).property
  exact ⟨hs, hd, hr, fun hf => hn (upperCut_recognizable hf)⟩

example (A : Type) [Fintype A] [Nontrivial A] :
    letI := Primcodable.ofEquiv _ (Fintype.equivFin A)
    ∃ T : Machine A, Universal T ∧ ∃ v, Laws T v := by
  let := Primcodable.ofEquiv _ (Fintype.equivFin A)
  obtain ⟨T, h⟩ := exists_universal A
  exact ⟨T, h, _, (solomonoffPrior T h).property⟩
