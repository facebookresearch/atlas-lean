/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.StrongComponentSpectrum

/-! # A zero matrix has one support component per index -/

@[expose] public section

example {ι R : Type*} [Zero R] (i j : ι) :
    (0 : Matrix ι ι R).supportPredecessors i = (0 : Matrix ι ι R).supportPredecessors j ↔ i = j := by
  constructor
  · intro h
    have hp := ((0 : Matrix ι ι R).supportPredecessors_eq_iff i j).mp h |>.1
    change Relation.ReflTransGen (fun a b : ι => (0 : Matrix ι ι R) a b ≠ 0) i j at hp
    induction hp with
    | refl => rfl
    | tail _ e _ => exact (e rfl).elim
  · rintro rfl
    rfl
