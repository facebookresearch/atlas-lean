/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorPower.ContractAlternating

/-!
# Contraction after antisymmetrization in degree two

Check the relative minus sign after applying the exterior projection.
-/

open TensorPower exteriorPower

example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (l : M →ₗ[R] R) (a : Fin 2 → M) :
    exteriorProjection R M 1 (contract l 1 (toTensorPower R M 2 (ιMulti R 2 a))) =
      l (a 0) • ιMulti R 1 (fun _ => a 1) - l (a 1) • ιMulti R 1 (fun _ => a 0) := by
  rw [contract_toTensorPower_ιMulti, Fin.sum_univ_two]
  have h (i : Fin 2) : (fun j : Fin 1 => a (i.succAbove j)) = fun _ => a (i.succAbove 0) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  simp [sub_eq_add_neg, h,
    show (fun i : Fin 1 => a i.succ) = fun _ => a 1 from funext fun i => by fin_cases i; rfl,
    show (1 : Fin 2).succAbove 0 = 0 from rfl]
