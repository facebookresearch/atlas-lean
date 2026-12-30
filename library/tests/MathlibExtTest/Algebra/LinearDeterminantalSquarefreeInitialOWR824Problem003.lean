/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.LinearDeterminantalSquarefreeInitialOWR824Problem003

open MathlibExt.Algebra.LinearDeterminantalSquarefreeInitialOWR824Problem003Wanted

-- A rank-deficient coefficient matrix is allowed, as is an arbitrary term order.
example (o : MonomialOrder.{0, 0} (Fin 2 × Fin 2)) :
    IsRowSquarefree (initialIdeal o (twoMinorsIdeal (concaMatrix
      (fun i j k : Fin 2 => if i = 0 ∨ j = k then (1 : ℚ) else 0)))) :=
  concaSquarefreeInitialIdeal_holds ℚ 2 2 le_rfl _ o

example (o : MonomialOrder.{0, 0} (Fin 0 × Fin 0)) (a : Fin 0 → Fin 0 → Fin 0 → ℚ) :
    IsRowSquarefree (initialIdeal o (twoMinorsIdeal (concaMatrix a))) :=
  concaSquarefreeInitialIdeal_holds ℚ 0 0 le_rfl a o
