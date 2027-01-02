/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.Reduction
public import CSLibExt.Computability.Complexity.QMA.Hardness.PolyTime

/-!
# QMA-hardness of the 2-local Hamiltonian problem

The hardness map of `Hardness.Reduction` is polynomial-time computable: the locality reduction
is a polynomial-time reducer, and the number of zero terms it appends is bounded by a polynomial
in the input length. Combined with the correctness of the map, every QMA promise problem reduces
in polynomial time to the 2-local Hamiltonian problem (`localHam_promiseReduces`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097
(arXiv:quant-ph/0406180).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

/-- **The locality reducer is polynomial-time.** -/
theorem isPolyTimeReducer_localityReducer : IsPolyTimeReducer localityReducer :=
  isPolyTimeReducer_reduce.congr fun _ _ _ => rfl

/-- **The hardness map is polynomial-time.** For all verifier data deciding a promise problem,
the hardness map is polynomial-time computable. -/
theorem hardRedPolyTime : HardRedPolyTime := fun V _ _ hV => by
  obtain ⟨Q, hQ⟩ := exists_padCount_le hV
  exact isPolyTime_hardRedWith_of isPolyTimeReducer_localityReducer hV.1 hQ

/-- **The 2-local Hamiltonian problem is QMA-hard.** Every QMA promise problem reduces in
polynomial time to the 2-local Hamiltonian problem.

Source: J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the local Hamiltonian problem,
SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180). -/
theorem localHam_promiseReduces {Yes No : Set (List Bool)} (h : QMAPromise Yes No) :
    PromiseReduces Yes No LocalHamYes LocalHamNo :=
  promiseReduces_localHam_of_hardRedPolyTime hardRedPolyTime h

end Cslib.Complexity.Classes.QMA.Hardness
