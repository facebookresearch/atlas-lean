/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PartialTrace
public import PhyslibExt.QuantumInfo.Channels

/-!
# No-signalling under a local quantum channel

A channel on the second register leaves the first register's marginal unchanged.

## i. Overview

The partial trace is characterized by its values on tensor products of matrices.
Composing it with a local trace-preserving map gives those same values, even when the
input and output dimensions differ. This argument does not require a product state.

## ii. Key results

* `partialTraceRight_id_kron` uses only trace preservation of the linear map.
* `traceRight_id_prod` states no-signalling as an equality of quantum states.

## iii. Table of contents

* A. Partial trace after a local map
* B. No-signalling for states

## iv. References

* [J. Watrous, *The Theory of Quantum Information*
  (§2.1.3, (2.33), and Definition 2.13)][watrous2018theory]
-/

public section

namespace PhyslibExt.QuantumInfo.Channels

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

variable {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y'] [DecidableEq X] [DecidableEq Y]

/-! ## A. Partial trace after a local map -/

/-- For finite index sets `X`, `Y`, `Y'` and a trace-preserving complex linear map `Ψ`
from matrices on `Y` to matrices on `Y'`, applying `id ⊗ Ψ` to any matrix on `X × Y`
and tracing out `Y'` gives the partial trace over `Y` of the original matrix.
No positivity assumption is needed, and empty index sets are allowed. -/
lemma partialTraceRight_id_kron (Ψ : MatrixMap Y Y' ℂ) (hΨ : Ψ.IsTracePreserving)
    (M : Matrix (X × Y) (X × Y) ℂ) :
    partialTraceRight (((MatrixMap.id X ℂ).kron Ψ) M) = partialTraceRight M := by
  obtain ⟨R, hR, huniq⟩ := (partialTrace_unique_of_kronecker (m := X) (n := Y) (𝕜 := ℂ)).2
  obtain ⟨R', hR', -⟩ := (partialTrace_unique_of_kronecker (m := X) (n := Y') (𝕜 := ℂ)).2
  have h : R'.comp ((MatrixMap.id X ℂ).kron Ψ) = R := by
    apply (huniq _).mp
    intro A B
    rw [LinearMap.comp_apply, MatrixMap.kron_map_of_kron_state, hR', partialTraceRight_kronecker,
      hΨ B]
    rfl
  simpa only [LinearMap.comp_apply, hR', hR] using LinearMap.congr_fun h M

/-! ## B. No-signalling for states -/

/-- **No-signalling for local operations.** For any joint state `ρ` of finite systems `X` and
`Y` and any completely positive, trace-preserving channel `Ψ` from `Y` to a finite system `Y'`,
applying `Ψ` to `Y` alone preserves the reduced state of `X`. The entire output `Y'` is
traced out, including any measurement record; there is no conditioning on an outcome.

Source: [J. Watrous, *The Theory of Quantum Information*
(§2.1.3, (2.33), and Definition 2.13)][watrous2018theory] for the partial trace and the channel
conditions. The identity is derived here. -/
theorem traceRight_id_prod [DecidableEq Y'] (ρ : MState (X × Y)) (Ψ : CPTPMap Y Y') :
    ((CPTPMap.id (dIn := X) ⊗ᶜᵖ Ψ) ρ).traceRight = ρ.traceRight := by
  apply MState.ext_m
  exact partialTraceRight_id_kron Ψ.map Ψ.TP ρ.m

end PhyslibExt.QuantumInfo.Channels
