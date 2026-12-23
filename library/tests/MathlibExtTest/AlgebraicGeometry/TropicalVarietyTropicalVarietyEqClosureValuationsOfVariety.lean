/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.TropicalVarietyTropicalVarietyEqClosureValuationsOfVariety
import Mathlib.Algebra.MonoidAlgebra.Basic

open MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

namespace MathlibExtTest.AlgebraicGeometry

namespace TropicalVarietyTropicalVarietyEqClosureValuationsOfVariety

variable {K : Type*} [Field K]

private def character (a : Kˣ) : Multiplicative (Fin 1 → ℤ) →* K where
  toFun u := ((a ^ u.toAdd 0 : Kˣ) : K)
  map_one' := by simp
  map_mul' u v := by simp [zpow_add]

private noncomputable def torusEval (a : Kˣ) : LaurentPoly K 1 →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Fin 1 → ℤ) (character a)

private lemma torusEval_eq (a : Kˣ) (y : Fin 1 → Kˣ) (hy : y 0 = a) (f : LaurentPoly K 1) :
    evalTorus f y = torusEval a f := by
  simp [evalTorus, torusEval, AddMonoidAlgebra.lift_apply, character, smul_eq_mul, hy]

-- The ideal of a specified torus point has a singleton tropical variety.
example [IsAlgClosed K] (v : AddValuation K (WithTop ℝ))
    (hv : ∃ x : K, x ≠ 0 ∧ v x ≠ 0) (a : Kˣ) {r : ℝ} (ha : v (a : K) = r) :
    tropicalVariety v (RingHom.ker (torusEval a).toRingHom) = {fun _ ↦ r} := by
  rw [tropicalVariety_eq_closure_valuationsOfVariety v hv]
  suffices valuationsOfVariety v (RingHom.ker (torusEval a).toRingHom) = {fun _ ↦ r} by
    rw [this, isClosed_singleton.closure_eq]
  ext w
  constructor
  · rintro ⟨y, hy, hw⟩
    let f : LaurentPoly K 1 := AddMonoidAlgebra.single (fun _ ↦ 1) 1 -
      AddMonoidAlgebra.single 0 (a : K)
    have hf : f ∈ RingHom.ker (torusEval a).toRingHom := by
      change torusEval a f = 0
      simp [f, torusEval, AddMonoidAlgebra.lift_single, character]
    have hroot := hy f hf
    rw [torusEval_eq (y 0) y rfl] at hroot
    have hy₀ : (y 0 : K) = (a : K) := by
      simpa [f, torusEval, AddMonoidAlgebra.lift_single, character, sub_eq_zero] using hroot
    apply Set.mem_singleton_iff.mpr
    funext i
    rw [Subsingleton.elim i 0]
    exact WithTop.coe_injective ((hw 0).symm.trans (hy₀ ▸ ha))
  · rintro rfl
    refine ⟨fun _ ↦ a, fun f hf ↦ ?_, fun _ ↦ ha⟩
    rw [torusEval_eq a _ rfl]
    exact hf

end TropicalVarietyTropicalVarietyEqClosureValuationsOfVariety

end MathlibExtTest.AlgebraicGeometry
