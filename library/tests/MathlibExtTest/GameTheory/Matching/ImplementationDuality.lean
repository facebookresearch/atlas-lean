/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Matching.ImplementationDuality
import Mathlib.Tactic

/-!
# Tests for generating functions and implementation maps

* The quasilinear generating function with `f = 0` on one buyer type and one seller type:
  `ψ(y, x, u) = -u`, `Φv(x) = -v(y)` and `Ψu(y) = -u(x)`, so the Galois connection reads
  `u ≥ -v` if and only if `v ≥ -u`.
* Two buyer types and two seller types, where a buyer gains `1` from the seller of its own index
  and nothing from the other: with the transfers `v = 0`, the utilities `u = 1` and the identity
  assignment are implemented, and conversely.
* The generating function `f(x, y) - 2v`, which is not quasilinear, has the inverse
  `(f(x, y) - u) / 2`.
-/

namespace MathlibExtTest.GameTheory.Matching.ImplementationDuality

open MathlibExt.GameTheory.Matching.ImplementationDuality GeneratingFunction

/-! ### One buyer type and one seller type -/

private noncomputable def zeroQ : GeneratingFunction Unit Unit :=
  quasilinear (fun _ _ => 0) continuous_const

example (u : ℝ) : zeroQ.inv () () u = -u := by
  rw [zeroQ, quasilinear_inv]
  ring

example (v : Unit → ℝ) : zeroQ.implementationMapX v () = ((-v () : ℝ) : EReal) := by
  rw [implementationMapX, iSup_unique]
  congr 1
  change (0 : ℝ) - v () = -v ()
  ring

-- The Galois connection on one type each: `u ≥ -v` if and only if `v ≥ -u`.
example (u : Unit → ℝ) (v : Unit → ℝ) :
    (∀ x, zeroQ.implementationMapX v x ≤ u x) ↔ ∀ y, zeroQ.implementationMapY u y ≤ v y :=
  zeroQ.implementationMapX_le_iff u v

/-! ### Two buyer types and two seller types -/

private def gain (x y : Fin 2) : ℝ := if x = y then 1 else 0

private noncomputable def assignQ : GeneratingFunction (Fin 2) (Fin 2) :=
  quasilinear gain continuous_of_discreteTopology

-- With no transfers to sellers, each buyer type gets `1` from the seller of its own index.
example : assignQ.ImplementsX (fun _ => 0) (fun _ => 1) id := by
  intro x
  refine ⟨fun y => ?_, ?_⟩
  · change gain x y - 0 ≤ 1
    unfold gain
    split_ifs <;> norm_num
  · change gain x x - 0 = 1
    simp [gain]

-- Conversely, buyer utilities `1` leave each seller type `0` from the buyer of its own index.
example : assignQ.ImplementsY (fun _ => 1) (fun _ => 0) id := by
  intro y
  refine ⟨fun x => ?_, ?_⟩
  · rw [assignQ, quasilinear_inv]
    unfold gain
    split_ifs <;> norm_num
  · rw [assignQ, quasilinear_inv]
    simp [gain]

/-! ### A generating function that is not quasilinear -/

private noncomputable def doubled : GeneratingFunction (Fin 2) (Fin 2) where
  toFun x y v := gain x y - 2 * v
  continuous_toFun := by
    have h1 : Continuous fun p : Fin 2 × Fin 2 × ℝ => gain p.1 p.2.1 :=
      (continuous_of_discreteTopology (f := fun q : Fin 2 × Fin 2 => gain q.1 q.2)).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact h1.sub (continuous_const.mul (continuous_snd.comp continuous_snd))
  strictAnti_toFun x y _ _ h := by
    change gain x y - 2 * _ < gain x y - 2 * _
    linarith
  surjective_toFun x y u := ⟨(gain x y - u) / 2, by ring⟩

example (x y : Fin 2) (u : ℝ) : doubled.inv y x u = (gain x y - u) / 2 := by
  have h := doubled.apply_inv x y u
  change gain x y - 2 * doubled.inv y x u = u at h
  linarith

end MathlibExtTest.GameTheory.Matching.ImplementationDuality
