/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The Euclidean division step for resultants

Over a field, if `F = q * G + r` with `G ≠ 0`, `deg G ≤ deg F` and `deg r < deg G`, then
`Res(G, F) = lc(G) ^ (deg F - deg r) * Res(G, r)`. This is the step of the Euclidean algorithm for
resultants, obtained from `Polynomial.resultant_add_mul_right` and
`Polynomial.resultant_add_right_deg`.

## Main results

* `Polynomial.resultant_eq_leadingCoeff_pow_mul_resultant_of_eq_mul_add`
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- If `F = q * G + r`, `G ≠ 0`, `G.natDegree ≤ F.natDegree` and `r.natDegree < G.natDegree`, then
`G.resultant F = G.leadingCoeff ^ (F.natDegree - r.natDegree) * G.resultant r`. -/
theorem resultant_eq_leadingCoeff_pow_mul_resultant_of_eq_mul_add {K : Type*} [Field K] {G F q r : K[X]}
    (hF : F = q * G + r)
    (hG : G ≠ 0)
    (hGF : G.natDegree ≤ F.natDegree)
    (hrdeg : r.natDegree < G.natDegree) :
    G.resultant F = G.leadingCoeff ^ (F.natDegree - r.natDegree) * G.resultant r := by
  have hq : q ≠ 0 := by
    intro hq0
    have hFr : F = r := by rw [hF, hq0, zero_mul, zero_add]
    have : F.natDegree = r.natDegree := congr_arg natDegree hFr
    omega
  have hGq : (G * q).natDegree = G.natDegree + q.natDegree := natDegree_mul hG hq
  have hrGq : r.natDegree < (G * q).natDegree := by omega
  have hF' : F = r + G * q := by rw [hF]; ring
  have hnd : (r + G * q).natDegree = G.natDegree + q.natDegree :=
    (natDegree_add_eq_right_of_natDegree_lt hrGq).trans hGq
  have hqd : q.natDegree + G.natDegree ≤ (r + G * q).natDegree := by omega
  suffices h : G.resultant (r + G * q) =
      G.leadingCoeff ^ ((r + G * q).natDegree - r.natDegree) * G.resultant r by
    rwa [← hF'] at h
  have h1 := resultant_add_mul_right G r q G.natDegree (r + G * q).natDegree hqd le_rfl
  rw [show G.resultant (r + G * q) = resultant G (r + G * q) G.natDegree (r + G * q).natDegree from rfl, h1]
  have h2 : (r + G * q).natDegree = r.natDegree + ((r + G * q).natDegree - r.natDegree) := by omega
  conv_lhs => rw [h2]
  rw [resultant_add_right_deg G r G.natDegree r.natDegree ((r + G * q).natDegree - r.natDegree) le_rfl]
  rfl

end Polynomial
