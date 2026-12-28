/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolynomialJetSampling
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Unequal jet multiplicities in characteristic two

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Proposition 3.33, p. 72, concerns ordinary evaluations at
distinct sites. The higher-order example and small-degree failure below are verified here.
-/

open Polynomial Finset MathlibExt.InformationTheory.PolynomialJetSampling

namespace MathlibExtTest.PolynomialJetSampling

/-- **Four jets of a binary square.** Take $X^2$ over the binary field, with three jet
entries at zero and one at one. The order-two Hasse value at zero is one although the
ordinary second derivative is zero. With degree cutoff $d$ this target has no seeds for
$d≤2$, one for $d=3,4$, and $2^{d-4}$ for $d≥4$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Construction 3.32 and Proposition 3.33, p. 72, use finite
fields without prescribing derivatives. The binary Hasse-jet counts are derived here. -/
public theorem binary_square :
    let x (i : Bool) : ZMod 2 := if i then 1 else 0
    let m (i : Bool) := if i then 1 else 3
    let f : (ZMod 2)[X] := X ^ 2
    let t := jets x m f
    t false 2 = 1 ∧ t true 0 = 1 ∧ f.derivative.derivative = 0 ∧
      ∀ d : ℕ, (univ.filter fun c ↦ sample x m d c = t).card =
        if 2 < d then 2 ^ (d - 4) else 0 := by
  intro x m f t
  have hx : Function.Injective x := fun i j ↦ (by decide : ∀ i j : Bool, x i = x j → i = j) i j
  have hM : ∑ i, m i = 4 := by decide
  have hdeg : f.degree = 2 := by simp [f]
  let r : degreeLT (ZMod 2) (∑ i, m i) := ⟨f, mem_degreeLT.mpr (by rw [hM, hdeg]; decide)⟩
  have he : (interpolate x hx m).symm t = r := (interpolate x hx m).symm_apply_eq.mpr
    (by rw [interp_apply])
  refine ⟨?_, ?_, ?_, fun d ↦ ?_⟩
  · change (hasseDeriv 2 f).eval 0 = 1
    rw [← taylor_coeff, taylor_zero]; simp [f]
  · change (hasseDeriv 0 f).eval 1 = 1; simp [f]
  · have h : (1 + 1 : (ZMod 2)[X]) = 0 := by
      simpa only [map_add, map_one, map_zero] using congrArg (C : ZMod 2 → (ZMod 2)[X])
        (by decide : (1 + 1 : ZMod 2) = 0)
    simpa [f] using h
  · rw [fiber_count x hx, he, show r.val.degree = 2 from hdeg, hM]; simp [ZMod.card]

end MathlibExtTest.PolynomialJetSampling
