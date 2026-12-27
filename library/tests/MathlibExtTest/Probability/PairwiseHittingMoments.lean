/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairwiseHittingMoments
import Mathlib.Tactic

namespace HittingMomentsTest
open ProbabilityTheory.HittingMoments Finset Matrix

-- Two zero masks, the six possible pairs, and the four possible triples. Each position
-- occurs six times and every pair three times; no independence of all four is implied.
private def mask : Fin 12 → ℕ := ![0,0,3,5,9,6,10,12,7,11,13,14]
private def hit (i : Fin 4) (s : Fin 12) := (mask s).testBit i.val

example : (∀ i, (univ.filter fun s ↦ hit i s).card = 6) ∧
    (∀ i k, i ≠ k → (univ.filter fun s ↦ hit i s && hit k s).card = 3) ∧
    (univ.filter fun s ↦ 0 < count hit s).card = 10 := by decide +kernel

-- For j=2 the integer bound is exact, 5/6, strictly better than the real-valued second
-- moment estimate 4/5. Establish tightness by testing the equality condition of the theorem.
example : mean (fun _ : Fin 12 ↦ 1/12) (fun s ↦ if count hit s = 0 then 0 else 1) = 5/6 ∧
    (4/5 : ℝ) < 5/6 := by
  let w (_ : Fin 12) := (1/12:ℝ)
  have prob (f : Fin 12 → Bool) : mean w (fun s ↦ if f s then 1 else 0) =
      ((univ.filter (f ·)).card : ℝ) / 12 := by
    simp [mean, w, mul_ite, ← sum_filter, div_eq_mul_inv]
  have single (i : Fin 4) := (by decide +kernel : ∀ i, (univ.filter fun s ↦ hit i s).card = 6) i
  have pair := (by decide +kernel : ∀ i k, i ≠ k → (univ.filter fun s ↦ hit i s && hit k s).card = 3)
  have h := sampler w (by intro; norm_num [w]) hit (1/2)
    (by intro i; rw [prob,single]; norm_num)
    (by intro i k ne; rw [prob,pair i k ne]; norm_num) 2 (by decide)
  have val := h.2.mpr (fun s _ ↦ (by decide +kernel : ∀ s, count hit s = 0 ∨
    count hit s = 2 ∨ count hit s = 2+1) s)
  constructor
  · change mean w _ = _; norm_num at val; linarith
  · norm_num

end HittingMomentsTest
