/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.SameSourceOutputExtension
import Mathlib.Tactic

/-! # A certified output extension, and why marginal extraction is insufficient -/

namespace MathlibExt.InformationTheory.SameSourceOutputExtensionTest
open SameSourceOutputExtension Finset

private abbrev X := Bool × Fin 8
private def F (x : X) (_ : Unit) := x.1
private def G (x : X) (t : Bool) := if x = (false,0) then false else t

-- At cap 1/16 the law is uniform. Reading its first bit is a seedless perfect extractor.
private theorem first_ok : Extracts (1/16) 0 F := by
  intro P hbounds hs
  have hu : ∀ x, P x = 1/16 := fun x ↦ (sum_eq_sum_iff_of_le (fun x _ ↦ (hbounds x).2)).mp
    (by rw [hs]; norm_num [Fintype.card_prod]) x (mem_univ _)
  have h (b : Bool) : output F P b = 1/2 := by
    cases b <;> norm_num [output_eq_sum, F, hu, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [one_div]
  change (∑ b, |output F P b - uniform b|) / 2 ≤ _
  norm_num [h, uniform, PublicSeedReuse.uniform]

-- The second extractor is imperfect on exactly one input: there it always emits false.
-- Its error for an arbitrary input distribution is precisely half that input's probability.
private theorem second_tv (P : X → ℝ) (hP : Law P) : tv (output G P) uniform = P (false,0) / 2 := by
  let f (b : Bool) : ℝ := if b then -(1/2) else 1/2
  have hfrac (x : X) (a : Bool) : frac G x a = 1/2 + (if x = (false,0) then f a else 0) := by
    by_cases hx : x = (false,0) <;> cases a <;> norm_num [frac, G, hx, f] <;> decide
  have hat (a : Bool) : output G P a = 1/2 + P (false,0) * f a := by
    rw [output_eq_sum]; change (∑ x, P x * frac G x a) = _
    simp_rw [hfrac, mul_add]; rw [sum_add_distrib, ← sum_mul, hP.2]
    simp [mul_ite]
  simp only [tv_eq, Fintype.sum_bool, hat]
  norm_num [uniform, PublicSeedReuse.uniform, f, abs_of_nonneg (hP.1 _)]
  ring

-- η=1/4 changes the atom cap from 1/16 to 1/2. The certified pair retains both bits,
-- uses just one external random bit, and has error ≤1/2 for every admissible source.
example : Extracts (1/16) (1/2) (fun x (v : Unit × Bool) ↦ (F x v.1, G x v.2)) := by
  have hG : Extracts ((1/16) * Fintype.card Bool / (1/4)) (1/4) G := by
    intro P htotal hs
    have hp : Law P := ⟨fun x ↦ (htotal x).1, hs⟩
    simp only [one_div]
    change (∑ b, |output G P b - uniform b|) / 2 ≤ _
    rw [← tv_eq (output G P) uniform]
    rw [second_tv P hp]; have h := (htotal (false,0)).2; norm_num at h; linarith
  convert extension F G (by norm_num : (0 : ℝ) < 1/4) (by norm_num) first_ok hG using 1; norm_num

-- Failure to account for leaked entropy: repeat the first projection on a uniform source.
-- Both extractions alone are perfect; the output pair is on the diagonal, at distance 1/2.
example : tv (output (fun x (v : Unit × Unit) ↦ (F x v.1, F x v.2)) uniform) uniform = 1/2 := by
  norm_num [tv_eq, output_eq_sum, uniform, PublicSeedReuse.uniform, F,
    Fintype.card_prod, Fintype.sum_prod_type, Fintype.sum_bool]

-- The exceptional-set bound concerns marginal mass, not the number of exceptional labels.
-- This observation is true only for input true and one seed in four; the posterior then
-- gives true probability 1, although that input had probability 1/2 before observation.
private def rare (x : Bool) (s : Fin 4) : Bool := x && decide (s = 0)
example : let M := output rare (uniform (X := Bool))
    (∑ a ∈ univ.filter (fun a ↦ M a < (1/2 : ℝ) / 2), M a) = 1/8 ∧
    uniform true * frac rare true true / M true = 1 := by
  have h (x y : Bool) : (univ.filter fun s : Fin 4 ↦ rare x s = y).card =
      (if x then (if y then 1 else 3) else (if y then 0 else 4)) := by
    cases x <;> cases y <;> decide
  norm_num [output_eq_sum, uniform, PublicSeedReuse.uniform, frac, Fintype.sum_bool, sum_filter, h]

end MathlibExt.InformationTheory.SameSourceOutputExtensionTest
