/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LovaszExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Vertex and interior checks for the threshold integral -/

namespace MathlibExtTest.Combinatorics.LovaszExtension

open MathlibExt.Combinatorics.LovaszExtensionWanted Set

private abbrev I := Icc (0 : ℝ) 1

private noncomputable def vertex {E : Type*} (A : Finset E) (e : E) : I := by
  classical
  exact if e ∈ A then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

-- At each characteristic vector we get back the set function, including at the empty set.
example {E : Type*} [Fintype E] (A : Finset E) (f : Finset E → ℝ) (hf : f ∅ = 0) :
    (lovaszExtension E f hf).val (vertex A) = f A := by
  classical
  rw [(lovaszExtension E f hf).property]
  calc
    _ = ∫ _ in (0 : ℝ)..1, f A := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le zero_le_one] at ht
      apply congrArg f
      ext e
      by_cases he : e ∈ A <;> simp [vertex, he, ht.2.le, not_le_of_gt ht.1]
    _ = f A := by simp [intervalIntegral.integral_const]

-- On two elements, give value one only to the full set. Its Lovász extension is
-- min(x₀,x₁): the two coordinates are tested against the same threshold.
private noncomputable def both (A : Finset (Fin 2)) : ℝ := if A = Finset.univ then 1 else 0

private lemma both_empty : both ∅ = 0 := by
  simp [both, show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide]

private lemma both_eq_min (x : Fin 2 → I) : (lovaszExtension _ both both_empty).val x =
    min (x 0 : ℝ) (x 1 : ℝ) := by
  classical
  let a : ℝ := min (x 0 : ℝ) (x 1 : ℝ)
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (x 0).property.1 (x 1).property.1, (min_le_left ..).trans (x 0).property.2⟩
  have full (t : ℝ) : (Finset.univ.filter fun e ↦ t ≤ (x e : ℝ)) = Finset.univ ↔ t ≤ a := by
    rw [Finset.filter_eq_self]
    constructor
    · intro h
      exact le_min (h 0 (Finset.mem_univ _)) (h 1 (Finset.mem_univ _))
    · intro h e _
      fin_cases e
      · exact h.trans (min_le_left ..)
      · exact h.trans (min_le_right ..)
  rw [(lovaszExtension _ both both_empty).property]
  calc
    _ = ∫ t in (0 : ℝ)..1, {t : ℝ | t ≤ a}.indicator (fun _ ↦ (1 : ℝ)) t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [both, full, Set.indicator_apply, Set.mem_ofPred_eq]
    _ = a := by rw [intervalIntegral.integral_indicator ha, intervalIntegral.integral_const]; simp

-- In particular the value at (1/2, 3/4) is 1/2, not the independent-sampling value 3/8.
example : (lovaszExtension _ both both_empty).val
    (fun i : Fin 2 ↦ if i = 0 then ⟨1 / 2, by norm_num⟩ else ⟨3 / 4, by norm_num⟩) = 1 / 2 := by
  rw [both_eq_min]
  norm_num

-- Independent inclusions have four product weights. For 0 ≤ a, b ≤ 1 this is a finite
-- expectation, not a second threshold integral; elsewhere it is a polynomial. For unanimity
-- only the full-set term survives.
private noncomputable def independentMean (a b : ℝ) (f : Finset (Fin 2) → ℝ) : ℝ :=
  (1-a)*(1-b)*f ∅ + a*(1-b)*f {0} + (1-a)*b*f {1} + a*b*f Finset.univ

private lemma independent_both (a b : ℝ) : independentMean a b both = a*b := by
  have he : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  simp [independentMean, both, he, h0, h1]

example : let x : Fin 2 → I := fun i ↦
      if i = 0 then ⟨1 / 2, by norm_num⟩ else ⟨3 / 4, by norm_num⟩
    (lovaszExtension _ both both_empty).val x = 1 / 2 ∧
      independentMean (x 0) (x 1) both = 3 / 8 ∧
      (lovaszExtension _ both both_empty).val x ≠ independentMean (x 0) (x 1) both := by
  dsimp only
  rw [both_eq_min, independent_both]
  norm_num

end MathlibExtTest.Combinatorics.LovaszExtension
