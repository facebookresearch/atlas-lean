/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairWalkFirstPassage
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # First visits on the fair product space -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleWalkFirstPassage Filter Set
open ProbabilityTheory.SimpleRandomWalkMaximum (walkPosition)

namespace MathlibExtTest.Probability.FairWalkFirstPassage

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half)
private abbrev X (i : ℕ) (ω : ℕ → Bool) := ω i
private abbrev S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
private noncomputable abbrev T (a : ℤ) := hittingAfter S {a} 0
private lemma hm (i) : Measurable (X i) := measurable_pi_apply i
private lemma hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma hl (i) : HasLaw (X i) (bernoulliMeasure true false half) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half) i).hasLaw

-- Level three cannot have been reached previously in the three favourable five-step words.
-- When the time equals the level, the all-up word is the only possibility.
example : P.real {ω | T 3 ω = 5} = 3 / 32 ∧ P.real {ω | T 4 ω = 4} = 1 / 16 := by
  constructor
  · convert firstPassage_ballot hm hi hl (p := 4) (q := 1) (by decide) using 1 <;>
      norm_num [Nat.choose, T, S]
  · convert firstPassage_ballot hm hi hl (p := 4) (q := 0) (by decide) using 1 <;>
      norm_num [Nat.choose, T, S]

-- A nontrivial Catalan mass (two admissible words), and a check of parity.
example : P.real {ω | T 1 ω = 5} = 1 / 16 ∧ P {ω | T 1 ω = 2} = 0 := by
  have h := firstPassage_one_law hm hi hl
  constructor
  · have hcat : catalan 2 = 2 := by
      have hc := succ_mul_catalan_eq_centralBinom 2
      norm_num [Nat.centralBinom, Nat.choose] at hc; omega
    convert h.2.1 2 using 1
    norm_num [hcat]
  · apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [h.1] with ω hω
    obtain ⟨n, hn⟩ := hω
    intro he
    have he' : ((2 * n + 1 : ℕ) : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) := hn.symm.trans he
    have hn' : 2 * n + 1 = 2 := WithTop.coe_inj.1 he'; omega

-- At s=3/5 the square root is 4/5, giving an exact rational transform value.
example : (∫ ω, (3 / 5 : ℝ) ^ ((T 1 ω).untopD 0) ∂P) = 1 / 3 := by
  have h := (firstPassage_one_law hm hi hl).2.2 (3 / 5) (by constructor <;> norm_num)
  convert h using 1
  norm_num [Real.sqrt_div]

end MathlibExtTest.Probability.FairWalkFirstPassage
