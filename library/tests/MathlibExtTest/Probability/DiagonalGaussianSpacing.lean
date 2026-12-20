/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiagonalGaussianSpacing
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the gap between two independent diagonal Gaussian levels -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.DiagonalGaussian Real Set Filter Asymptotics
open scoped Topology ENNReal

namespace MathlibExtTest.Probability.DiagonalGaussianSpacing

-- The ordered gap is positive in either input order, and vanishes for repeated eigenvalues.
example : diagonalGap (-3) 2 = 5 ∧ diagonalGap 2 (-3) = 5 ∧ diagonalGap 7 7 = 0 := by
  norm_num [diagonalGap_eq_abs_sub]

private noncomputable abbrev G := gaussianReal 0 1
private noncomputable abbrev P := G.prod G
private noncomputable def D (w : ℝ × ℝ) := diagonalGap w.1 w.2
private noncomputable def S (w : ℝ × ℝ) := D w / (∫ u, D u ∂P)

private lemma hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) G P := measurePreserving_fst.hasLaw
private lemma hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) G P := measurePreserving_snd.hasLaw
private lemma hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

-- Both normalizations are evaluated on the actual independent product Gaussian space.
example : (∫ w, D w ∂P) = 2 / sqrt π ∧ (∫ w, S w ∂P) = 1 :=
  ⟨(diagonalGap_law hX hY hind).2.2.2, (normalizedGap_law hX hY hind).2.2.2.2.1⟩

-- Positive density at zero does not mean a collision has positive probability. Nevertheless
-- the small-gap probability divided by the window length has a strictly positive limit.
example : P {w | S w = 0} = 0 ∧
    Tendsto (fun ε : ℝ ↦ P.real {w | S w ≤ ε} / ε) (𝓝[>] 0) (𝓝 (2 / π)) := by
  obtain ⟨_, hs, _, _, _, _, _, herror⟩ := normalizedGap_law hX hY hind
  change HasLaw S _ P at hs
  change (fun ε : ℝ ↦ P.real {w | S w ≤ ε} - 2 / π * ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) at herror
  refine ⟨(hs.measure_eq (measurableSet_singleton (0 : ℝ))).trans (measure_singleton _), ?_⟩
  have h := herror.trans_isLittleO ((isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 3)).mono
    (nhdsWithin_le_nhds (s := Ioi 0)))
  have hz : Tendsto (fun ε : ℝ ↦ (P.real {w | S w ≤ ε} - 2 / π * ε) / ε)
      (𝓝[>] 0) (𝓝 0) := by
    apply (isLittleO_iff_tendsto' _).1 h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fun hzero ↦ False.elim ((show 0 < ε from hε).ne' hzero)
  have hlim := hz.add (tendsto_const_nhds (x := 2 / π))
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  field_simp [(show 0 < ε from he).ne']; ring

end MathlibExtTest.Probability.DiagonalGaussianSpacing
