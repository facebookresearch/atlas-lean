/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.DonskerVaradhan

namespace InformationTheory

open MeasureTheory Real
open scoped ENNReal
open MathlibExt.InformationTheory.DonskerVaradhan (integrable_of_bounded toReal_klDiv_tilted)

/-- **Moment-matched exponential tilt.** Tilt a probability law $P$ by a bounded measurable
score $f$. Among probability laws giving $f$ the same mean as the tilt, the tilt is the unique
minimizer of divergence from $P$. For every competitor the excess divergence is exactly its
divergence from the tilt. Both sides may be infinite for a competitor.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Proposition 15.14, (15.33), p. 308. Here the moment constraint is scalar
and the score is bounded.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tilted_information_projection {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (hm : ∫ x, f x ∂Q = ∫ x, f x ∂(P.tilted f)) :
    klDiv Q P = klDiv Q (P.tilted f) + klDiv (P.tilted f) P ∧
    klDiv (P.tilted f) P ≤ klDiv Q P ∧ (klDiv Q P = klDiv (P.tilted f) P ↔ Q = P.tilted f) := by
  have hi := (integrable_of_bounded (μ := Q) hf hb).1
  have he := (integrable_of_bounded (μ := P) hf hb).2
  let : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted he
  obtain ⟨ht, hval⟩ := toReal_klDiv_tilted (ν := P) hf hb
  have iden : klDiv Q P = klDiv Q (P.tilted f) + klDiv (P.tilted f) P := by
    by_cases hfin : klDiv Q P ≠ ⊤
    · obtain ⟨ha, hl⟩ := klDiv_ne_top_iff.mp hfin
      have ha' := ha.trans (absolutelyContinuous_tilted he)
      have hfin' := klDiv_ne_top ha' (integrable_llr_tilted_right ha hi hl he)
      apply (ENNReal.toReal_eq_toReal_iff' hfin (ENNReal.add_ne_top.mpr ⟨hfin', ht⟩)).mp
      rw [ENNReal.toReal_add hfin' ht, hval, toReal_klDiv_of_measure_eq ha (by simp),
        toReal_klDiv_of_measure_eq ha' (by simp), integral_llr_tilted_right ha hi he hl, hm]
      ring
    · have h : klDiv Q (P.tilted f) = ⊤ := by
        by_contra h'
        obtain ⟨ha', hl'⟩ := klDiv_ne_top_iff.mp h'
        have ha := ha'.trans (tilted_absolutelyContinuous P f)
        apply hfin; apply klDiv_ne_top ha
        have heq := llr_tilted_right ha he
        have h := (integrable_congr heq).mp hl'
        convert h.sub (hi.neg.add (integrable_const (log (∫ x, exp (f x) ∂P)))) using 1
        funext x; simp
      simp [not_ne_iff.mp hfin, h]
  refine ⟨iden, iden ▸ le_add_self, ?_⟩
  constructor
  · intro h
    apply klDiv_eq_zero_iff.mp
    have e : klDiv Q (P.tilted f) + klDiv (P.tilted f) P = 0 + klDiv (P.tilted f) P := by
      rw [← iden, zero_add, h]
    exact ENNReal.add_left_inj ht |>.mp e
  · rintro rfl; rfl

end InformationTheory
