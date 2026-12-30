/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ProductLawDivergence

/-!
# Tests for two parts that must agree, written independently

With two possible parts (`Bool`), the uniform law on the two agreeing pairs is approximated by
product laws:

* in the forward direction the best product law is the product of two uniform laws, whose parts
  agree with probability `1/2`, at divergence `log 2`;
* in the reverse direction only point masses on an agreeing pair are at finite divergence, `log 2`;
* with a teacher that is wrong with probability `1/100`, every law at most as far as a point mass
  on an agreeing pair disagrees with probability at most `(log 4 - log (99/100)) / log 100`, while
  the best forward product law disagrees with probability `1/2`;
* with a teacher that is never wrong, such a law never disagrees.

Every hypothesis of the statements is proved.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open MathlibExt.InformationTheory.ProductLawDivergence
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.ProductLawDivergence

/-- Two parts. -/
theorem card_bool : Fintype.card Bool = 2 := rfl

/-- **Forward, two parts.** The divergence of the uniform law on the agreeing pairs from a product
law is `log 2` plus the divergences of the uniform law from the two factors, and the product of
two uniform laws makes the parts agree with probability `1/2`. -/
theorem forward_two (q₁ q₂ : Measure Bool) [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₂] :
    klDiv (uniformOn {p : Bool × Bool | p.1 = p.2}) (q₁.prod q₂) =
      ENNReal.ofReal (log 2) + klDiv (uniformOn Set.univ) q₁ + klDiv (uniformOn Set.univ) q₂ ∧
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn Set.univ)).real {p | p.1 = p.2} =
      1 / 2 := by
  have h := forward_diagonal q₁ q₂
  rw [card_bool] at h
  exact_mod_cast h

/-- **Reverse, two parts.** The point mass on the pair `(true, true)` is at divergence `log 2` and
its parts always agree; the product of the point masses at `true` and at `false` is at infinite
divergence. -/
theorem reverse_two :
    klDiv ((Measure.dirac true).prod (Measure.dirac true))
        (uniformOn {p : Bool × Bool | p.1 = p.2}) = ENNReal.ofReal (log 2) ∧
      ((Measure.dirac true).prod (Measure.dirac true)) {p : Bool × Bool | p.1 ≠ p.2} = 0 ∧
      klDiv ((Measure.dirac true).prod (Measure.dirac false))
        (uniformOn {p : Bool × Bool | p.1 = p.2}) = ⊤ := by
  obtain ⟨hiff, hpt⟩ := reverse_diagonal (Measure.dirac true) (Measure.dirac false)
  obtain ⟨h1, h2⟩ := (reverse_diagonal (Measure.dirac true) (Measure.dirac true)).2 true
  rw [card_bool] at h1
  refine ⟨by exact_mod_cast h1, h2, ?_⟩
  by_contra hne
  obtain ⟨a, ha, hb⟩ := hiff.1 hne
  have h := ha.trans hb.symm
  have := congrArg (fun μ : Measure Bool => μ {true}) h
  simp at this

/-- **A teacher wrong with probability `1/100`.** The point mass on `(true, true)` is at divergence
`log (200/99)`, and every law at most as far disagrees with probability at most
`(log 4 - log (99/100)) / log 100`. -/
theorem reverse_noisy_two (q : Measure (Bool × Bool)) [IsProbabilityMeasure q]
    (hq : klDiv q (noisyDiagonal Bool (1 / 100)) ≤
      klDiv (Measure.dirac (true, true)) (noisyDiagonal Bool (1 / 100))) :
    klDiv (Measure.dirac (true, true)) (noisyDiagonal Bool (1 / 100)) =
        ENNReal.ofReal (log (200 / 99)) ∧
      q.real {p | p.1 ≠ p.2} ≤ (log 4 - log (99 / 100)) / log 100 := by
  obtain ⟨-, h2, h3⟩ := reverse_noisy (α := Bool) (by rw [card_bool]) (ε := 1 / 100)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h2, card_bool]
    norm_num
  · have := h3 q inferInstance true hq
    rw [card_bool] at this
    norm_num at this ⊢
    exact this

/-- **A teacher that is never wrong.** Every law at most as far as the point mass on `(true, true)`
gives the disagreeing pairs probability `0`. -/
theorem reverse_exact_two (q : Measure (Bool × Bool)) [IsProbabilityMeasure q]
    (hq : klDiv q (noisyDiagonal Bool 0) ≤
      klDiv (Measure.dirac (true, true)) (noisyDiagonal Bool 0)) :
    q.real {p | p.1 ≠ p.2} = 0 := by
  obtain ⟨-, -, h3⟩ := reverse_noisy (α := Bool) (by rw [card_bool]) (ε := 0) le_rfl
    (by norm_num)
  have := h3 q inferInstance true hq
  simp only [div_zero, log_zero] at this
  exact le_antisymm this measureReal_nonneg

/-- **Forward, a teacher wrong with probability `1/100`.** The best product law is the product of
two uniform laws, at finite divergence, and its parts disagree with probability `1/2`. -/
theorem forward_noisy_two (q₁ q₂ : Measure Bool) [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure q₂] :
    klDiv (noisyDiagonal Bool (1 / 100)) (q₁.prod q₂) =
      klDiv (noisyDiagonal Bool (1 / 100)) ((uniformOn Set.univ).prod (uniformOn Set.univ)) +
        klDiv (uniformOn Set.univ) q₁ + klDiv (uniformOn Set.univ) q₂ ∧
    klDiv (noisyDiagonal Bool (1 / 100)) ((uniformOn Set.univ).prod (uniformOn Set.univ)) ≠ ⊤ ∧
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn Set.univ)).real {p | p.1 ≠ p.2} =
      1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := forward_noisy (α := Bool) (by rw [card_bool]) (ε := 1 / 100)
    (by norm_num) (by norm_num) q₁ q₂
  refine ⟨h1, h2, ?_⟩
  rw [h3, card_bool]
  norm_num

end MathlibExtTest.InformationTheory.ProductLawDivergence
