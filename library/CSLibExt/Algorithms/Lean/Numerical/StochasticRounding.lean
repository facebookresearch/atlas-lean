/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Proportional stochastic rounding

The one-step law rounds a real input to its two neighboring representable values, with
probabilities proportional to the distances to the opposite endpoints. We allow any set
of representable values for which these neighbors exist; existence is part of the input.
The law is a point mass when the input is already representable, and its mean is always the
input. It does not specify a joint law for a sequence of rounding operations.

See Connolly, Higham and Mary, *Stochastic rounding and its probabilistic backward error
analysis*, SIAM J. Sci. Comput. 43(1) (2021), A566–A585, §1, equation (1.2).
-/

namespace Cslib.Algorithms.Lean.Numerical.StochasticRounding

open MeasureTheory ProbabilityTheory unitInterval

/-- The representable neighbors of $x$ in $F$ are the greatest representable value at most
$x$ and the least representable value at least $x$. These may coincide. -/
public structure Neighbors (F : Set ℝ) (x : ℝ) where
  lower : ℝ
  upper : ℝ
  lower_spec : IsGreatest (F ∩ Set.Iic x) lower
  upper_spec : IsLeast (F ∩ Set.Ici x) upper

namespace Neighbors

variable {F : Set ℝ} {x : ℝ}

/-- The upper endpoint has probability $(x-\ell)/(u-\ell)$ when the lower and upper
neighbors $\ell,u$ differ. If they coincide, the value of this weight is immaterial. -/
public noncomputable def probabilityUp (b : Neighbors F x) : I := by
  by_cases h : b.lower < b.upper
  · refine ⟨(x - b.lower) / (b.upper - b.lower), div_nonneg ?_ (sub_pos.mpr h).le, ?_⟩
    · exact sub_nonneg.mpr b.lower_spec.1.2
    · rw [div_le_iff₀ (sub_pos.mpr h), one_mul]
      exact sub_le_sub_right b.upper_spec.1.2 _
  · exact 0

/-- For a strict gap, the weight of the upper endpoint is the input's fractional location
between its two neighbors. -/
public theorem probabilityUp_eq (b : Neighbors F x) (h : b.lower < b.upper) :
    (b.probabilityUp : ℝ) = (x - b.lower) / (b.upper - b.lower) := by
  simp [probabilityUp, h]

/-- **Proportional stochastic rounding.** Let $F$ be a set of real numbers and $x$ a real number
such that $F$ has a largest member $\lfloor x \rfloor$ at most $x$ and a smallest member
$\lceil x \rceil$ at least $x$. If $\lfloor x \rfloor < \lceil x \rceil$, the rounding law gives
$\lceil x \rceil$ the probability
$p = (x - \lfloor x \rfloor)/(\lceil x \rceil - \lfloor x \rfloor)$ and $\lfloor x \rfloor$ the
probability $1 - p$. Otherwise $\lfloor x \rfloor = \lceil x \rceil = x$, which happens exactly
when $x \in F$, and the law is the point mass at $x$.

Source: M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic
backward error analysis*, SIAM J. Sci. Comput. 43(1) (2021), A566–A585; read as MIMS EPrint
2020.12, https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf, Section 1, definition (1.2)
(mode 2), where $F$ is a set of floating-point numbers. -/
public noncomputable def law (b : Neighbors F x) : Measure ℝ :=
  bernoulliMeasure b.upper b.lower b.probabilityUp

/-- The rounding law uses the Mathlib Bernoulli measure on the two neighboring values. -/
public theorem law_eq_bernoulli (b : Neighbors F x) :
    b.law = bernoulliMeasure b.upper b.lower b.probabilityUp := by
  simp only [law]

/-- An already representable input is rounded to itself with probability one. -/
public theorem law_eq_dirac_of_mem (b : Neighbors F x) (hx : x ∈ F) : b.law = Measure.dirac x := by
  have hl : b.lower = x := le_antisymm b.lower_spec.1.2 (b.lower_spec.2 ⟨hx, le_rfl⟩)
  have hu : b.upper = x := le_antisymm (b.upper_spec.2 ⟨hx, le_rfl⟩) b.upper_spec.1.2
  rw [law_eq_bernoulli, hl, hu, bernoulliMeasure_self_eq_dirac]

/-- **Stochastic rounding is unbiased.** Let $F$ be a set of real numbers and $x$ a real number
such that $F$ has a largest member $\lfloor x \rfloor$ at most $x$ and a smallest member
$\lceil x \rceil$ at least $x$. Then the value $\mathrm{fl}(x)$ given by proportional stochastic
rounding has mean $x$, and if $x \ne 0$ its relative error $(\mathrm{fl}(x) - x)/x$ has mean zero.

If $x \notin F$, rounding to $\lceil x \rceil$ or $\lfloor x \rfloor$ with probability $1/2$ each
has mean $(\lceil x \rceil + \lfloor x \rfloor)/2$ instead. This is not the input in general: there
is then a real number $z \notin F$, for which $F$ also has a largest member at most $z$ and a
smallest member at least $z$, whose rounded value under this second law has mean different from $z$.

Source: M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic
backward error analysis*, SIAM J. Sci. Comput. 43(1) (2021), A566–A585; MIMS EPrint 2020.12,
https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf, Section 4.1, Lemma 4.4 and the remark
after it on mode 1, the second law above, for $x$ in the range of the floating-point numbers $F$
(not read; unverified). The general set $F$ and the existence of $z$ are derived here. -/
public theorem law_unbiased (b : Neighbors F x) :
    ∫ y, y ∂b.law = x ∧
      (x ≠ 0 → ∫ y, (y - x) / x ∂b.law = 0) ∧
      (x ∉ F →
        ∫ y, y ∂bernoulliMeasure b.upper b.lower ⟨1 / 2, by norm_num⟩ =
            (b.upper + b.lower) / 2 ∧
          ∃ (z : ℝ) (c : Neighbors F z), z ∉ F ∧
            ∫ y, y ∂bernoulliMeasure c.upper c.lower ⟨1 / 2, by norm_num⟩ ≠ z) := by
  have hl : b.lower ≤ x := b.lower_spec.1.2
  have hu : x ≤ b.upper := b.upper_spec.1.2
  have hmean : (b.probabilityUp : ℝ) * b.upper + (1 - b.probabilityUp) * b.lower = x := by
    rcases (hl.trans hu).lt_or_eq with h | h
    · rw [b.probabilityUp_eq h]
      field_simp [(sub_pos.mpr h).ne']
      ring
    · rw [← h]
      linarith
  have hhalf (z : ℝ) (c : Neighbors F z) :
      ∫ y, y ∂bernoulliMeasure c.upper c.lower ⟨1 / 2, by norm_num⟩ =
        (c.upper + c.lower) / 2 := by
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, fun hx => ?_, fun hx => ⟨hhalf x b, ?_⟩⟩
  · rw [law_eq_bernoulli, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, hmean]
  · rw [law_eq_bernoulli, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith
  · have hl' : b.lower < x := hl.lt_of_ne fun h => hx (h ▸ b.lower_spec.1.1)
    have hgap (y : ℝ) (hy : y ∈ F) : y ≤ b.lower ∨ b.upper ≤ y :=
      (le_total y x).imp (fun h => b.lower_spec.2 ⟨hy, h⟩) fun h => b.upper_spec.2 ⟨hy, h⟩
    -- A quarter of the way up the gap the neighbors are the same, but `z` is not their midpoint.
    obtain ⟨z, hz⟩ : ∃ z, z = (3 * b.lower + b.upper) / 4 := ⟨_, rfl⟩
    have hlz : b.lower < z := by linarith
    have hzu : z < b.upper := by linarith
    let c : Neighbors F z :=
      { lower := b.lower
        upper := b.upper
        lower_spec := ⟨⟨b.lower_spec.1.1, hlz.le⟩, fun y hy =>
          (hgap y hy.1).resolve_right (hy.2.trans_lt hzu).not_ge⟩
        upper_spec := ⟨⟨b.upper_spec.1.1, hzu.le⟩, fun y hy =>
          (hgap y hy.1).resolve_left (hlz.trans_le hy.2).not_ge⟩ }
    refine ⟨z, c, fun h => (hgap z h).elim hlz.not_ge hzu.not_ge, ?_⟩
    rw [hhalf z c]
    change (b.upper + b.lower) / 2 ≠ z
    linarith

end Neighbors
end Cslib.Algorithms.Lean.Numerical.StochasticRounding
