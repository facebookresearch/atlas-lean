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
The law is a point mass when the input is already representable. It does not specify a
joint law for a sequence of rounding operations.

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

end Neighbors
end Cslib.Algorithms.Lean.Numerical.StochasticRounding
