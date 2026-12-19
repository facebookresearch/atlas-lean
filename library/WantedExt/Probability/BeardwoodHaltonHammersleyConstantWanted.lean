/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BeardwoodHaltonHammersley

/-!
# Beardwood-Halton-Hammersley theorem and catalogue bounds: wishlist

`MathlibExt.Probability.BeardwoodHaltonHammersley` proves that the normalized shortest tour
length for independent uniform points in the unit square converges almost surely to the unique
constant $\beta_2$, and that $5/8 \le \beta_2$.

This module records the five remaining catalogue bounds on the same constant: three upper
bounds and two lower bounds.
-/

@[expose] public section

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

/--
**Statement of the Beardwood–Halton–Hammersley upper bound.** This is the proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ for uniform points in the unit square satisfies
$\beta_2 \le 0.92117$, the upper bound reported by Beardwood, Halton and Hammersley (1959).
-/
def bhh1959UpperBound : Prop :=
  β₂ ≤ (92117 : ℝ) / 100000

/-- **Statement of Steinerberger's upper bound.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ satisfies
$\beta_2 \le 0.92117 - \frac{9}{16} \cdot 10^{-6}$. -/
def steinerberger2015ImprovedUpperBound : Prop :=
  β₂ ≤ (92117 : ℝ) / 100000 - (9 : ℝ) / 16 * (1 / 1000000)

/-- **Statement of the Yu–Carlsson upper bound.** This is the proposition that the real-valued
Beardwood–Halton–Hammersley constant $\beta_2$ of the unit square satisfies $\beta_2 < 0.90304$.

Source: [YC2023], strict computer-aided upper bound. -/
def yuCarlsson2023StrictUpperBound : Prop :=
  β₂ < (90304 : ℝ) / 100000

/--
**Statement of the corrected Steinerberger lower bound.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ satisfies
$\frac{5}{8} + \frac{19}{10368} \le \beta_2$.

The bound is the exact rational $\frac{5}{8} + \frac{19}{10368}$, not a decimal approximation of it.
-/
def steinerberger2015CorrectedSymbolicLowerBound : Prop :=
  (5 : ℝ) / 8 + 19 / 10368 ≤ β₂

/-- **Statement of the Gaudio–Jaillet lower bound.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ of the unit square is at least $0.6277$, that is,
$0.6277 \le \beta_2$. -/
def gaudioJaillet2020LowerBound : Prop :=
  (6277 : ℝ) / 10000 ≤ β₂

/--
**Beardwood–Halton–Hammersley upper bound.** The Beardwood–Halton–Hammersley constant $\beta_2$
for uniform points in the unit square satisfies $\beta_2 \le 0.92117$.

Source: Beardwood, Halton and Hammersley (1959), catalogue upper-bound row.
-/
theorem_wanted bhh1959UpperBound_holds : bhh1959UpperBound

/-- **Steinerberger's upper bound for the BHH constant.** The Beardwood–Halton–Hammersley constant
$\beta_2$ satisfies $\beta_2 \le 0.92117 - \frac{9}{16} \cdot 10^{-6}$.

Source: Steinerberger, New Bounds for the Traveling Salesman Constant (2015). -/
theorem_wanted steinerberger2015ImprovedUpperBound_holds :
    steinerberger2015ImprovedUpperBound

/-- **Yu–Carlsson upper bound on the BHH constant.** The real-valued Beardwood–Halton–Hammersley
constant $\beta_2$ of the unit square satisfies $\beta_2 < 0.90304$.

Source: Yu and Carlsson (2023), strict upper-bound row in the frozen catalogue. -/
theorem_wanted yuCarlsson2023StrictUpperBound_holds : yuCarlsson2023StrictUpperBound

/-- **Gaudio–Jaillet corrected lower bound for the BHH constant.** The Beardwood–Halton–Hammersley
constant $\beta_2$ satisfies $\frac{5}{8} + \frac{19}{10368} \le \beta_2$.

Source: Gaudio and Jaillet (2020), correction of Steinerberger's lower coefficient. -/
theorem_wanted steinerberger2015CorrectedSymbolicLowerBound_holds :
    steinerberger2015CorrectedSymbolicLowerBound

/-- **Gaudio–Jaillet lower bound for the BHH constant.** The Beardwood–Halton–Hammersley
constant $\beta_2$ of the unit square satisfies $0.6277 \le \beta_2$.

Source: Gaudio and Jaillet, An improved lower bound for the Traveling Salesman constant. -/
theorem_wanted gaudioJaillet2020LowerBound_holds : gaudioJaillet2020LowerBound

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
