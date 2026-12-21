/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BrennanIntegrabilityDefs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! This module combines the existing Brennan conjecture entry with
Optimization Problems record 67a at frozen commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15` (not read; unverified). The numerical history from the
record is retained as source-reported claims; its Hu–Chen reference (arXiv:1509.00270) was
withdrawn (v2, 13 August 2026) and is not used as current-status evidence. -/

/-- The source-reported historical Brennan range (not read; unverified): for some `p0 > 3`, every
exponent strictly between `4/3` and `p0` is universally integrable. -/
def brennanHistoricalRange : Prop :=
  ∃ p0 : ℝ, 3 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The source-reported historical Brennan lower bound `B_Bre > 3` (not read; unverified). -/
def brennanHistoricalLowerBound : Prop :=
  B_Bre > (3 : EReal)

/-- A range of universal integrability `4 / 3 < p < p0` for some `p0 > 1711 / 500`.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalRange : Prop :=
  ∃ p0 : ℝ, 1711 / 500 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The lower bound `B_Bre > 1711 / 500`, the decimal `3.422` written exactly.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalLowerBound : Prop :=
  B_Bre > ((1711 / 500 : ℝ) : EReal)

/-- The endpoint equality `B_Bre = 4`. -/
def conjecturalEndpointEquality : Prop :=
  B_Bre = (4 : EReal)

/-- The source's non-strict upper bound `C67 ≤ 4` (not read; unverified). -/
def upperBoundFour : Prop :=
  C67 ≤ (4 : EReal)

end

/--
**Brennan's conjecture holds (claim).** `conjecture` in full, as a statement: for every `p` with
`4 / 3 < p < 4`, every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points
in the extended complex plane (`AdmissibleDomain`) and every conformal map `phi` of `Omega` onto the
unit disk (`IsConformalEquivToUnitDisk`), the area integral of `‖deriv phi‖ ^ p` over `Omega` is
finite (`UniversalIntegrability`). This is Brennan's conjecture.

Brennan posed the conjecture and extended the known range to `4 / 3 < p < p0` for some `p0 > 3`, as
Bertilsson's thesis reports (§1.1, p. 5); the same page credits the close-to-convex case to Dahlberg
and Lewis (integrability for `4 / 3 < p < 4`), and the thesis gives the range `4 / 3 < p < 3.421`
(§7.3, p. 101). OpenAI's unrefereed preprint (2026) claims a proof of the statement above, and the
preprint of Binder, Ivrii, Prause and Smirnov (16 October 2026, unrefereed) claims a shorter proof
of a stronger statement.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261, and §7.3, p. 101; OpenAI (2026), unrefereed
preprint,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
I. Binder, O. Ivrii, I. Prause and S. Smirnov, Brennan's conjecture and the universal integral means
spectrum, arXiv:2610.23853 (16 October 2026, unrefereed), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

/--
The statement that, for some `p0 > 3`, every `p` with `4 / 3 < p < p0` satisfies
`UniversalIntegrability p` (`brennanHistoricalRange`).

Bertilsson's thesis reports the range `4 / 3 < q < 3` as following from a result of Feng and
MacGregor and the distortion estimate, and that Brennan, using a harmonic-measure argument of
Carleson, increased its upper end to `3 + ε`. The thesis (§1.1, p. 5) also credits the
close-to-convex case to Dahlberg and Lewis (integrability for `4 / 3 < q < 4`).

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261.
-/
public theorem_wanted brennanHistoricalRange_holds : brennanHistoricalRange

/--
The statement that `B_Bre > 3`, a lower bound (`brennanHistoricalLowerBound`).

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261.
-/
public theorem_wanted brennanHistoricalLowerBound_holds : brennanHistoricalLowerBound

/--
The statement that, for some `p0 > 1711 / 500`, every `p` with `4 / 3 < p < p0` satisfies
`UniversalIntegrability p` (`bertilssonHistoricalRange`).

Bertilsson's thesis states the range `4 / 3 < q < 3.421`.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §7.3, p. 101.
-/
public theorem_wanted bertilssonHistoricalRange_holds : bertilssonHistoricalRange

/--
The statement that `B_Bre > 1711 / 500`, a lower bound (`bertilssonHistoricalLowerBound`).

Bertilsson's thesis states the range `4 / 3 < q < 3.421`.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §7.3, p. 101.
-/
public theorem_wanted bertilssonHistoricalLowerBound_holds : bertilssonHistoricalLowerBound

/--
**The Brennan constant equals 4 (claim).** The statement that `B_Bre = 4`, the endpoint equality
(`conjecturalEndpointEquality`).

OpenAI's unrefereed preprint (2026) claims a proof of the statement above, the endpoint value
`B_Bre = 4`. For the Koebe function the integral diverges when `q ≥ 4`, as Bertilsson's thesis
notes.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261; OpenAI (2026), unrefereed preprint,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf.
-/
public theorem_wanted conjecturalEndpointEquality_holds : conjecturalEndpointEquality

/--
The statement that `2 ≤ C67`, a lower bound (`trivialLowerBound`).
-/
public theorem_wanted trivialLowerBound_holds : trivialLowerBound

/--
The statement that `C67 ≤ 4`, an upper bound (`upperBoundFour`).

For the Koebe function the integral diverges when `q ≥ 4`, as Bertilsson's thesis notes.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261.
-/
public theorem_wanted upperBoundFour_holds : upperBoundFour

end MathlibExt.Analysis.BrennanIntegrabilityWanted
