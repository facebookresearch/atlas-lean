/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1150
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped Polynomial

namespace MathlibExt.Analysis.ErdosProblem1150Wanted

/-! Ported from FormalConjectures `ErdosProblems/1150.lean` (`theorem erdos_1150` and the Parseval
lower bound variant) and checked against erdosproblems.com/1150. All names are Mathlib's. The
ultraflat-polynomial question is the conjectural target `conjecture`; the Parseval `√(n+1)` lower
bound is not a registered target here. Status: the community database for erdosproblems.com, at
commit `3c68f89625581208d3f2b47d754403d5893ee74b` (5 December 2026), lists the problem as
"open (Lean)",
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L21679;
see `conjecture_refuted`. -/

/-- Erdős's conjecture: there is `c > 0` such that, for all large `n`, every polynomial of degree
`n` with coefficients `±1` has maximum modulus greater than `(1 + c) √n` on the unit circle.
It is posed in T. F. Bloom, Erdős Problem 1150, https://www.erdosproblems.com/1150. -/
def conjecture : Prop :=
  ∃ c > 0, ∀ᶠ n in Filter.atTop,
    ∀ P : ℂ[X], (∀ i ≤ P.natDegree, P.coeff i = -1 ∨ P.coeff i = 1) → P.natDegree = n →
      ⨆ z : Metric.sphere (0 : ℂ) 1, ‖P.eval (z : ℂ)‖ > (1 + c) * Real.sqrt n

/--
**Negation of Erdős Problem 1150, as a statement.** This is the negation of `conjecture`: for every
`c > 0` there are infinitely many `n` with a polynomial of degree `n`, with coefficients `±1`, whose
maximum modulus on the unit circle is at most `(1 + c) √n`.

Erdős asked whether such a `c` exists (Erdős Problem 1150). The community database for
erdosproblems.com, at commit `3c68f89625581208d3f2b47d754403d5893ee74b` (5 December 2026), gives the
problem the status "open (Lean)",
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L21679;
its `CONTRIBUTING.md` at that commit reads "open (Lean)" as "a solution has been formally verified
in Lean, but has not yet been digested by a human reader", so that "the problem is not yet being
claimed as solved in the informal sense",
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/CONTRIBUTING.md#L82.
The unrefereed preprints OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials"
(2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf,
and OpenAI, "Ultraflat real Littlewood polynomials" (2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf,
claim, for every `η > 0` and every large `N`, a polynomial with `N` coefficients `±1` whose maximum
modulus on the unit circle is at most `(1 + η) √N`. The unrefereed preprint E. H. el Abdalaoui, "A
generalization of Littlewood's L^α flat theorem, α > 0", arXiv:2509.04212 (2025),
https://arxiv.org/abs/2509.04212, claims the opposite: it claims to confirm the conjecture. Flat
polynomials with coefficients `±1`, whose modulus on the unit circle lies between two positive
constant multiples of `√n`, exist: P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba,
"Flat Littlewood polynomials exist", Ann. of Math. (2) 192 (2020), 977–1004.

Source: Erdős Problems #1150, https://www.erdosproblems.com/1150; the erdosproblems.com community
database at commit 3c68f89625581208d3f2b47d754403d5893ee74b (5 December 2026),
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L21679;
OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials" (2026, unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
OpenAI, "Ultraflat real Littlewood polynomials" (2026, unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf;
E. H. el Abdalaoui, "A generalization of Littlewood's L^α flat theorem, α > 0", arXiv:2509.04212
(2025, unrefereed), https://arxiv.org/abs/2509.04212; P. Balister, B. Bollobás, R. Morris, J.
Sahasrabudhe and M. Tiba, "Flat Littlewood polynomials exist", Ann. of Math. (2) 192 (2020),
977–1004.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.ErdosProblem1150Wanted
