/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.PrimeCounting
import Batteries.Util.ProofWanted

/-!
# Optimization Problem 8a: classical zero-free region constant

This module formalizes the statement frozen at repository commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, local record
`constants/8a.md`, SHA-256
`f5f0b19c7a37d3e3eeb06a435b269b77dd9a906f434da85d602b9dedefaf1f8b`.

The optimized object is the infimum of the positive real constants whose
classical region contains no zero of the Riemann zeta function.  The source's
claim that this infimum is genuinely the least admissible constant is recorded
separately, with explicit nonemptiness and lower-boundedness guards.
-/

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The classical zero-free boundary `1 - 1 / (R * log t)`. -/
noncomputable def classicalZeroFreeThreshold (R t : ℝ) : ℝ :=
  1 - 1 / (R * Real.log t)

/-- A complex number lies in the open region excluded by a candidate `R` when
its ordinate satisfies `|t| ≥ 2` and its real part satisfies the source's
strict inequality `σ > 1 - 1 / (R * log |t|)`.

Binder map: `R` is the candidate constant; `s.re` is `σ`; `s.im` is `t`.
The first conjunct is also the domain guard making `Real.log |t|` positive.
-/
def InClassicalZeroFreeRegion (R : ℝ) (s : ℂ) : Prop :=
  2 ≤ |s.im| ∧ classicalZeroFreeThreshold R |s.im| < s.re

/-- A candidate constant is admitted exactly when it is positive and the
Riemann zeta function has no zero in its associated open region.

Binder map: `R` is the source's constant and `s` ranges over every complex
number `σ + it`.  Positivity excludes the totalized-division degeneration at
`R = 0`.
-/
def IsAdmissibleConstant (R : ℝ) : Prop :=
  0 < R ∧ ∀ s : ℂ, InClassicalZeroFreeRegion R s → riemannZeta s ≠ 0

/-- The set of all positive constants satisfying the source's zero-free
condition. -/
def admissibleConstants : Set ℝ :=
  {R | IsAdmissibleConstant R}

/-- `C₈ = R`, the optimized object itself: the infimum of all admissible
classical zero-free-region constants. -/
noncomputable def classicalZeroFreeRegionConstant : ℝ :=
  sInf admissibleConstants

/-- The description's assertion that `C₈` is the *least* admissible constant.
Nonemptiness and boundedness are explicit so the totalized `sInf` API cannot
silently supply a value for a degenerate family; `IsLeast` additionally states
that the infimum is itself admissible. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def classicalZeroFreeRegionConstant_isLeast : Prop :=
  admissibleConstants.Nonempty ∧
    BddBelow admissibleConstants ∧
      IsLeast admissibleConstants classicalZeroFreeRegionConstant

/-- The statement that `C₈ ≤ 34.82`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_dlVP1899 : Prop :=
  classicalZeroFreeRegionConstant ≤ 34.82

/-- The statement that `C₈ ≤ 19`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_RS1962 : Prop :=
  classicalZeroFreeRegionConstant ≤ 19

/-- The statement that `C₈ ≤ 9.64591`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_S1970 : Prop :=
  classicalZeroFreeRegionConstant ≤ 9.64591

/-- The statement that `C₈ ≤ 8.463`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_F2002 : Prop :=
  classicalZeroFreeRegionConstant ≤ 8.463

/-- The statement that `C₈ ≤ 5.69693`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_K2005 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.69693

/-- The statement that `C₈ ≤ 5.68371`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_JK2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.68371

/-- The statement that `C₈ ≤ 5.5666305`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MT2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.5666305

/-- The statement that `C₈ ≤ 5.558691`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MTY2022 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.558691

/-- The statement that `C₈ ≤ 4.896`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026 : Prop :=
  classicalZeroFreeRegionConstant ≤ 4.896

/-- The improved Littlewood boundary reported from Yang's thesis:
`1 - log(log t) / (19.62 * log t)`. -/
noncomputable def improvedLittlewoodThreshold (t : ℝ) : ℝ :=
  1 - Real.log (Real.log t) / (19.62 * Real.log t)

/-- The positive-height improved Littlewood region used as the input to the conditional BTY
`4.8594` row. -/
def InImprovedLittlewoodRegion (s : ℂ) : Prop :=
  3 ≤ s.im ∧ improvedLittlewoodThreshold s.im < s.re

/-- The source-reported improved Littlewood zero-free input, with denominator
constant `19.62` and positive height `t ≥ 3`. -/
def ImprovedLittlewoodZeroFree : Prop :=
  ∀ s : ℂ, InImprovedLittlewoodRegion s → riemannZeta s ≠ 0

/-- `s` has `3 ≤ s.im ≤ Real.exp 56.693` and `classicalZeroFreeThreshold 4.8594 s.im < s.re`: the
range and region of Lemma 2 of arXiv:2603.21490v1. Stated as a proposition only. -/
def InBTYFinite48594Region (s : ℂ) : Prop :=
  3 ≤ s.im ∧
    s.im ≤ Real.exp 56.693 ∧
      classicalZeroFreeThreshold 4.8594 s.im < s.re

/-- The source's finite positive-height `4.8594` zero-free input. -/
def BTYFinite48594ZeroFree : Prop :=
  ∀ s : ℂ, InBTYFinite48594Region s → riemannZeta s ≠ 0

/-- Verified critical-line coverage through height `H`, stated first for the
positive ordinates used by the cited computation. -/
def VerifiedCriticalLineThrough (H : ℝ) : Prop :=
  ∀ s : ℂ,
    riemannZeta s = 0 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- The source-reported verified critical-line height `3 * 10^12`. -/
def verifiedCriticalLineThroughThreeTrillion : Prop :=
  VerifiedCriticalLineThrough (3 * 10 ^ 12)

/-- The concrete inputs used by the conditional BTY `4.8594` row: Yang's
improved Littlewood region, the finite-range BTY lemma, and verified critical
line coverage through `3 * 10^12`.  None of these fields assumes the final
admissibility or upper-bound conclusion. -/
def BTY2026ConditionalInputs : Prop :=
  ImprovedLittlewoodZeroFree ∧
    BTYFinite48594ZeroFree ∧
      verifiedCriticalLineThroughThreeTrillion

/-- The companion BTY value `4.8594`, conditional on the actual source inputs
rather than on `IsAdmissibleConstant 4.8594` itself. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026_unpublishedConditional : Prop :=
  BTY2026ConditionalInputs →
    classicalZeroFreeRegionConstant ≤ 4.8594

/-- `γ` is the ordinate of the lowest zeta zero in the upper half-plane and
that zero has real part `1/2`.

Binder map: the displayed zero is `1/2 + γ i`; the universal clause binds every
zeta zero of positive ordinate and makes `γ` lowest.  The guard `2 ≤ γ` places
the witness in the domain used by the optimized zero-free region and ensures
the logarithm in the lower bound is positive.
-/
def IsLowestPositiveZetaZeroOrdinate (γ : ℝ) : Prop :=
  2 ≤ γ ∧
    riemannZeta (Complex.mk (1 / 2) γ) = 0 ∧
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → γ ≤ s.im

/-- The symbolic lower-bound row.  The source's
`≈ 0.755106` and `γ₁ = 14.1347…` are not promoted to exact equalities.
-/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_lowestZero_unconditional : Prop :=
  ∃ γ₁ : ℝ,
    IsLowestPositiveZetaZeroOrdinate γ₁ ∧
      2 / Real.log γ₁ ≤ classicalZeroFreeRegionConstant

/-- The source's conditional optimality statement for the symbolic lower
bound.  It neither assumes nor proves the Riemann hypothesis. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_optimal_assumingRH : Prop :=
  _root_.RiemannHypothesis →
    ∃ γ₁ : ℝ,
      IsLowestPositiveZetaZeroOrdinate γ₁ ∧
        classicalZeroFreeRegionConstant = 2 / Real.log γ₁

/-- Prime counting on real inputs, using the canonical `Nat.primeCounting` at
the natural floor.  This agrees with the usual step function for `x ≥ 0`. -/
noncomputable def primeCountingReal (x : ℝ) : ℕ :=
  Nat.primeCounting (Nat.floor x)

/-- A fixed normalization of the logarithmic integral on `x ≥ 2`.  Changing
the lower endpoint changes this by a constant and not the stated `O` term. -/
noncomputable def offsetLogarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in Set.Ioc 2 x, 1 / Real.log t

/-- The source's prime-number-theorem error-term consequence
`π(x) = Li(x) + O(x * exp(-sqrt(log x / C₈)))`, with the normalized
logarithmic integral above. -/
def primeNumberTheoremErrorTerm : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun x : ℝ => (primeCountingReal x : ℝ) - offsetLogarithmicIntegral x)
    (fun x : ℝ =>
      x * Real.exp (-Real.sqrt (Real.log x / classicalZeroFreeRegionConstant)))

/--
The statement that `admissibleConstants` is nonempty and bounded below and that
`classicalZeroFreeRegionConstant`, its infimum, is its least element
(`classicalZeroFreeRegionConstant_isLeast`).

The catalogue Optimization Constants in Mathematics describes its constant `C₈ = R` as "the least
constant such that there are no zeroes σ+it of the Riemann zeta function with |t| ≥ 2 and
σ > 1 − 1/(R log|t|)".

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2". As of commit 2c1968cd
(26 September 2026), the catalogue lists for C₈ the lower bound 2/log γ₁ ≈ 0.755106, which it calls
"Optimal assuming RH", and the upper bound 4.896 from Bellotti, Trudgian and Yang (2026,
unrefereed). Yang's PhD thesis (2025, §1.3, p. 11) states as its Theorem 1.1: "One has ζ(σ + it) ≠ 0
if t ≥ 2 and σ > 1 − 1/(4.862 log t)."

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, description of constant, known upper bounds and
known lower bounds; M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for
the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y; A. Yang, Explicit zero-free regions for the Riemann
zeta-function, PhD thesis, The University of New South Wales, Canberra, August 2025, §1.3, p. 11,
https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted classicalZeroFreeRegionConstant_isLeast_holds : classicalZeroFreeRegionConstant_isLeast

/--
The statement that `classicalZeroFreeRegionConstant ≤ 34.82` (`upperBound_dlVP1899`).

Mossinghoff and Trudgian (2015, §1) write (reference number omitted) that "de la Vallée Poussin
established in 1899 that ζ(s) ≠ 0 in a region of the form σ > 1 − 1/(R₀ log|t|), where R₀ is a
particular constant and |t| is sufficiently large", and list his value as R₀ = 30.4679 (Table 1).
Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: C. J. de la Vallée Poussin, Sur la fonction ζ(s) de Riemann et le nombre des nombres
premiers inférieurs à une limite donnée, Mém. Couronnés Acad. Roy. Belgique 59 (1899), 1–74; M. J.
Mossinghoff and T. S. Trudgian, Nonnegative trigonometric polynomials and a zero-free region for the
Riemann zeta-function, J. Number Theory 157 (2015), 329–349,
https://doi.org/10.1016/j.jnt.2015.05.010, §1 and Table 1 (quoted from arXiv:1410.3926); M. J.
Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function,
Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_dlVP1899_holds : upperBound_dlVP1899

/--
The statement that `classicalZeroFreeRegionConstant ≤ 19` (`upperBound_RS1962`).

Mossinghoff and Trudgian (2015, Table 1) list Rosser and Schoenfeld (1962) with R₀ = 17.51631 for
the classical zero-free region σ > 1 − 1/(R₀ log|t|). Mossinghoff, Trudgian and Yang (2024;
arXiv:2212.06867, abstract) show "that the zeta-function has no zeros in the region
σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers,
Illinois J. Math. 6 (1962), 64–94, https://doi.org/10.1215/ijm/1255631807; M. J. Mossinghoff and T.
S. Trudgian, Nonnegative trigonometric polynomials and a zero-free region for the Riemann
zeta-function, J. Number Theory 157 (2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010,
Table 1 (quoted from arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit
zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_RS1962_holds : upperBound_RS1962

/--
The statement that `classicalZeroFreeRegionConstant ≤ 9.64591` (`upperBound_S1970`).

Mossinghoff and Trudgian (2015, §1 and Table 1) write that "Stechkin established his value of
R₀ = 9.65 for |t| > 12", and list Rosser and Schoenfeld (1975) with R₀ = 9.64591. Mossinghoff,
Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has no zeros in
the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: S. B. Stechkin, Zeros of the Riemann zeta-function, Math. Notes 8 (1970), 706–711,
https://doi.org/10.1007/BF01104369; J. B. Rosser and L. Schoenfeld, Sharper bounds for the Chebyshev
functions θ(x) and ψ(x), Math. Comp. 29 (1975), 243–269,
https://doi.org/10.1090/S0025-5718-1975-0457373-7; M. J. Mossinghoff and T. S. Trudgian, Nonnegative
trigonometric polynomials and a zero-free region for the Riemann zeta-function, J. Number Theory 157
(2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010, §1 and Table 1 (quoted from
arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the
Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_S1970_holds : upperBound_S1970

/--
The statement that `classicalZeroFreeRegionConstant ≤ 8.463` (`upperBound_F2002`).

Mossinghoff and Trudgian (2015, Table 1) list Ford (2002) with R₀ = 8.463 for the classical
zero-free region σ > 1 − 1/(R₀ log|t|). Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867,
abstract) show "that the zeta-function has no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for
|t| ≥ 2".

Source: K. Ford, Zero-free regions for the Riemann zeta function, in Number Theory for the
Millennium, II (Urbana, IL, 2000), A K Peters, 2002, 25–56; M. J. Mossinghoff and T. S. Trudgian,
Nonnegative trigonometric polynomials and a zero-free region for the Riemann zeta-function, J.
Number Theory 157 (2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010, Table 1 (quoted from
arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the
Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_F2002_holds : upperBound_F2002

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.69693` (`upperBound_K2005`).

Jang and Kwon (2014, abstract) write: "In 2005 Kadiri proved that the Riemann zeta function ζ(s)
does not vanish in the region Re(s) ≥ 1 − 1/(R₀ log|Im(s)|), |Im(s)| ≥ 2 with R₀ = 5.69693."
Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: H. Kadiri, Une région explicite sans zéros pour la fonction ζ de Riemann, Acta Arith. 117
(2005), no. 4, 303–339, https://doi.org/10.4064/aa117-4-1; W.-J. Jang and S.-H. Kwon, A note on
Kadiri's explicit zero free region for Riemann zeta function, J. Korean Math. Soc. 51 (2014), no. 6,
1291–1304, https://doi.org/10.4134/JKMS.2014.51.6.1291, abstract; M. J. Mossinghoff, T. S. Trudgian
and A. Yang, Explicit zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024),
no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_K2005_holds : upperBound_K2005

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.68371` (`upperBound_JK2014`).

Jang and Kwon (2014, abstract), after recalling Kadiri's region for |Im(s)| ≥ 2, write: "In this
paper we will show that R₀ can be taken R₀=5.68371 using Kadiri's method together with Platt's
numerical verification of Riemann Hypothesis." Mossinghoff, Trudgian and Yang (2024;
arXiv:2212.06867, abstract) show "that the zeta-function has no zeros in the region
σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: W.-J. Jang and S.-H. Kwon, A note on Kadiri's explicit zero free region for Riemann zeta
function, J. Korean Math. Soc. 51 (2014), no. 6, 1291–1304,
https://doi.org/10.4134/JKMS.2014.51.6.1291, abstract; M. J. Mossinghoff, T. S. Trudgian and A.
Yang, Explicit zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1,
paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_JK2014_holds : upperBound_JK2014

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.5666305` (`upperBound_MT2014`).

Mossinghoff and Trudgian (2015, Theorem 1) prove: "There are no zeros of ζ(σ + it) for |t| ≥ 2 and
σ > 1 − 1/(5.573412 log|t|)." Mossinghoff, Trudgian and Yang (2024, §1; quoted from
arXiv:2212.06867v1) write: "It was also recorded in [18] that if RH were verified for |t| ≤ 3·10^11,
then the constant in (1.7) could be replaced by 5.5666305, and this is now permissible due to the
verification performed in [24]." Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract)
show "that the zeta-function has no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: M. J. Mossinghoff and T. S. Trudgian, Nonnegative trigonometric polynomials and a zero-free
region for the Riemann zeta-function, J. Number Theory 157 (2015), 329–349,
https://doi.org/10.1016/j.jnt.2015.05.010, Theorem 1 (quoted from arXiv:1410.3926); M. J.
Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function,
Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_MT2014_holds : upperBound_MT2014

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.558691` (`upperBound_MTY2022`).

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann
zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_MTY2022_holds : upperBound_MTY2022

/--
The statement that `classicalZeroFreeRegionConstant ≤ 4.896` (`upperBound_BTY2026`).

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2". In an unrefereed preprint of
23 March 2026, Bellotti, Trudgian and Yang state as their Theorem 1: "If t ≥ 3 then ζ(σ+it) ≠ 0 in
the region σ > 1−1/(4.896 log t)", and write that this constant "improves on the previous best
5.559". Yang's PhD thesis (2025, §1.3, p. 11) states as its Theorem 1.1: "One has ζ(σ + it) ≠ 0 if
t ≥ 2 and σ > 1 − 1/(4.862 log t)."

Source: M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann
zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y; C. Bellotti, T. Trudgian and A. Yang, Zero-free regions
inspired by work of Heath-Brown, arXiv:2603.21490v1 (23 March 2026, unrefereed), §1; A. Yang,
Explicit zero-free regions for the Riemann zeta-function, PhD thesis, The University of New South
Wales, Canberra, August 2025, §1.3, p. 11, https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted upperBound_BTY2026_holds : upperBound_BTY2026

/--
The statement that `riemannZeta s ≠ 0` for every `s` with `3 ≤ s.im` and
`1 - log (log s.im) / (19.62 * log s.im) < s.re` (`ImprovedLittlewoodZeroFree`).

Yang (2024; arXiv:2301.03165v2, abstract) shows "that the zeta-function has no zeroes in the region
σ > 1 − log log|t|/(21.233 log|t|), |t| ≥ 3". In an unrefereed preprint of 23 March 2026, Bellotti,
Trudgian and Yang report that the constant 21.233 was "improved in the third author's thesis", where
it is "replaced by 19.62". Yang's PhD thesis (2025, §1.3, p. 11) states as its Theorem 1.2: "One has
ζ(σ + it) ≠ 0 if t ≥ 3 and σ > 1 − log log t/(19.62 log t)."

Source: A. Yang, Explicit bounds on ζ(s) in the critical strip and a zero-free region, J. Math.
Anal. Appl. 534 (2024), no. 2, 128124, https://doi.org/10.1016/j.jmaa.2024.128124; C. Bellotti, T.
Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown, arXiv:2603.21490v1
(23 March 2026, unrefereed), §1; A. Yang, Explicit zero-free regions for the Riemann zeta-function,
PhD thesis, The University of New South Wales, Canberra, August 2025, §1.3, p. 11,
https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted ImprovedLittlewoodZeroFree_holds : ImprovedLittlewoodZeroFree

/--
The statement that `riemannZeta s ≠ 0` for every `s` with `3 ≤ s.im ≤ Real.exp 56.693` and
`classicalZeroFreeThreshold 4.8594 s.im < s.re` (`BTYFinite48594ZeroFree`).

In an unrefereed preprint of 23 March 2026, Bellotti, Trudgian and Yang state this as their Lemma 2
("If 3 ≤ t ≤ exp(56.693) then ζ(σ+it) ≠ 0 in the region σ > 1−1/(4.8594 log t)") and write: "once
Lemma 2 is established in the range 3 ≤ t ≤ exp(56.693), the improved Littlewood zero-free region
covers the remaining range of t, and Theorem 2 would follow." Bellotti, Trudgian and Yang state
Lemma 2 without proving it: their outline ends "Finally, in §5 we prove Lemma 1."

Source: C. Bellotti, T. Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown,
arXiv:2603.21490v1 (23 March 2026, unrefereed), §1.
-/
theorem_wanted BTYFinite48594ZeroFree_holds : BTYFinite48594ZeroFree

/--
The statement that every zero `s` of `riemannZeta` with `0 < s.im` and `s.im ≤ 3 * 10 ^ 12` has
`s.re = 1 / 2` (`verifiedCriticalLineThroughThreeTrillion`).

Platt and Trudgian (2021; arXiv:2004.09765, abstract) write: "We verify numerically, in a rigorous
way using interval arithmetic, that the Riemann hypothesis is true up to height 3·10^12. That is,
all zeroes β + iγ of the Riemann zeta-function with 0 < γ ≤ 3·10^12 have β = 1/2."

Source: D. Platt and T. Trudgian, The Riemann hypothesis is true up to 3·10^12, Bull. Lond. Math.
Soc. 53 (2021), no. 3, 792–797, https://doi.org/10.1112/blms.12460.
-/
theorem_wanted verifiedCriticalLineThroughThreeTrillion_holds : verifiedCriticalLineThroughThreeTrillion

/--
The statement that `BTY2026ConditionalInputs` (`ImprovedLittlewoodZeroFree`,
`BTYFinite48594ZeroFree` and `verifiedCriticalLineThroughThreeTrillion`) implies
`classicalZeroFreeRegionConstant ≤ 4.8594` (`upperBound_BTY2026_unpublishedConditional`).

In an unrefereed preprint of 23 March 2026, Bellotti, Trudgian and Yang write that the improved
Littlewood zero-free region of the third author's thesis "would yield the following stronger
classical zero-free region", their Theorem 2: "If t ≥ 3 then ζ(σ+it) ≠ 0 in the region
σ > 1−1/(4.8594 log t)"; and: "once Lemma 2 is established in the range 3 ≤ t ≤ exp(56.693), the
improved Littlewood zero-free region covers the remaining range of t, and Theorem 2 would follow."

Source: C. Bellotti, T. Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown,
arXiv:2603.21490v1 (23 March 2026, unrefereed), §1.
-/
theorem_wanted upperBound_BTY2026_unpublishedConditional_holds : upperBound_BTY2026_unpublishedConditional

/--
The statement that for some `γ₁` with `IsLowestPositiveZetaZeroOrdinate γ₁` (`2 ≤ γ₁`,
`riemannZeta (Complex.mk (1 / 2) γ₁) = 0`, and `γ₁ ≤ s.im` for every zero `s` with `0 < s.im`),
`2 / log γ₁ ≤ classicalZeroFreeRegionConstant` (`lowerBound_lowestZero_unconditional`).

The catalogue Optimization Constants in Mathematics lists, for its constant C₈, the lower bound
2/log γ₁ ≈ 0.755106 with the comment: "Unconditional: γ1 = 14.1347… is the ordinate of the lowest
zero of ζ, and that zero has σ = 1/2, so any admissible R must satisfy 1/2 ≤ 1 − 1/(R log γ1)."

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds.
-/
theorem_wanted lowerBound_lowestZero_unconditional_holds : lowerBound_lowestZero_unconditional

/--
**The zero-free-region constant is 2 / log γ₁ under the Riemann hypothesis, as a statement.**
The statement that if `RiemannHypothesis` holds then for some `γ₁` with
`IsLowestPositiveZetaZeroOrdinate γ₁`, `classicalZeroFreeRegionConstant = 2 / log γ₁`
(`lowerBound_optimal_assumingRH`).

The catalogue Optimization Constants in Mathematics lists, for its constant C₈, the lower bound
2/log γ₁ ≈ 0.755106 and states that it is "Optimal assuming RH".

As of 7 December 2026, this statement is not proved here. Its hypothesis, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here). No source cited here
proves this implication.

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds; L. Alpöge, Lean library of 20
November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
theorem_wanted lowerBound_optimal_assumingRH_holds : lowerBound_optimal_assumingRH

/--
The statement that `primeCountingReal x - offsetLogarithmicIntegral x` is
`O(x * exp (-√(log x / classicalZeroFreeRegionConstant)))` as `x → ∞`
(`primeNumberTheoremErrorTerm`).

The catalogue Optimization Constants in Mathematics writes, for its constant C₈: "This constant is
relevant to the classical error term in the prime number theorem; in particular, π(x) = Li(x) + O(x
exp(−√(log x / R)))."

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, additional comments.
-/
theorem_wanted primeNumberTheoremErrorTerm_holds : primeNumberTheoremErrorTerm

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
