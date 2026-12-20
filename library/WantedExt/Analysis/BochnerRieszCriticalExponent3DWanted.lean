/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent

Source: `optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, SHA-256
`4d3b9040c85617f26f07d0b08b68a1d82afc5c936922328f166a6282c72bcf55`.

Mathlib's Fourier pair uses `exp (2 * π * I * ·)`, with a negative sign in
the forward transform and a positive sign in the inverse. The operator below
uses that paired normalization. It is dilation-equivalent to the source's
displayed `exp (I * x · ξ)` convention, so the `Lᵖ` boundedness range and
critical exponent are unchanged.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/-- Euclidean physical and frequency space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Complex-valued Schwartz functions on `ℝ³`. -/
abbrev Schwartz3 := SchwartzMap R3 ℂ

/-- The positive part `(1 - ‖ξ‖²)₊`. -/
noncomputable def radialCutoff (ξ : R3) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0

/-- The frequency-side Bochner--Riesz multiplier applied to a Schwartz function. -/
noncomputable def bochnerRieszMultiplier
    (order : ℝ) (f : Schwartz3) (ξ : R3) : ℂ :=
  (Real.rpow (radialCutoff ξ) order : ℝ) *
    (SchwartzMap.fourierTransformCLM ℂ f) ξ

/-- The paired inverse Fourier transform of the Bochner--Riesz multiplier. -/
noncomputable def bochnerRiesz (order : ℝ) (f : Schwartz3) : R3 → ℂ :=
  FourierTransform.fourierInv (bochnerRieszMultiplier order f)

/-- The source restriction `λ > 0`. -/
def ValidOrder (order : ℝ) : Prop :=
  0 < order

/-- `λ₃,p = max {0, 3 |1/p - 1/2| - 1/2}`, including `p = ∞`. -/
noncomputable def criticalExponent (p : ENNReal) : ℝ :=
  max 0 (3 * |(p⁻¹).toReal - (1 / 2 : ℝ)| - (1 / 2 : ℝ))

/-- The concrete multiplier has a bounded extension to Mathlib's `Lᵖ(ℝ³)`. -/
def HasBoundedExtension (p : ENNReal) (hp : 1 ≤ p) (order : ℝ) : Prop :=
  letI : Fact (1 ≤ p) := ⟨hp⟩
  ValidOrder order ∧
    ∃ extension :
        Lp ℂ p (volume : Measure R3) →L[ℂ]
          Lp ℂ p (volume : Measure R3),
      ∀ f : Schwartz3,
        ∃ multiplier_integrable : Integrable (bochnerRieszMultiplier order f),
          ∃ output_mem : MemLp (bochnerRiesz order f) p (volume : Measure R3),
            extension (f.toLp p (volume : Measure R3)) =
              output_mem.toLp (bochnerRiesz order f)

/-- The full endpoint-aware three-dimensional Bochner--Riesz conjecture. -/
def bochnerRieszConjecture : Prop :=
  ∀ (p p' : ENNReal) (hp : 1 ≤ p),
    p.HolderConjugate p' →
      ∀ order : ℝ, criticalExponent p < order →
        HasBoundedExtension p hp order

/-- A threshold `Γ` with `3 ≤ Γ` such that, for every `1 ≤ p ≤ ∞` with Hölder conjugate `p'` and
`Γ ≤ max p p'`, and every order above `criticalExponent p`, the Bochner--Riesz multiplier of that
order has a bounded extension to `Lᵖ(ℝ³)` (`HasBoundedExtension`). -/
def AdmissibleGamma (Γ : ENNReal) : Prop :=
  3 ≤ Γ ∧
    ∀ (p p' : ENNReal) (hp : 1 ≤ p),
      p.HolderConjugate p' →
        Γ ≤ max p p' →
          ∀ order : ℝ, criticalExponent p < order →
            HasBoundedExtension p hp order

/-- Admissible symmetric thresholds. -/
def admissibleGammas : Set ENNReal :=
  {Γ | AdmissibleGamma Γ}

/-- `C₇₇`, the infimum of all admissible thresholds `Γ ≥ 3`. -/
noncomputable def C77 : ENNReal :=
  sInf admissibleGammas

/-- The conjectured exact value. -/
def conjecturalValue : Prop :=
  C77 = 3

/-- The lower bound immediate from the threshold definition. -/
def establishedLowerBound : Prop :=
  3 ≤ C77

/-- Tomas's classical `TT*` upper row. -/
def historicalUpperBoundFive : Prop :=
  C77 ≤ 5

/-- Lee's previous best upper row. -/
def historicalUpperBoundTenThirds : Prop :=
  C77 ≤ (10 : ENNReal) / 3

/-- Wu's current upper row, later recovered by a different argument. -/
def currentUpperBoundThirteenFourths : Prop :=
  C77 ≤ (13 : ENNReal) / 4

/-- The frozen source's best established range. -/
def bestEstablishedRange : Prop :=
  (3 : ENNReal) ≤ C77 ∧ C77 ≤ 13 / 4

/--
The three-dimensional Bochner--Riesz conjecture `bochnerRieszConjecture`: for every `1 ≤ p ≤ ∞`
with Hölder conjugate `p'` and every order above `criticalExponent p`, the Bochner--Riesz
multiplier of that order has a bounded extension to `Lᵖ(ℝ³)` (`HasBoundedExtension`).

Wu (2023, §1; read in arXiv:2008.13043v2, 2020) states the Bochner--Riesz conjecture in `ℝⁿ` as
Conjecture 1.1 and presents his range `13/4 ≤ max p p'` as "a small improvement of the Bochner-Riesz
conjecture in ℝ³"; Guo, Oh, Wang, Wu and Zhang (2025, Remark 1.4; read in arXiv:2104.11188v1)
recovered that range by a different argument. OpenAI's manuscript "Local smoothing for the Euclidean
wave equation" (25 October 2026, released in the openai/math repository, unrefereed) claims the
Bochner--Riesz conjecture in every dimension `n ≥ 2` (Theorem 10.1).

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description and table of upper bounds; S. Wu, On
the Bochner–Riesz operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Conjecture 1.1, Theorem 1.2);
S. Guo, C. Oh, H. Wang, S. Wu and R. Zhang, The Bochner–Riesz problem: an old approach
revisited, Peking Math. J. 8 (2025), 201–270, https://doi.org/10.1007/s42543-023-00082-4
(arXiv:2104.11188v1, Remark 1.4); OpenAI, Local smoothing for the Euclidean wave equation
(manuscript, 25 October 2026), Theorem 10.1.
-/
public theorem_wanted bochnerRieszConjecture_holds : bochnerRieszConjecture

/--
The conjectured value `C77 = 3` (`conjecturalValue`).

Optimization Problems record 77a (at commit `2c1968cd`, 26 September 2026) writes: "The conjectural
value is `C₇₇ = 3`, and the best established range is `3 ≤ C₇₇ ≤ 13/4`", the upper bound being Wu's.
OpenAI's manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026, released in
the openai/math repository, unrefereed) claims the Bochner--Riesz conjecture in every dimension
`n ≥ 2` (Theorem 10.1).

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; S. Wu, On the Bochner–Riesz
operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Conjecture 1.1, Theorem 1.2);
OpenAI, Local smoothing for the Euclidean wave equation (manuscript, 25 October 2026),
Theorem 10.1.
-/
public theorem_wanted conjecturalValue_holds : conjecturalValue

/--
The lower bound `3 ≤ C77` (`establishedLowerBound`).

Optimization Problems record 77a lists `3` as the lower bound, immediate from the definition of
`C₇₇` as an infimum over thresholds `Γ ≥ 3`, and conjectured to be sharp.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of lower bounds, citing S. Wu, On the
Bochner–Riesz operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Conjecture 1.1).
-/
public theorem_wanted establishedLowerBound_holds : establishedLowerBound

/--
The upper bound `C77 ≤ 5` (`historicalUpperBoundFive`).

Optimization Problems record 77a lists `5` as the classical `TT*` range. Wu attributes to Tomas
the Bochner--Riesz conjecture in `ℝⁿ` for $\max\{p, p/(p-1)\} \ge 2(n+2)/(n-1)$, via a
`TT*` method.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of upper bounds; P. A. Tomas, A restriction
theorem for the Fourier transform, Bull. Amer. Math. Soc. 81 (1975), no. 2, 477–478,
https://doi.org/10.1090/S0002-9904-1975-13790-6; S. Wu, On the Bochner–Riesz operator in ℝ³,
J. Anal. Math. 149 (2023), no. 2, 677–718, https://doi.org/10.1007/s11854-022-0263-y
(arXiv:2008.13043v2, Introduction, p. 1).
-/
public theorem_wanted historicalUpperBoundFive_holds : historicalUpperBoundFive

/--
The upper bound `C77 ≤ 10/3` (`historicalUpperBoundTenThirds`).

Wu attributes to Lee the Bochner--Riesz conjecture in `ℝ³` for
$\max\{p, p/(p-1)\} \ge 10/3$, which Wu calls the best result in `ℝ³` so far.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of upper bounds; S. Lee, Improved bounds for
Bochner-Riesz and maximal Bochner-Riesz operators, Duke Math. J. 122 (2004), no. 1, 205–232,
https://doi.org/10.1215/S0012-7094-04-12217-1; S. Lee, Linear and bilinear estimates for
oscillatory integral operators related to restriction to hypersurfaces, J. Funct. Anal. 241
(2006), no. 1, 56–98, https://doi.org/10.1016/j.jfa.2006.05.011; S. Wu, On the Bochner–Riesz
operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Introduction, p. 1).
-/
public theorem_wanted historicalUpperBoundTenThirds_holds : historicalUpperBoundTenThirds

/--
The upper bound `C77 ≤ 13/4` (`currentUpperBoundThirteenFourths`).

Wu proved the Bochner--Riesz conjecture in `ℝ³` for $\max\{p, p/(p-1)\} \ge 3.25$; Guo, Oh,
Wang, Wu and Zhang recovered this range by a different argument.

Source: S. Wu, On the Bochner–Riesz operator in ℝ³, J. Anal. Math. 149 (2023), no. 2,
677–718, https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Theorem 1.2); S. Guo,
C. Oh, H. Wang, S. Wu and R. Zhang, The Bochner–Riesz problem: an old approach revisited,
Peking Math. J. 8 (2025), 201–270, https://doi.org/10.1007/s42543-023-00082-4
(arXiv:2104.11188v1, Remark 1.4); Optimization Problems record 77a
(`optimizationproblems/constants/77a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`),
table of upper bounds.
-/
public theorem_wanted currentUpperBoundThirteenFourths_holds : currentUpperBoundThirteenFourths

/--
The range `3 ≤ C77 ∧ C77 ≤ 13/4` (`bestEstablishedRange`).

Optimization Problems record 77a gives `3 ≤ C₇₇ ≤ 13/4` as the best established range: the
lower bound is immediate from the definition of `C₇₇`, and the upper bound is Wu's theorem.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; S. Wu, On the Bochner–Riesz
operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Theorem 1.2).
-/
public theorem_wanted bestEstablishedRange_holds : bestEstablishedRange

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
