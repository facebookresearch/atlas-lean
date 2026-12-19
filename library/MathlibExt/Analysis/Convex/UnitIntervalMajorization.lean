/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Majorization of non-decreasing functions on the unit interval

In `L¹([0, 1])`, the space of classes of functions integrable on `[0, 1]` for Lebesgue measure,
equal almost everywhere, a class is non-decreasing when it has a representative non-decreasing on
`[0, 1]`. For non-decreasing classes `f`, `g`, `f` majorizes `g`, written `g ≺ f`, when
`∫_x^1 g ≤ ∫_x^1 f` for every `x ∈ [0, 1]`, with equality at `x = 0`; `f` weakly majorizes `g`,
written `g ≺_w f`, when only the inequalities hold. For a function `f` non-decreasing on `[0, 1]`
and right-continuous on `[0, 1)`, the sets `MPS(f)`, `MPS_w(f)` and `MPC(f)` of `L¹([0, 1])`
collect the non-decreasing classes that `f` majorizes, the non-negative ones that `f` weakly
majorizes, and those that majorize `f` and take values between `f(0)` and `f(1)`.

## Main definitions

* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.Majorizes`: majorization, `g ≺ f`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.WeaklyMajorizes`: weak majorization,
  `g ≺_w f`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.meanPreservingSpreads`: `MPS(f)`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.weakMeanPreservingSpreads`: `MPS_w(f)`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.meanPreservingContractions`: `MPC(f)`.

## Implementation notes

`L¹([0, 1])` is Mathlib's `Lp ℝ 1` for Lebesgue measure restricted to `[0, 1]`, and the
integrals of a class are those of any of its representatives. The `f` defining the three sets
is a function, not a class, as its values `f(0)` and `f(1)` enter `MPC(f)`; it enters the
majorization through its class. The pointwise conditions on the members, non-negativity and
`f(0) ≤ g ≤ f(1)`, hold almost everywhere on `[0, 1]`, as conditions on classes.

## References

* A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic
  applications", Econometrica 89 (2021), 1557–1593.
-/

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.Analysis.Convex.UnitIntervalMajorization

-- Lebesgue measure on `[0, 1]`.
noncomputable abbrev unitVolume : Measure ℝ := volume.restrict (Icc 0 1)

-- `L¹([0, 1])`: the classes of functions integrable on `[0, 1]`, equal almost everywhere.
abbrev L1UnitInterval : Type := Lp ℝ 1 unitVolume

open Classical in
-- The class of a function integrable on `[0, 1]`, and `0` for any other function.
noncomputable def toL1 (f : ℝ → ℝ) : L1UnitInterval :=
  if h : Integrable f unitVolume then h.toL1 f else 0

-- A class of `L¹([0, 1])` is non-decreasing when it has a representative non-decreasing on
-- `[0, 1]`.
def IsNondecreasing (g : L1UnitInterval) : Prop :=
  ∃ h : ℝ → ℝ, MonotoneOn h (Icc 0 1) ∧ g =ᵐ[unitVolume] h

-- A function non-decreasing on `[0, 1]` and right-continuous at every point of `[0, 1)`.
def IsNondecreasingRightContinuous (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Icc 0 1) ∧ ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt f (Ici x) x

/-- **Majorization of non-decreasing functions on the unit interval.** In $L^1([0, 1])$, the
space of classes of functions integrable on $[0, 1]$ for Lebesgue measure, equal almost
everywhere, let $f$ and $g$ be non-decreasing, that is, each a.e. equal on $[0, 1]$ to a
non-decreasing function. Then $f$ *majorizes* $g$, written $g \prec f$, if
$$
\int_x^1 g(s)\, ds \le \int_x^1 f(s)\, ds \quad \text{for all } x \in [0, 1], \qquad
\int_0^1 g(s)\, ds = \int_0^1 f(s)\, ds.
$$

Source: introduced here, for the majorization of A. Kleiner, B. Moldovanu and P. Strack, "Extreme
points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in the
published article as posted by A. Kleiner), Section 1.1, condition (1), which is stated there for
non-decreasing right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$, here identified
when equal almost everywhere. -/
def Majorizes (f g : L1UnitInterval) : Prop :=
  IsNondecreasing f ∧ IsNondecreasing g ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∫ s in Icc x 1, g s ∂unitVolume ≤ ∫ s in Icc x 1, f s ∂unitVolume) ∧
    ∫ s, g s ∂unitVolume = ∫ s, f s ∂unitVolume

/-- **Weak majorization of non-decreasing functions on the unit interval.** In $L^1([0, 1])$,
the space of classes of functions integrable on $[0, 1]$ for Lebesgue measure, equal almost
everywhere, let $f$ and $g$ be non-decreasing, that is, each a.e. equal on $[0, 1]$ to a
non-decreasing function. Then $f$ *weakly majorizes* $g$, written $g \prec_w f$, if
$\int_x^1 g(s)\, ds \le \int_x^1 f(s)\, ds$ for all $x \in [0, 1]$.

Source: introduced here, for the weak majorization of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 1.1, which is stated there for
non-decreasing right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$, here identified
when equal almost everywhere. -/
def WeaklyMajorizes (f g : L1UnitInterval) : Prop :=
  IsNondecreasing f ∧ IsNondecreasing g ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∫ s in Icc x 1, g s ∂unitVolume ≤ ∫ s in Icc x 1, f s ∂unitVolume

/-- **The mean-preserving spreads of a non-decreasing function.** Let $f : [0, 1] \to \mathbb{R}$
be non-decreasing and right-continuous. Then $\mathrm{MPS}(f)$ is the set of the non-decreasing
classes $g$ of $L^1([0, 1])$, the space of classes of functions integrable on $[0, 1]$ for
Lebesgue measure, equal almost everywhere, with $g \prec f$.

Source: introduced here, for the set $\mathrm{MPS}(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for non-decreasing
right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$, here identified when equal
almost everywhere. -/
def meanPreservingSpreads (f : ℝ → ℝ) : Set L1UnitInterval :=
  {g | IsNondecreasingRightContinuous f ∧ Majorizes (toL1 f) g}

/-- **The weak mean-preserving spreads of a non-decreasing function.** Let
$f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous. Then $\mathrm{MPS}_w(f)$ is
the set of the non-decreasing classes $g$ of $L^1([0, 1])$, the space of classes of functions
integrable on $[0, 1]$ for Lebesgue measure, equal almost everywhere, that are non-negative almost
everywhere and satisfy $g \prec_w f$.

Source: introduced here, for the set $\mathrm{MPS}_w(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for non-decreasing
right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$, here identified when equal
almost everywhere. -/
def weakMeanPreservingSpreads (f : ℝ → ℝ) : Set L1UnitInterval :=
  {g | IsNondecreasingRightContinuous f ∧ WeaklyMajorizes (toL1 f) g ∧ 0 ≤ᵐ[unitVolume] g}

/-- **The mean-preserving contractions of a non-decreasing function.** Let
$f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous. Then $\mathrm{MPC}(f)$ is the
set of the non-decreasing classes $g$ of $L^1([0, 1])$, the space of classes of functions
integrable on $[0, 1]$ for Lebesgue measure, equal almost everywhere, with $f \prec g$ and
$f(0) \le g \le f(1)$ almost everywhere.

Source: introduced here, for the set $\mathrm{MPC}(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for non-decreasing
right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$, here identified when equal
almost everywhere. -/
def meanPreservingContractions (f : ℝ → ℝ) : Set L1UnitInterval :=
  {g | IsNondecreasingRightContinuous f ∧ Majorizes g (toL1 f) ∧
    ∀ᵐ s ∂unitVolume, f 0 ≤ g s ∧ g s ≤ f 1}

-- A function non-decreasing on `[0, 1]` is integrable on `[0, 1]`.
theorem integrable_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) :
    Integrable f unitVolume :=
  hf.integrableOn_isCompact isCompact_Icc

-- The class of a function integrable on `[0, 1]` is a.e. equal to it.
theorem toL1_ae_eq {f : ℝ → ℝ} (hf : Integrable f unitVolume) : toL1 f =ᵐ[unitVolume] f := by
  simp only [toL1, hf, ↓reduceDIte]
  exact hf.coeFn_toL1

-- The class of a function non-decreasing on `[0, 1]` is non-decreasing.
theorem isNondecreasing_toL1 {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) :
    IsNondecreasing (toL1 f) :=
  ⟨f, hf, toL1_ae_eq (integrable_of_monotoneOn hf)⟩

-- Majorization is reflexive on the non-decreasing classes.
theorem majorizes_refl {f : L1UnitInterval} (hf : IsNondecreasing f) : Majorizes f f :=
  ⟨hf, hf, fun _ _ => le_rfl, rfl⟩

-- Majorization implies weak majorization.
theorem Majorizes.weaklyMajorizes {f g : L1UnitInterval} (h : Majorizes f g) :
    WeaklyMajorizes f g :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end MathlibExt.Analysis.Convex.UnitIntervalMajorization
