/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/LogBrunnMinkowski.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`: the abbreviation `Space` (here `Ambient`);
the definitions `IsConvexBody`, `OriginSymmetric`, `support` and `wulff` (here `IsConvexBody`,
`IsOriginSymmetric`, `supportValue` and `wulffBody`); `logCombination` (here the `p = 0` case of
`lpWulffData`, together with `lpCombination`); and the statement of the theorem `main`,
generalised here as `statement`.
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Batteries.Util.ProofWanted

open Set
open MeasureTheory

namespace MathlibExt.Geometry.LPBrunnMinkowskiConjectureWanted

/-- The standard Euclidean realization of `ℝ^n`. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Ambient n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Symmetry through the origin. -/
def IsOriginSymmetric {n : ℕ} (K : Set (Ambient n)) : Prop :=
  ∀ x : Ambient n, x ∈ K ↔ -x ∈ K

/-- The support value `h_K(u) = sup {⟪x,u⟫ | x ∈ K}`. -/
noncomputable def supportValue {n : ℕ} (K : Set (Ambient n)) (u : Ambient n) : ℝ :=
  sSup ((fun x : Ambient n ↦ inner ℝ x u) '' K)

/-- The Wulff (Aleksandrov) body cut out by data on unit directions. -/
def wulffBody {n : ℕ} (f : Ambient n → ℝ) : Set (Ambient n) :=
  {x | ∀ u : Ambient n, ‖u‖ = 1 → inner ℝ x u ≤ f u}

/-- The Wulff data for the weighted `L_p` combination, including its logarithmic `p = 0` limit. -/
noncomputable def lpWulffData {n : ℕ} (p t : ℝ)
    (K C : Set (Ambient n)) (u : Ambient n) : ℝ :=
  if p = 0 then
    Real.rpow (supportValue K u) (1 - t) * Real.rpow (supportValue C u) t
  else
    Real.rpow
      ((1 - t) * Real.rpow (supportValue K u) p + t * Real.rpow (supportValue C u) p)
      (1 / p)

/-- For `0 ≤ p < 1`, the `L_p` combination is the Wulff/Aleksandrov body, not a formal support-function sum. -/
noncomputable def lpCombination {n : ℕ} (p t : ℝ)
    (K C : Set (Ambient n)) : Set (Ambient n) :=
  wulffBody (lpWulffData p t K C)

/-- The origin-symmetric $L_p$ Brunn--Minkowski conjecture for every dimension $n$, every $p$ with
$0 \le p < 1$, and every $t$ with $0 \le t \le 1$. Let $K$ and $C$ be origin-symmetric convex bodies
in $\mathbb{R}^n$: compact convex sets with nonempty interior such that, for every
$x \in \mathbb{R}^n$, $x \in K$ exactly when $-x \in K$, and likewise for $C$. Write
$h_K(u) = \sup_{x \in K} \langle x, u \rangle$ and $h_C(u) = \sup_{x \in C} \langle x, u \rangle$
for the support functions of $K$ and $C$, and let
$f(u) = \big((1-t)\,h_K(u)^p + t\,h_C(u)^p\big)^{1/p}$ when $p > 0$ and
$f(u) = h_K(u)^{1-t}\,h_C(u)^t$ when $p = 0$. The $L_p$ combination of $K$ and $C$ is the Wulff body
$\{x : \langle x, u \rangle \le f(u) \text{ for every unit vector } u\}$, and the conjecture is that
its volume (Lebesgue measure) is at least $\operatorname{vol}(K)^{1-t}\,\operatorname{vol}(C)^t$.
Its case $p = 0$ in dimensions $n \ge 1$ is
[The logarithmic Brunn–Minkowski conjecture](../logarithmic-brunn-minkowski.md).
-/
def statement : Prop :=
  ∀ (n : ℕ) (p : ℝ), p ∈ Ico (0 : ℝ) 1 →
      ∀ K C : Set (Ambient n),
        IsConvexBody K → IsOriginSymmetric K →
        IsConvexBody C → IsOriginSymmetric C →
        ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
          volume (lpCombination p t K C) ≥
            ENNReal.rpow (volume K) (1 - t) * ENNReal.rpow (volume C) t

/--
**The $L_p$ Brunn–Minkowski inequality for origin-symmetric convex bodies, $0 \le p < 1$ (claim).**
`statement` in full, as a statement: for every `n`, every `p` with `0 ≤ p < 1`, all origin-symmetric
convex bodies `K` and `C` in `Ambient n` (compact convex sets with nonempty interior) and every
`t ∈ [0, 1]`, `volume (lpCombination p t K C) ≥ volume K ^ (1 - t) * volume C ^ t`. Here
`lpCombination p t K C` is the Wulff body `{x | ⟪x, u⟫ ≤ f u for every unit vector u}` of
`f u = ((1 - t) * h_K(u) ^ p + t * h_C(u) ^ p) ^ (1 / p)`, and of
`f u = h_K(u) ^ (1 - t) * h_C(u) ^ t` when `p = 0`, where `h_K(u) = sSup {⟪x, u⟫ | x ∈ K}`.

Source: E. Milman, Centro-affine differential geometry and the log-Minkowski problem,
arXiv:2104.12408v5 (29 October 2026), §1 (states that the even log-Brunn–Minkowski conjecture,
the case $p = 0$, remains open in general for $n \ge 3$); published version: J. Eur. Math. Soc.
27(2) (2025), 709–772, https://doi.org/10.4171/JEMS/1386.

Source: K. J. Böröczky, E. Lutwak, D. Yang and G. Zhang, The log-Brunn–Minkowski inequality,
Adv. Math. 231(3-4) (2012), 1974–1997, https://doi.org/10.1016/j.aim.2012.07.015.

Source: OpenAI, The logarithmic Brunn–Minkowski conjecture, preprint, listed as result 091 of the
OpenAI Research Catalog (4 December 2026),
<https://raw.githubusercontent.com/openai/math/refs/heads/main/overview.pdf> (claims a proof of
the case $p = 0$ in every dimension; unrefereed).

Sources: One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it. -/
theorem_wanted statement_holds : statement

end MathlibExt.Geometry.LPBrunnMinkowskiConjectureWanted
