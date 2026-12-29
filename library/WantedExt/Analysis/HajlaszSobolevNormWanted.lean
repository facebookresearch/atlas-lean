/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The infimum norm of two-point controls

The Hajłasz–Sobolev norm on $\mathbb{R}^n$, defined through two-point controls.
-/

@[expose] public noncomputable section

namespace WantedExt.Analysis.HajlaszSobolevNormWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- Two-point control predicate: $g \in \mathcal{D}(u)$ (private helper).
private def IsTwoPointControl {n : ℕ} (u : E n → ℝ) (g : E n → ℝ≥0∞) : Prop :=
  AEMeasurable g volume ∧
    ∃ N : Set (E n), volume N = 0 ∧
      ∀ x y : E n, x ∉ N → y ∉ N → x ≠ y →
        ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal ‖x - y‖ * (g x + g y)

/-- **The infimum norm of two-point controls.** Let $1 < p < \infty$ and let
$u \in L^p(\mathbb{R}^n)$ be real valued, with Lebesgue measure understood. A measurable
function $g : \mathbb{R}^n \to [0, \infty]$ is a two-point control for $u$, written
$g \in \mathcal{D}(u)$, when there is a null set $N$ such that
$|u(x) - u(y)| \le |x - y|\,[g(x) + g(y)]$ for all $x, y \in \mathbb{R}^n \setminus N$ with
$x \ne y$, where $|x - y|$ is Euclidean distance. For $u \in L^p(\mathbb{R}^n)$ the value is
$\|u\|_{L^p} + \inf_{g \in \mathcal{D}(u) \cap L^p} \|g\|_{L^p} \in [0, \infty]$, which is
$+\infty$ when no two-point control of $u$ lies in $L^p$. The conditions $1<p<\infty$ and $u\in
L^p(\mathbb{R}^n)$ are the source's setting; the definition does not use them.

Source: Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §5.4, Definition 5.39 and
(5.40), p. 145 (https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148). -/
public def_wanted hajlaszSobolevNorm (n : ℕ) (p : ℝ≥0∞) (_hp : 1 < p) (_hp_top : p < ⊤)
    (u : E n → ℝ) (_hu : MemLp u p volume) :
    { N : ℝ≥0∞ //
      N = eLpNorm u p volume +
        sInf { r : ℝ≥0∞ | ∃ g : E n → ℝ≥0∞,
          IsTwoPointControl u g ∧ MemLp g p volume ∧ eLpNorm g p volume = r } }

end WantedExt.Analysis.HajlaszSobolevNormWanted
