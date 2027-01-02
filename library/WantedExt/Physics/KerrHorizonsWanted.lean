/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import PhyslibExt.Relativity.KerrHorizons
public import PhyslibExt.Relativity.KerrMetric

/-!
# Horizons and extremality of the Kerr metric

The horizons of the Kerr metric of `PhyslibExt.Relativity.KerrMetric` and its extremal limit,
stated with the coordinate causal notions of `PhyslibExt.Relativity.KerrHorizons` and registered
as a `theorem_wanted`.

* `kerr_horizons_and_extremality`: the zeros `r± = M ± √(M² - a²)` of `Δ` for `|a| ≤ M` and their
  position, the causal character of the hypersurfaces `{r = c}`, the null hypersurfaces
  `{r = r±}` in ingoing Kerr coordinates, and the extremal and overspinning cases.
-/

public section

set_option autoImplicit false

namespace WantedExt.Physics

open Set

/-- **Horizons and extremality of the Kerr metric.** For the Kerr metric with $M > 0$, the
function $\Delta = r^2 - 2Mr + a^2$ has real zeros $r_\pm = M \pm \sqrt{M^2 - a^2}$ exactly when
$|a| \le M$. For $a \neq 0$ both hypersurfaces $r = r_\pm$ are null, for $a = 0$ only $r_+ = 2M$
is; they merge at $r = M$ when $|a| = M$, and there is no horizon when $|a| > M$.

1. If $|a| < M$, $\Delta$ has two distinct zeros $r_{-} < r_{+}$, with
   $0 \le r_{-} < M < r_{+} \le 2M$ and $r_- = 0$ only for $a = 0$. If $|a| = M$ (extremal),
   $\Delta = (r - M)^2$ has the double zero $r = M$. If $|a| > M$, $\Delta > 0$ for every real $r$.
2. For a constant $c \neq 0$ with $\Delta(c) \neq 0$, the hypersurface $\{r = c\}$ of the
   Boyer–Lindquist chart is timelike if $\Delta(c) > 0$ and spacelike if $\Delta(c) < 0$; so for
   $|a| < M$ the differential $dr$ is timelike in $r_- < r < r_+$, $r$ is strictly monotone along
   every causal curve there, and $r$ or $-r$, according to the time orientation, is a time
   function on that region.
3. In ingoing Kerr coordinates the metric extends analytically across every root of $\Delta$ at
   which $\Sigma \ne 0$, and for $a \neq 0$, $|a| \le M$, each hypersurface $\{r = r_\pm\}$ is a
   smooth null hypersurface. For $a = 0$ only $\{r = 2M\}$ is such a hypersurface: $r_- = 0$ lies
   on $\Sigma = 0$, which the chart excludes.
4. At the endpoint $|a| = M$ the region between the horizons is empty; for $|a| > M$ the ring
   singularity at $\Sigma = 0$ is not hidden behind any horizon.

Here the metric is `kerrMetric M a` on the Boyer–Lindquist chart `kerrChart M a` and
`kerrMetricIngoing M a` on the ingoing chart ($\theta \in (0, \pi)$, $\Sigma \ne 0$), $r$ is the
coordinate of index $1$, and the causal notions are those of `PhyslibExt.Relativity.KerrHorizons`.
Introduced here: the analytic extension is stated as analyticity of the ingoing components, their
Lorentzian form and their pullback to `kerrMetric M a`, and "no horizon" as no null hypersurface
$\{r = c\}$ of the ingoing chart.

Source: as stated on the repository page
`graph/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md`,
which credits [R. H. Boyer and R. W. Lindquist, *Maximal analytic extension of the Kerr metric*
(pp. 265–281)][boyerLindquist1967] (not read; unverified), [B. Carter, *Global structure of the
Kerr family of gravitational fields*][carter1968global] (not read; unverified), [M. Visser, *The
Kerr spacetime: a brief introduction* (§9 (the zeros $r_\pm$ of $\Delta$ are coordinate, not
curvature, singularities))][visser2007kerr] (not read; unverified), [D. Tong, *General Relativity*
(§6.3.2: $\Delta = (r - r_+)(r - r_-)$, the extremal bound $a \le GM$, and the continuation across
$r = r_\pm$ in the Kerr coordinates (6.29))][tong2019generalRelativity] (not read; unverified) and
[H. S. Reall, *Black Holes* (§7.3, Eqs. (7.4)–(7.9): Kerr coordinates, the metric (7.7) smooth at
$r = r_+$, and $r = r_+$ as a null hypersurface)][reall2024blackHoles] (not read; unverified). -/
public theorem_wanted kerr_horizons_and_extremality {M : ℝ} (hM : 0 < M) (a : ℝ) :
    let g := kerrMetric M a
    let gi := kerrMetricIngoing M a
    let U := kerrChart M a
    let V : Set (Fin 4 → ℝ) := {y | y 2 ∈ Ioo 0 Real.pi ∧ kerrSigma a (y 1) (y 2) ≠ 0}
    let rp := M + Real.sqrt (M ^ 2 - a ^ 2)
    let rm := M - Real.sqrt (M ^ 2 - a ^ 2)
    let R : Set (Fin 4 → ℝ) := {x | x ∈ U ∧ rm < x 1 ∧ x 1 < rp}
    let IsLorentzian : Matrix (Fin 4) (Fin 4) ℝ → Prop := fun A =>
      ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
        P.transpose * A * P = Matrix.diagonal ![-1, 1, 1, 1]
    -- the real zeros of `Δ`
    ((∃ r : ℝ, kerrDelta M a r = 0) ↔ |a| ≤ M) ∧
    (|a| ≤ M → kerrDelta M a rp = 0 ∧ kerrDelta M a rm = 0) ∧
    -- part 1
    (|a| < M → rm < rp ∧ 0 ≤ rm ∧ rm < M ∧ M < rp ∧ rp ≤ 2 * M ∧ (rm = 0 ↔ a = 0) ∧
      ∀ r : ℝ, kerrDelta M a r = 0 ↔ r = rp ∨ r = rm) ∧
    (|a| = M → rp = M ∧ rm = M ∧ ∀ r : ℝ, kerrDelta M a r = (r - M) ^ 2) ∧
    (M < |a| → ∀ r : ℝ, 0 < kerrDelta M a r) ∧
    -- part 2
    (∀ c : ℝ, c ≠ 0 → kerrDelta M a c ≠ 0 →
      (0 < kerrDelta M a c → IsTimelikeLevelSet g U 1 c) ∧
        (kerrDelta M a c < 0 → IsSpacelikeLevelSet g U 1 c)) ∧
    (|a| < M →
      (∀ x ∈ R, IsTimelikeCoordDifferential g 1 x) ∧
      (∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ), IsCausalCurveIn g R J γ →
        StrictMonoOn (fun s ↦ γ s 1) J ∨ StrictAntiOn (fun s ↦ γ s 1) J) ∧
      ∀ T : (Fin 4 → ℝ) → Fin 4 → ℝ, IsTimeOrientation g R T →
        IsTimeFunction g R T (fun x ↦ x 1) ∨ IsTimeFunction g R T (fun x ↦ -x 1)) ∧
    -- part 3
    (∀ i j : Fin 4, AnalyticOnNhd ℝ (fun y ↦ gi y i j) V) ∧
    (∀ y ∈ V, IsLorentzian (gi y)) ∧
    (∀ x ∈ U, ∀ y : Fin 4 → ℝ, y 1 = x 1 → y 2 = x 2 →
      let D := kerrDelta M a (x 1)
      let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
        !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
           0, 1, 0, 0;
           0, 0, 1, 0;
           0, a / D, 0, 1]
      Jac.transpose * gi y * Jac = g x) ∧
    (a ≠ 0 → |a| ≤ M → IsNullLevelSet gi V 1 rp ∧ IsNullLevelSet gi V 1 rm) ∧
    (a = 0 → IsNullLevelSet gi V 1 (2 * M) ∧ (∀ c : ℝ, IsNullLevelSet gi V 1 c → c = 2 * M) ∧
      ∀ θ : ℝ, kerrSigma a rm θ = 0) ∧
    -- part 4
    (|a| = M → R = ∅) ∧
    (M < |a| → ∀ c : ℝ, ¬IsNullLevelSet gi V 1 c)

end WantedExt.Physics
