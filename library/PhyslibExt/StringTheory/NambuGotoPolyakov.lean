/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Geometry.Hyperbolic.LorentzMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Sign

/-!
# Nambu–Goto and Polyakov string actions

The two classical actions of a relativistic string, written in one coordinate chart of its
worldsheet.

## i. Overview

A string in the Minkowski space $\mathbb R^{1,d}$, with metric
$\eta = \mathrm{diag}(-1, 1, \dots, 1)$ (time first; `MathlibExt.Hyperbolic.lorentzSignature d`),
sweeps out a worldsheet. In one coordinate chart, with coordinates
$\sigma = (\sigma^0, \sigma^1) \in \mathbb R^2$, the string is a map
$X : \mathbb R^2 \to \mathbb R^{d+1}$ with induced metric
$\gamma_{ab} = \eta_{\mu\nu}\,\partial_aX^\mu\partial_bX^\nu$. Over a set $K$ of coordinates, the
Nambu–Goto action of $X$ and the Polyakov action of $X$ and a worldsheet metric $h$ are
$$S_{\mathrm{NG}}[X] = -T\int_K\sqrt{-\det\gamma}, \qquad
S_{\mathrm P}[X,h] = -\frac T2\int_K\sqrt{-\det h}\,h^{ab}\gamma_{ab}.$$

The worldsheet is one coordinate chart: points are maps `Fin 2 → ℝ`, the measure is Lebesgue
measure, and metrics are $2 \times 2$ matrices. Partial derivatives of fields are Fréchet
derivatives applied to the standard basis vectors; the pullback of a metric uses the Jacobian
matrix of derivatives along the coordinate lines, which agrees with them where the map is
differentiable. The square root of a negative number is $0$ in Lean and the inverse of
a singular matrix is $0$; the densities are defined for every map and metric, and the results
state where they apply. Smoothness of matrix-valued maps is stated entry by entry, and changes of
coordinates are maps between subsets of $\mathbb R^2$. The first-variation statements (the
variation in the metric, the matter equation, the Nambu–Goto equation of motion and the classical
equivalence of the critical points) are not proved here.

## ii. Key results

* `polyakovAction_comp`, `nambuGotoAction_comp`: for a change of coordinates $f$ that is injective
  on a measurable set $s$ and differentiable at every point of $s$, and an $X$ differentiable at
  every point of $f(s)$, $S_{\mathrm P}[X \circ f, f^*h]$ over $s$ is $S_{\mathrm P}[X, h]$ over
  $f(s)$, and likewise for $S_{\mathrm{NG}}$.
* `polyakovAction_weyl`: the Polyakov action is invariant under $h \mapsto e^{2\omega}h$.
* `polyakovAction_poincare`, `nambuGotoAction_poincare`: for a measurable $K$ and an $X$
  differentiable at every point of $K$, both actions over $K$ are invariant under
  $X \mapsto \Lambda X + c$ with $\Lambda^{\mathsf T}\eta\Lambda = \eta$.
* `metricContraction_stressTensor`: for a symmetric $h$, the stress tensor
  $T_{ab} = \gamma_{ab} - \frac12 h_{ab}h^{cd}\gamma_{cd}$ is traceless, $h^{ab}T_{ab} = 0$.
* `stressTensor_eq_zero_iff_exists`: for a symmetric $h$ with $\det h \ne 0$, $T_{ab} = 0$ exactly
  when $\gamma = \lambda h$ for some $\lambda$.
* `polyakovAction_conformal`, `polyakovAction_conformal_of_pos`: on a preconnected $U$, for a
  continuous $\mu$ with no zero in $U$ and every measurable $K \subseteq U$,
  $S_{\mathrm P}[X, \mu\gamma] = \operatorname{sgn}(\mu(\sigma_0))\,S_{\mathrm{NG}}[X]$ over $K$
  for every $\sigma_0 \in U$; the actions agree over a measurable $K$ on which $\mu > 0$.
* `stressTensor_eq_zero_iff_of_conformalGauge`, `waveOperator_of_conformalGauge`: where
  $h = e^{2\omega}\,\mathrm{diag}(-1, 1)$, $T_{ab} = 0$ reads $\gamma_{01} = 0$ and
  $\gamma_{00} + \gamma_{11} = 0$; on an open set where $h$ has this form, the wave operator is
  $\partial_1^2X - \partial_0^2X$.

## iii. Table of contents

* A. The setting
  * A.1. Worldsheet fields
  * A.2. The actions
  * A.3. Critical points
  * A.4. Unfolding the definitions
* B. Algebra of $2 \times 2$ metrics
* C. Symmetries
  * C.1. Weyl invariance
  * C.2. Poincaré invariance
  * C.3. Changes of coordinates
* D. The metric equation
* E. The actions on a conformal multiple of the induced metric
* F. Conformal gauge

## iv. References

* [D. Tong, *Lectures on String Theory* (§1.1, the signature and (1.6); §1.2, (1.12)–(1.13),
  (1.17) and (1.21); §1.3, (1.22)–(1.28) and (1.30)–(1.33))][tong2012string].
-/

public section

open MeasureTheory Matrix Set
open MathlibExt.Hyperbolic (lorentzSignature)
open MetaMathlibExt (jacobianMatrix)
open scoped ContDiff

namespace PhyslibExt.StringTheory

variable {d : ℕ}

/-! ## A. The setting -/

/-! ### A.1. Worldsheet fields -/

/-- **Worldsheet partial derivative.** For a map $X$ from the worldsheet coordinates
$\sigma = (\sigma^0, \sigma^1)$ to $\mathbb R^{d+1}$, $\partial_aX(\sigma)$ is the Fréchet
derivative of $X$ at $\sigma$ applied to the $a$-th standard basis vector; it is $0$ where $X$ is
not differentiable.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting). -/
noncomputable def worldsheetPartial (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (a : Fin 2)
    (σ : Fin 2 → ℝ) : Fin (d + 1) → ℝ :=
  fderiv ℝ X σ (Pi.single a 1)

/-- **Induced metric.** For a map $X$ from the worldsheet coordinates to $\mathbb R^{d+1}$, the
induced tensor at $\sigma$ is $\gamma_{ab} = \eta_{\mu\nu}\,\partial_aX^\mu\,\partial_bX^\nu$, with
$\eta = \mathrm{diag}(-1, 1, \dots, 1)$ the Minkowski metric.

Source: [D. Tong, *Lectures on String Theory* (§1.1, the signature; §1.2, (1.12))][tong2012string].
-/
noncomputable def inducedMetric (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (σ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b =>
    worldsheetPartial X a σ ⬝ᵥ (lorentzSignature d *ᵥ worldsheetPartial X b σ)

/-- **Contraction with an inverse metric.** For $2 \times 2$ matrices $h$ and $\gamma$, the number
$h^{ab}\gamma_{ab} = \sum_{a,b}(h^{-1})_{ab}\,\gamma_{ab}$; it is $0$ when $h$ is singular.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting). -/
noncomputable def metricContraction (h γ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ a, ∑ b, h⁻¹ a b * γ a b

/-- **Timelike immersion.** A map $X$ from the worldsheet coordinates to $\mathbb R^{d+1}$ is a
timelike immersion on $U$ if it is smooth on $U$ and its induced metric has
$\det\gamma(\sigma) < 0$ at every $\sigma \in U$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting). -/
def IsTimelikeImmersionOn (U : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) : Prop :=
  ContDiffOn ℝ ∞ X U ∧ ∀ σ ∈ U, (inducedMetric X σ).det < 0

/-- **Lorentzian worldsheet metric.** A field $h$ of $2 \times 2$ matrices is a Lorentzian metric
on $U$ if each entry is smooth on $U$ and, at every $\sigma \in U$, $h(\sigma)$ is symmetric with
$\det h(\sigma) < 0$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting). -/
def IsLorentzianMetricOn (U : Set (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Prop :=
  (∀ a b, ContDiffOn ℝ ∞ (fun σ => h σ a b) U) ∧ ∀ σ ∈ U, (h σ).IsSymm ∧ (h σ).det < 0

/-- **Worldsheet stress tensor.** $T_{ab} = \gamma_{ab} - \frac12\,h_{ab}\,h^{cd}\gamma_{cd}$, for
the induced metric $\gamma$ of $X$ and a worldsheet metric $h$, where $h^{cd} = 0$ if $h(\sigma)$
is singular.

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.24))][tong2012string]. -/
noncomputable def stressTensor (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  inducedMetric X σ - ((1 / 2) * metricContraction (h σ) (inducedMetric X σ)) • h σ

/-- **Wave operator.** For a worldsheet metric $g$, the vector with components
$\partial_a\bigl(\sqrt{-\det g}\,g^{ab}\,\partial_bX^\mu\bigr)$ at $\sigma$, $\mu = 0, \dots, d$.
For $g = h$ it is the left side of the matter equation of the Polyakov action, and for
$g = \gamma$ that of the Nambu–Goto equation of motion. Here $\sqrt{-\det g} = 0$ where
$\det g \ge 0$, $g^{ab} = 0$ where $g$ is singular, and a derivative is $0$ where the function is
not differentiable.

Source: [D. Tong, *Lectures on String Theory* (§1.2, (1.21); §1.3, (1.23))][tong2012string]. -/
noncomputable def waveOperator (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) : Fin (d + 1) → ℝ :=
  ∑ a, worldsheetPartial
    (fun σ' => √(-(g σ').det) • ∑ b, (g σ')⁻¹ a b • worldsheetPartial X b σ') a σ

/-- **Pullback of a worldsheet metric.** For a map $f$ between worldsheet coordinates, with
Jacobian matrix $J(\sigma)$, and a field $h$ of $2 \times 2$ matrices, the field
$(f^*h)(\sigma) = J(\sigma)^{\mathsf T}\,h(f(\sigma))\,J(\sigma)$.

Source: [D. Tong, *Lectures on String Theory* (§1.3.1, the transformation of $g_{\alpha\beta}$
under reparameterizations)][tong2012string]. -/
noncomputable def pullbackMetric (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacobianMatrix f σ)ᵀ * h (f σ) * jacobianMatrix f σ

/-! ### A.2. The actions -/

/-- **Nambu–Goto density.** With string tension $T$, the density $-T\sqrt{-\det\gamma(\sigma)}$
of the induced metric $\gamma$ of $X$; it is $0$ where $\det\gamma(\sigma) \ge 0$.

Source: [D. Tong, *Lectures on String Theory* (§1.2, (1.13))][tong2012string]. -/
noncomputable def nambuGotoDensity (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (σ : Fin 2 → ℝ) : ℝ :=
  -T * √(-(inducedMetric X σ).det)

/-- **Polyakov density.** With string tension $T$, the density
$-\frac T2\sqrt{-\det h(\sigma)}\,h^{ab}(\sigma)\gamma_{ab}(\sigma)$ of a map $X$ with induced
metric $\gamma$ and a worldsheet metric $h$; it is $0$ where $\det h(\sigma) \ge 0$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.22), whose prefactor $1/(4\pi\alpha')$ is
$T/2$ by (1.17))][tong2012string]. -/
noncomputable def polyakovDensity (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) : ℝ :=
  -(T / 2) * √(-(h σ).det) * metricContraction (h σ) (inducedMetric X σ)

/-- **Nambu–Goto action.** Over a set $K$ of worldsheet coordinates,
$S_{\mathrm{NG}}[X] = -T\int_K\sqrt{-\det\gamma}\,d^2\sigma$ (a Bochner integral, $0$ when the
density is not integrable on $K$).

Source: [D. Tong, *Lectures on String Theory* (§1.2, (1.13))][tong2012string]. -/
noncomputable def nambuGotoAction (T : ℝ) (K : Set (Fin 2 → ℝ))
    (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) : ℝ :=
  ∫ σ in K, nambuGotoDensity T X σ

/-- **Polyakov action.** Over a set $K$ of worldsheet coordinates,
$S_{\mathrm P}[X, h] = -\frac T2\int_K\sqrt{-\det h}\,h^{ab}\gamma_{ab}\,d^2\sigma$ (a Bochner
integral, $0$ when the density is not integrable on $K$).

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.22))][tong2012string]. -/
noncomputable def polyakovAction (T : ℝ) (K : Set (Fin 2 → ℝ))
    (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ σ in K, polyakovDensity T X h σ

/-! ### A.3. Critical points -/

/-- **Critical point of the Nambu–Goto action.** $X$ is a critical point on $U$ if, for every
compact $K \subseteq U$ and every smooth $\delta X$ whose closed support lies in the interior of
$K$, the map $\varepsilon \mapsto S_{\mathrm{NG}}[X + \varepsilon\,\delta X]$ over $K$ has
derivative $0$ at $\varepsilon = 0$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting). -/
def IsNambuGotoCriticalOn (T : ℝ) (U : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) :
    Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K → K ⊆ U →
    ∀ δX : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ), ContDiff ℝ ∞ δX → tsupport δX ⊆ interior K →
      HasDerivAt (fun ε : ℝ => nambuGotoAction T K (X + ε • δX)) 0 0

/-- **Critical point of the Polyakov action.** $(X, h)$ is a critical point on $U$ if, for every
compact $K \subseteq U$, every smooth $\delta X$ and every field $\delta h$ of symmetric matrices
with smooth entries, both with closed support in the interior of $K$, the map
$\varepsilon \mapsto S_{\mathrm P}[X + \varepsilon\,\delta X, h + \varepsilon\,\delta h]$ over $K$
has derivative $0$ at $\varepsilon = 0$. The variations $\delta h$ are symmetric, as $h$ is; at a
symmetric $h$ the first variation along an antisymmetric $\delta h$ is $0$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (Setting); the remark on
antisymmetric $\delta h$ is derived here. -/
def IsPolyakovCriticalOn (T : ℝ) (U : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K → K ⊆ U →
    ∀ (δX : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (δh : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ ∞ δX → (∀ a b, ContDiff ℝ ∞ fun σ => δh σ a b) →
      tsupport δX ⊆ interior K → tsupport δh ⊆ interior K → (∀ σ, (δh σ).IsSymm) →
      HasDerivAt (fun ε : ℝ => polyakovAction T K (X + ε • δX) (h + ε • δh)) 0 0

/-! ### A.4. Unfolding the definitions -/

-- Unfolds `worldsheetPartial`.
lemma worldsheetPartial_def (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (a : Fin 2) (σ : Fin 2 → ℝ) :
    worldsheetPartial X a σ = fderiv ℝ X σ (Pi.single a 1) := by
  rw [worldsheetPartial]

-- Unfolds `inducedMetric`.
lemma inducedMetric_apply (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (σ : Fin 2 → ℝ) (a b : Fin 2) :
    inducedMetric X σ a b =
      worldsheetPartial X a σ ⬝ᵥ (lorentzSignature d *ᵥ worldsheetPartial X b σ) := by
  rw [inducedMetric, Matrix.of_apply]

-- Unfolds `metricContraction`.
lemma metricContraction_def (h γ : Matrix (Fin 2) (Fin 2) ℝ) :
    metricContraction h γ = ∑ a, ∑ b, h⁻¹ a b * γ a b := by
  rw [metricContraction]

-- Unfolds `IsTimelikeImmersionOn`.
lemma isTimelikeImmersionOn_iff (U : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) :
    IsTimelikeImmersionOn U X ↔ ContDiffOn ℝ ∞ X U ∧ ∀ σ ∈ U, (inducedMetric X σ).det < 0 :=
  Iff.rfl

-- Unfolds `IsLorentzianMetricOn`.
lemma isLorentzianMetricOn_iff (U : Set (Fin 2 → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsLorentzianMetricOn U h ↔ (∀ a b, ContDiffOn ℝ ∞ (fun σ => h σ a b) U) ∧
      ∀ σ ∈ U, (h σ).IsSymm ∧ (h σ).det < 0 :=
  Iff.rfl

-- Unfolds `stressTensor`.
lemma stressTensor_def (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    stressTensor X h σ =
      inducedMetric X σ - ((1 / 2) * metricContraction (h σ) (inducedMetric X σ)) • h σ := by
  rw [stressTensor]

-- Unfolds `waveOperator`.
lemma waveOperator_def (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    waveOperator X g σ = ∑ a, worldsheetPartial
      (fun σ' => √(-(g σ').det) • ∑ b, (g σ')⁻¹ a b • worldsheetPartial X b σ') a σ := by
  rw [waveOperator]

-- Unfolds `pullbackMetric`.
lemma pullbackMetric_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    pullbackMetric f h σ = (jacobianMatrix f σ)ᵀ * h (f σ) * jacobianMatrix f σ := by
  rw [pullbackMetric]

-- Unfolds `nambuGotoDensity`.
lemma nambuGotoDensity_def (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (σ : Fin 2 → ℝ) :
    nambuGotoDensity T X σ = -T * √(-(inducedMetric X σ).det) := by
  rw [nambuGotoDensity]

-- Unfolds `polyakovDensity`.
lemma polyakovDensity_def (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    polyakovDensity T X h σ =
      -(T / 2) * √(-(h σ).det) * metricContraction (h σ) (inducedMetric X σ) := by
  rw [polyakovDensity]

-- Unfolds `nambuGotoAction`.
lemma nambuGotoAction_def (T : ℝ) (K : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) :
    nambuGotoAction T K X = ∫ σ in K, nambuGotoDensity T X σ := by
  rw [nambuGotoAction]

-- Unfolds `polyakovAction`.
lemma polyakovAction_def (T : ℝ) (K : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    polyakovAction T K X h = ∫ σ in K, polyakovDensity T X h σ := by
  rw [polyakovAction]

-- Unfolds `IsNambuGotoCriticalOn`.
lemma isNambuGotoCriticalOn_iff (T : ℝ) (U : Set (Fin 2 → ℝ))
    (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) :
    IsNambuGotoCriticalOn T U X ↔ ∀ K : Set (Fin 2 → ℝ), IsCompact K → K ⊆ U →
      ∀ δX : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ), ContDiff ℝ ∞ δX → tsupport δX ⊆ interior K →
        HasDerivAt (fun ε : ℝ => nambuGotoAction T K (X + ε • δX)) 0 0 :=
  Iff.rfl

-- Unfolds `IsPolyakovCriticalOn`.
lemma isPolyakovCriticalOn_iff (T : ℝ) (U : Set (Fin 2 → ℝ))
    (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsPolyakovCriticalOn T U X h ↔ ∀ K : Set (Fin 2 → ℝ), IsCompact K → K ⊆ U →
      ∀ (δX : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (δh : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
        ContDiff ℝ ∞ δX → (∀ a b, ContDiff ℝ ∞ fun σ => δh σ a b) →
        tsupport δX ⊆ interior K → tsupport δh ⊆ interior K → (∀ σ, (δh σ).IsSymm) →
        HasDerivAt (fun ε : ℝ => polyakovAction T K (X + ε • δX) (h + ε • δh)) 0 0 :=
  Iff.rfl

/-! ## B. Algebra of $2 \times 2$ metrics -/

/-- **The induced metric is symmetric.** For every map $X$ and every $\sigma$, the induced metric
$\gamma(\sigma)$ of $X$ is a symmetric matrix.

Source: derived here. -/
lemma inducedMetric_isSymm (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (σ : Fin 2 → ℝ) :
    (inducedMetric X σ).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, inducedMetric_apply, inducedMetric_apply, Matrix.dotProduct_mulVec,
    dotProduct_comm, ← Matrix.mulVec_transpose,
    show (lorentzSignature d)ᵀ = lorentzSignature d by simp [lorentzSignature]]

/-- **The induced metric from the Jacobian matrix.** If $X$ is differentiable at $\sigma$, then
$\gamma(\sigma) = J^{\mathsf T}\eta J$, with $J$ the Jacobian matrix of $X$ at $\sigma$ and
$\eta = \mathrm{diag}(-1, 1, \dots, 1)$.

Source: derived here. -/
lemma inducedMetric_eq_jacobianMatrix {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} {σ : Fin 2 → ℝ}
    (hX : DifferentiableAt ℝ X σ) :
    inducedMetric X σ = (jacobianMatrix X σ)ᵀ * lorentzSignature d * jacobianMatrix X σ := by
  have hcol : ∀ c, worldsheetPartial X c σ = fun μ => jacobianMatrix X σ μ c := fun c => by
    funext μ
    rw [worldsheetPartial, MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt X σ hX]
  ext a b
  rw [inducedMetric_apply, hcol, hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- Scaling a $2 \times 2$ matrix by $c \ne 0$ scales its inverse by $c^{-1}$. -/
private lemma inv_smul_of_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hA' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at hA
      simp [hA]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hA',
      smul_zero]

/-- The square-root factor of a scaled $2 \times 2$ matrix. -/
private lemma sqrt_neg_det_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    √(-(c • A).det) = |c| * √(-A.det) := by
  rw [Matrix.det_smul, Fintype.card_fin, ← mul_neg, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- The square-root factor of a conjugated $2 \times 2$ matrix. -/
private lemma sqrt_neg_det_congr (J A : Matrix (Fin 2) (Fin 2) ℝ) :
    √(-(Jᵀ * A * J).det) = |J.det| * √(-A.det) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show -(J.det * A.det * J.det) = J.det ^ 2 * (-A.det) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Contraction with the inverse of a scaled metric. -/
private lemma metricContraction_smul_left (A γ : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ}
    (hc : c ≠ 0) : metricContraction (c • A) γ = c⁻¹ * metricContraction A γ := by
  simp only [metricContraction, inv_smul_of_ne_zero A hc, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- Contraction is linear in its second argument. -/
private lemma metricContraction_sub_smul (h A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    metricContraction h (A - c • B) = metricContraction h A - c * metricContraction h B := by
  simp only [metricContraction, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Contraction with a singular matrix is $0$. -/
private lemma metricContraction_of_det_eq_zero {h : Matrix (Fin 2) (Fin 2) ℝ} (hd : h.det = 0)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) : metricContraction h γ = 0 := by
  rw [metricContraction, Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hd])]
  simp

/-- Contraction as a trace. -/
private lemma metricContraction_eq_trace (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    metricContraction A B = Matrix.trace (A⁻¹ * Bᵀ) := by
  rw [metricContraction, ← Matrix.sum_hadamard_eq]
  rfl

/-- Contraction is unchanged when both matrices are conjugated by an invertible $J$. -/
private lemma metricContraction_congr {J A B : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0) :
    metricContraction (Jᵀ * A * J) (Jᵀ * B * J) = metricContraction A B := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hut : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have e1 : (Jᵀ * A * J)⁻¹ = J⁻¹ * A⁻¹ * Jᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have e2 : (Jᵀ * B * J)ᵀ = Jᵀ * Bᵀ * J := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hT : Jᵀ⁻¹ * Jᵀ = 1 := Matrix.nonsing_inv_mul _ hut
  have e3 : J⁻¹ * A⁻¹ * Jᵀ⁻¹ * (Jᵀ * Bᵀ * J) = J⁻¹ * (A⁻¹ * Bᵀ) * J := by
    calc J⁻¹ * A⁻¹ * Jᵀ⁻¹ * (Jᵀ * Bᵀ * J) = J⁻¹ * A⁻¹ * (Jᵀ⁻¹ * Jᵀ) * Bᵀ * J := by
          simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (A⁻¹ * Bᵀ) * J := by
          rw [hT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [metricContraction_eq_trace, metricContraction_eq_trace, e1, e2, e3, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

/-- **Contraction of a metric with itself.** For a symmetric $2 \times 2$ matrix $h$ with
$\det h \ne 0$, $h^{ab}h_{ab} = 2$.

Source: derived here. -/
lemma metricContraction_self {h : Matrix (Fin 2) (Fin 2) ℝ} (hs : h.IsSymm) (hd : h.det ≠ 0) :
    metricContraction h h = 2 := by
  have h1 : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.mpr hd)
  have key : ∀ a, ∑ b, h⁻¹ a b * h a b = (h⁻¹ * h) a a := fun a => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Matrix.transpose_apply h b a, hs.eq]
  simp only [metricContraction, key, h1, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## C. Symmetries -/

/-! ### C.1. Weyl invariance -/

/-- **Weyl invariance of the Polyakov density.** For every $\omega$, replacing the worldsheet metric
$h$ by $e^{2\omega}h$ does not change the Polyakov density.

Source: [D. Tong, *Lectures on String Theory* (§1.3.1, the Weyl invariance (1.26))][tong2012string];
the proof is derived here. -/
lemma polyakovDensity_weyl (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (w : (Fin 2 → ℝ) → ℝ) :
    polyakovDensity T X (fun σ => Real.exp (2 * w σ) • h σ) = polyakovDensity T X h := by
  funext σ
  have hc : 0 < Real.exp (2 * w σ) := Real.exp_pos _
  rw [polyakovDensity, polyakovDensity, sqrt_neg_det_smul, abs_of_pos hc,
    metricContraction_smul_left _ _ hc.ne']
  field_simp

/-- **Weyl invariance of the Polyakov action.** For every set $K$ and every $\omega$,
$S_{\mathrm P}[X, e^{2\omega}h] = S_{\mathrm P}[X, h]$ over $K$.

Source: [D. Tong, *Lectures on String Theory* (§1.3.1, the Weyl invariance (1.26))][tong2012string];
the proof is derived here. -/
theorem polyakovAction_weyl (T : ℝ) (K : Set (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (w : (Fin 2 → ℝ) → ℝ) :
    polyakovAction T K X (fun σ => Real.exp (2 * w σ) • h σ) = polyakovAction T K X h := by
  rw [polyakovAction, polyakovAction, polyakovDensity_weyl]

/-! ### C.2. Poincaré invariance -/

/-- The derivative of a Poincaré transformation of $X$. -/
private lemma worldsheetPartial_poincare (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (c : Fin (d + 1) → ℝ) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} {σ : Fin 2 → ℝ}
    (hX : DifferentiableAt ℝ X σ) (a : Fin 2) :
    worldsheetPartial (fun σ => Λ *ᵥ X σ + c) a σ = Λ *ᵥ worldsheetPartial X a σ := by
  let L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin Λ)
  have hL : ∀ v, L v = Λ *ᵥ v := fun v => rfl
  have hd : HasFDerivAt (fun σ => Λ *ᵥ X σ + c) (L.comp (fderiv ℝ X σ)) σ := by
    have := (L.hasFDerivAt.comp σ hX.hasFDerivAt).add_const c
    simpa only [Function.comp_def, hL] using this
  rw [worldsheetPartial, worldsheetPartial, hd.fderiv, ContinuousLinearMap.comp_apply, hL]

-- The hypothesis on `Λ` is the matrix form of `MathlibExt.Hyperbolic.isLorentzMap_matrixToLin_iff`.
/-- **Poincaré invariance of the induced metric.** Let $\eta = \mathrm{diag}(-1, 1, \dots, 1)$ and
$\Lambda^{\mathsf T}\eta\Lambda = \eta$. If $X$ is differentiable at $\sigma$, then
$X \mapsto \Lambda X + c$ does not change the induced metric at $\sigma$.

Source: [D. Tong, *Lectures on String Theory* (§1.1, (1.6); §1.3.1, Poincaré
invariance)][tong2012string]; the proof is derived here. -/
lemma inducedMetric_poincare {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : Λᵀ * lorentzSignature d * Λ = lorentzSignature d) (c : Fin (d + 1) → ℝ)
    {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} {σ : Fin 2 → ℝ} (hX : DifferentiableAt ℝ X σ) :
    inducedMetric (fun σ => Λ *ᵥ X σ + c) σ = inducedMetric X σ := by
  ext a b
  rw [inducedMetric_apply, inducedMetric_apply, worldsheetPartial_poincare Λ c hX,
    worldsheetPartial_poincare Λ c hX, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΛ]

/-- **Poincaré invariance of the Nambu–Goto action.** Let $\eta = \mathrm{diag}(-1, 1, \dots, 1)$
and $\Lambda^{\mathsf T}\eta\Lambda = \eta$. If $K$ is measurable and $X$ is differentiable at
every point of $K$, then $S_{\mathrm{NG}}[\Lambda X + c] = S_{\mathrm{NG}}[X]$ over $K$.

Source: [D. Tong, *Lectures on String Theory* (§1.1, (1.6); §1.2.1, Poincaré
invariance)][tong2012string]; the proof is derived here. -/
theorem nambuGotoAction_poincare (T : ℝ) {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : Λᵀ * lorentzSignature d * Λ = lorentzSignature d) (c : Fin (d + 1) → ℝ)
    {K : Set (Fin 2 → ℝ)} (hK : MeasurableSet K) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)}
    (hX : ∀ σ ∈ K, DifferentiableAt ℝ X σ) :
    nambuGotoAction T K (fun σ => Λ *ᵥ X σ + c) = nambuGotoAction T K X := by
  rw [nambuGotoAction, nambuGotoAction]
  refine setIntegral_congr_fun hK fun σ hσ => ?_
  rw [nambuGotoDensity, nambuGotoDensity, inducedMetric_poincare hΛ c (hX σ hσ)]

/-- **Poincaré invariance of the Polyakov action.** Let $\eta = \mathrm{diag}(-1, 1, \dots, 1)$
and $\Lambda^{\mathsf T}\eta\Lambda = \eta$. If $K$ is measurable and $X$ is differentiable at
every point of $K$, then $S_{\mathrm P}[\Lambda X + c, h] = S_{\mathrm P}[X, h]$ over $K$ for
every worldsheet metric $h$.

Source: [D. Tong, *Lectures on String Theory* (§1.1, (1.6); §1.3.1, Poincaré
invariance)][tong2012string]; the proof is derived here. -/
theorem polyakovAction_poincare (T : ℝ) {Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : Λᵀ * lorentzSignature d * Λ = lorentzSignature d) (c : Fin (d + 1) → ℝ)
    {K : Set (Fin 2 → ℝ)} (hK : MeasurableSet K) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)}
    (hX : ∀ σ ∈ K, DifferentiableAt ℝ X σ) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    polyakovAction T K (fun σ => Λ *ᵥ X σ + c) h = polyakovAction T K X h := by
  rw [polyakovAction, polyakovAction]
  refine setIntegral_congr_fun hK fun σ hσ => ?_
  rw [polyakovDensity, polyakovDensity, inducedMetric_poincare hΛ c (hX σ hσ)]

/-! ### C.3. Changes of coordinates -/

/-- **The induced metric under a change of coordinates.** Let $f$ be a map between worldsheet
coordinates, differentiable at $\sigma$ with Jacobian matrix $J$ there, and let $X$ be
differentiable at $f(\sigma)$ with induced metric $\gamma$. Then the induced metric of $X \circ f$
at $\sigma$ is $J^{\mathsf T}\,\gamma(f(\sigma))\,J$.

Source: derived here. -/
lemma inducedMetric_comp {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)}
    {σ : Fin 2 → ℝ} (hX : DifferentiableAt ℝ X (f σ)) (hf : DifferentiableAt ℝ f σ) :
    inducedMetric (X ∘ f) σ =
      (jacobianMatrix f σ)ᵀ * inducedMetric X (f σ) * jacobianMatrix f σ := by
  rw [inducedMetric_eq_jacobianMatrix (hX.comp σ hf), inducedMetric_eq_jacobianMatrix hX,
    MetaMathlibExt.jacobianMatrix_comp f X σ hf hX, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **The Polyakov density under a change of coordinates.** Let $f$ be a map between worldsheet
coordinates, differentiable at $\sigma$ with Jacobian matrix $J$ there, and let $X$ be
differentiable at $f(\sigma)$. Then, for every field $h$ of $2 \times 2$ matrices, the Polyakov
density of $(X \circ f, f^*h)$ at $\sigma$, with $f^*h$ the pullback of $h$, is $|\det J|$ times
that of $(X, h)$ at $f(\sigma)$.

Source: derived here. -/
lemma polyakovDensity_comp (T : ℝ) {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    {σ : Fin 2 → ℝ} (hX : DifferentiableAt ℝ X (f σ)) (hf : DifferentiableAt ℝ f σ) :
    polyakovDensity T (X ∘ f) (pullbackMetric f h) σ =
      |(jacobianMatrix f σ).det| * polyakovDensity T X h (f σ) := by
  rw [polyakovDensity, polyakovDensity, pullbackMetric, inducedMetric_comp hX hf,
    sqrt_neg_det_congr]
  by_cases hJ : (jacobianMatrix f σ).det = 0
  · simp [hJ]
  rw [metricContraction_congr hJ]
  ring

/-- **The Nambu–Goto density under a change of coordinates.** Let $f$ be a map between worldsheet
coordinates, differentiable at $\sigma$ with Jacobian matrix $J$ there, and let $X$ be
differentiable at $f(\sigma)$. Then the Nambu–Goto density of $X \circ f$ at $\sigma$ is
$|\det J|$ times that of $X$ at $f(\sigma)$.

Source: derived here. -/
lemma nambuGotoDensity_comp (T : ℝ) {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} {σ : Fin 2 → ℝ} (hX : DifferentiableAt ℝ X (f σ))
    (hf : DifferentiableAt ℝ f σ) :
    nambuGotoDensity T (X ∘ f) σ = |(jacobianMatrix f σ).det| * nambuGotoDensity T X (f σ) := by
  rw [nambuGotoDensity, nambuGotoDensity, inducedMetric_comp hX hf, sqrt_neg_det_congr]
  ring

/-- The determinant of a derivative is that of its Jacobian matrix. -/
private lemma det_fderiv_eq {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {σ : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f σ) : (fderiv ℝ f σ).det = (jacobianMatrix f σ).det := by
  rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv f σ hf, LinearMap.det_toMatrix']

/-- **Diffeomorphism invariance of the Polyakov action.** Let $s$ be a measurable set of worldsheet
coordinates, $f$ a map between worldsheet coordinates that is injective on $s$ and differentiable
at every point of $s$, and $X$ differentiable at every point of $f(s)$. Then
$S_{\mathrm P}[X \circ f, f^*h]$ over $s$, with $f^*h$ the pullback of $h$, equals
$S_{\mathrm P}[X, h]$ over $f(s)$, for every field $h$ of $2 \times 2$ matrices.

Source: [D. Tong, *Lectures on String Theory* (§1.3.1, reparameterization
invariance)][tong2012string]; the proof is derived here. -/
theorem polyakovAction_comp (T : ℝ) {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s)
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hf : ∀ σ ∈ s, DifferentiableAt ℝ f σ) (hinj : InjOn f s)
    {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : ∀ σ ∈ s, DifferentiableAt ℝ X (f σ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    polyakovAction T s (X ∘ f) (pullbackMetric f h) = polyakovAction T (f '' s) X h := by
  -- The change of variables is `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
  rw [polyakovAction, polyakovAction, integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun σ hσ => (hf σ hσ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun σ hσ => ?_
  rw [polyakovDensity_comp T h (hX σ hσ) (hf σ hσ), det_fderiv_eq (hf σ hσ), smul_eq_mul]

/-- **Diffeomorphism invariance of the Nambu–Goto action.** Let $s$ be a measurable set of
worldsheet coordinates, $f$ a map between worldsheet coordinates that is injective on $s$ and
differentiable at every point of $s$, and $X$ differentiable at every point of $f(s)$. Then
$S_{\mathrm{NG}}[X \circ f]$ over $s$ equals $S_{\mathrm{NG}}[X]$ over $f(s)$.

Source: [D. Tong, *Lectures on String Theory* (§1.2.1, reparameterization
invariance)][tong2012string]; the proof is derived here. -/
theorem nambuGotoAction_comp (T : ℝ) {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s)
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hf : ∀ σ ∈ s, DifferentiableAt ℝ f σ) (hinj : InjOn f s)
    {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : ∀ σ ∈ s, DifferentiableAt ℝ X (f σ)) :
    nambuGotoAction T s (X ∘ f) = nambuGotoAction T (f '' s) X := by
  -- The change of variables is `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
  rw [nambuGotoAction, nambuGotoAction, integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun σ hσ => (hf σ hσ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun σ hσ => ?_
  rw [nambuGotoDensity_comp T (hX σ hσ) (hf σ hσ), det_fderiv_eq (hf σ hσ), smul_eq_mul]

/-! ## D. The metric equation -/

/-- **The stress tensor is traceless.** For the induced metric $\gamma$ of $X$ and a worldsheet
metric $h$ with $h(\sigma)$ symmetric, the stress tensor
$T_{ab} = \gamma_{ab} - \frac12 h_{ab}h^{cd}\gamma_{cd}$ has $h^{ab}T_{ab} = 0$ at $\sigma$, where
$h^{ab} = 0$ if $h(\sigma)$ is singular.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (item 2); the proof is
derived here. -/
theorem metricContraction_stressTensor (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : Fin 2 → ℝ} (hs : (h σ).IsSymm) :
    metricContraction (h σ) (stressTensor X h σ) = 0 := by
  by_cases hd : (h σ).det = 0
  · exact metricContraction_of_det_eq_zero hd _
  rw [stressTensor, metricContraction_sub_smul, metricContraction_self hs hd]
  ring

/-- **The metric equation.** For the induced metric $\gamma$ of $X$ and every worldsheet metric $h$,
the stress tensor $T_{ab} = \gamma_{ab} - \frac12 h_{ab}h^{cd}\gamma_{cd}$ vanishes at $\sigma$
exactly when $\gamma(\sigma) = \lambda\,h(\sigma)$ with
$\lambda = \frac12 h^{cd}(\sigma)\gamma_{cd}(\sigma)$ (where $h^{cd} = 0$ if $h(\sigma)$ is
singular).

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (item 2); the proof is
derived here. -/
lemma stressTensor_eq_zero_iff (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    stressTensor X h σ = 0 ↔
      inducedMetric X σ = ((1 / 2) * metricContraction (h σ) (inducedMetric X σ)) • h σ := by
  rw [stressTensor, sub_eq_zero]

/-- **The metric equation as conformality.** For the induced metric $\gamma$ of $X$ and a
worldsheet metric $h$ with $h(\sigma)$ symmetric and $\det h(\sigma) \ne 0$, the stress tensor
$T_{ab} = \gamma_{ab} - \frac12 h_{ab}h^{cd}\gamma_{cd}$ vanishes at $\sigma$ exactly when
$\gamma(\sigma) = \lambda\,h(\sigma)$ for some real $\lambda$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.24)–(1.25))][tong2012string]; the proof
is derived here. -/
theorem stressTensor_eq_zero_iff_exists (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : Fin 2 → ℝ} (hs : (h σ).IsSymm)
    (hd : (h σ).det ≠ 0) :
    stressTensor X h σ = 0 ↔ ∃ l : ℝ, inducedMetric X σ = l • h σ := by
  constructor
  · intro hT
    exact ⟨_, (stressTensor_eq_zero_iff X h σ).mp hT⟩
  · rintro ⟨l, hl⟩
    have hc : metricContraction (h σ) (inducedMetric X σ) = 2 * l := by
      rw [hl]
      simp only [metricContraction, Matrix.smul_apply, smul_eq_mul]
      have := metricContraction_self hs hd
      rw [metricContraction] at this
      simp only [mul_left_comm _ l, ← Finset.mul_sum, this]
      ring
    rw [stressTensor, hc, hl]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring

/-! ## E. The actions on a conformal multiple of the induced metric -/

/-- **The Polyakov density on a conformal multiple of the induced metric.** If $\mu(\sigma) \ne 0$,
then the Polyakov density of $(X, \mu\gamma)$ at $\sigma$ is $\operatorname{sgn}(\mu(\sigma))$ times
the Nambu–Goto density of $X$ at $\sigma$, where $\gamma$ is the induced metric of $X$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, after (1.25), for $\mu > 0$)][tong2012string];
the sign for $\mu < 0$ is from the ATLAS roadmap page *Nambu–Goto and Polyakov string actions*
(item 4); the proof is derived here. -/
lemma polyakovDensity_conformal (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {μ : (Fin 2 → ℝ) → ℝ} {σ : Fin 2 → ℝ} (hμ : μ σ ≠ 0) :
    polyakovDensity T X (fun σ => μ σ • inducedMetric X σ) σ =
      Real.sign (μ σ) * nambuGotoDensity T X σ := by
  rw [polyakovDensity, nambuGotoDensity, sqrt_neg_det_smul,
    metricContraction_smul_left _ _ hμ]
  by_cases hγ : (inducedMetric X σ).det = 0
  · simp [hγ]
  rw [metricContraction_self (inducedMetric_isSymm X σ) hγ]
  rcases hμ.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
    field_simp
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos]
    field_simp

/-- A continuous function without zeros on a preconnected set has a constant sign there. -/
private lemma sign_eq_of_isPreconnected {U : Set (Fin 2 → ℝ)} (hU : IsPreconnected U)
    {μ : (Fin 2 → ℝ) → ℝ} (hμ : ContinuousOn μ U) (hμ0 : ∀ σ ∈ U, μ σ ≠ 0) {σ σ₀ : Fin 2 → ℝ}
    (hσ : σ ∈ U) (hσ₀ : σ₀ ∈ U) : Real.sign (μ σ) = Real.sign (μ σ₀) := by
  have h := hU.sign_eq_of_continuousOn hμ hμ0 hσ hσ₀
  rcases (hμ0 σ hσ).lt_or_gt with h1 | h1 <;> rcases (hμ0 σ₀ hσ₀).lt_or_gt with h2 | h2 <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos, sign_neg, sign_pos]

/-- **The Polyakov action on a conformal multiple of the induced metric.** Let $U$ be
preconnected, $\mu$ continuous on $U$ with no zero in $U$, and $K \subseteq U$ measurable. Then,
for every $\sigma_0 \in U$, $S_{\mathrm P}[X, \mu\gamma] =
\operatorname{sgn}(\mu(\sigma_0))\,S_{\mathrm{NG}}[X]$ over $K$, where $\gamma$ is the induced
metric of $X$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, after (1.25), for $\mu > 0$)][tong2012string];
the sign for $\mu < 0$ is from the ATLAS roadmap page *Nambu–Goto and Polyakov string actions*
(item 4); the proof is derived here. -/
theorem polyakovAction_conformal (T : ℝ) {U K : Set (Fin 2 → ℝ)} (hU : IsPreconnected U)
    (hKU : K ⊆ U) (hK : MeasurableSet K) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {μ : (Fin 2 → ℝ) → ℝ} (hμ : ContinuousOn μ U) (hμ0 : ∀ σ ∈ U, μ σ ≠ 0) {σ₀ : Fin 2 → ℝ}
    (hσ₀ : σ₀ ∈ U) :
    polyakovAction T K X (fun σ => μ σ • inducedMetric X σ) =
      Real.sign (μ σ₀) * nambuGotoAction T K X := by
  rw [polyakovAction, nambuGotoAction, ← integral_const_mul]
  refine setIntegral_congr_fun hK fun σ hσ => ?_
  rw [polyakovDensity_conformal T X (hμ0 σ (hKU hσ)),
    sign_eq_of_isPreconnected hU hμ hμ0 (hKU hσ) hσ₀]

/-- **The Polyakov and Nambu–Goto actions agree for a positive conformal factor.** Let $K$ be
measurable and $\mu > 0$ at every point of $K$. Then $S_{\mathrm P}[X, \mu\gamma] =
S_{\mathrm{NG}}[X]$ over $K$, where $\gamma$ is the induced metric of $X$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, after (1.25))][tong2012string]; the proof is
derived here. -/
theorem polyakovAction_conformal_of_pos (T : ℝ) {K : Set (Fin 2 → ℝ)} (hK : MeasurableSet K)
    (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) {μ : (Fin 2 → ℝ) → ℝ} (hμ : ∀ σ ∈ K, 0 < μ σ) :
    polyakovAction T K X (fun σ => μ σ • inducedMetric X σ) = nambuGotoAction T K X := by
  rw [polyakovAction, nambuGotoAction]
  refine setIntegral_congr_fun hK fun σ hσ => ?_
  rw [polyakovDensity_conformal T X (hμ σ hσ).ne', Real.sign_of_pos (hμ σ hσ), one_mul]

/-! ## F. Conformal gauge -/

/-- **The metric equation in conformal gauge.** Let $\gamma$ be the induced metric of $X$, with
$\eta = \mathrm{diag}(-1, 1, \dots, 1)$ the Minkowski metric, and let
$h(\sigma) = e^{2\omega}\,\mathrm{diag}(-1, 1)$ for a real number $\omega$. Then the stress tensor
$T_{ab} = \gamma_{ab} - \frac12 h_{ab}h^{cd}\gamma_{cd}$ vanishes at $\sigma$ exactly when
$\gamma_{01}(\sigma) = 0$ and $\gamma_{00}(\sigma) + \gamma_{11}(\sigma) = 0$, that is,
$\eta_{\mu\nu}\partial_0X^\mu\partial_1X^\nu = 0$ and
$\eta_{\mu\nu}(\partial_0X^\mu\partial_0X^\nu + \partial_1X^\mu\partial_1X^\nu) = 0$.

Source: [D. Tong, *Lectures on String Theory* (§1.3.2, (1.27)–(1.28) and
(1.32)–(1.33))][tong2012string]; the proof is derived here. -/
theorem stressTensor_eq_zero_iff_of_conformalGauge (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : Fin 2 → ℝ} {w : ℝ}
    (hh : h σ = Real.exp (2 * w) • lorentzSignature 1) :
    stressTensor X h σ = 0 ↔
      inducedMetric X σ 0 1 = 0 ∧ inducedMetric X σ 0 0 + inducedMetric X σ 1 1 = 0 := by
  have he : 0 < Real.exp (2 * w) := Real.exp_pos _
  have hs : (h σ).IsSymm := by
    rw [hh]
    exact (show (lorentzSignature 1).IsSymm by simp [Matrix.IsSymm, lorentzSignature]).smul _
  have hd : (h σ).det ≠ 0 := by
    rw [hh, Matrix.det_smul]
    simp [lorentzSignature, Matrix.det_diagonal, Fin.prod_univ_succ]
  rw [stressTensor_eq_zero_iff_exists X hs hd, hh]
  have h10 : inducedMetric X σ 1 0 = inducedMetric X σ 0 1 := by
    rw [← Matrix.transpose_apply (inducedMetric X σ) 0 1, (inducedMetric_isSymm X σ).eq]
  constructor
  · rintro ⟨l, hl⟩
    have e00 := congrFun (congrFun hl 0) 0
    have e01 := congrFun (congrFun hl 0) 1
    have e11 := congrFun (congrFun hl 1) 1
    simp only [Matrix.smul_apply, smul_eq_mul] at e00 e01 e11
    simp only [lorentzSignature, Fin.isValue, Matrix.diagonal_apply_eq, Fin.cons_zero,
      Matrix.diagonal_apply_ne _ (zero_ne_one : (0 : Fin 2) ≠ 1), Fin.cons_one, mul_zero,
      mul_neg, mul_one] at e00 e01 e11
    exact ⟨e01, by rw [e00, e11]; ring⟩
  · rintro ⟨h01, h0011⟩
    refine ⟨inducedMetric X σ 1 1 / Real.exp (2 * w), ?_⟩
    ext a b
    fin_cases a <;> fin_cases b
    · simp [lorentzSignature, he.ne']
      linarith
    · simp [lorentzSignature, h01]
    · simp [lorentzSignature, h10, h01]
    · simp [lorentzSignature, he.ne']

/-- **The wave operator in conformal gauge.** If $U$ is open, $\sigma \in U$ and
$h = e^{2\omega}\,\mathrm{diag}(-1, 1)$ on $U$, then the wave operator of $h$ at $\sigma$ is
$\partial_1^2X(\sigma) - \partial_0^2X(\sigma)$, with $\partial_a^2X = \partial_a(\partial_aX)$.

Source: [D. Tong, *Lectures on String Theory* (§1.3.2, (1.27)–(1.28) and
(1.30)–(1.31))][tong2012string]; the proof is derived here. -/
theorem waveOperator_of_conformalGauge (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ))
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {w : (Fin 2 → ℝ) → ℝ} (hh : ∀ σ ∈ U, h σ = Real.exp (2 * w σ) • lorentzSignature 1)
    {σ : Fin 2 → ℝ} (hσ : σ ∈ U) :
    waveOperator X h σ = worldsheetPartial (worldsheetPartial X 1) 1 σ -
      worldsheetPartial (worldsheetPartial X 0) 0 σ := by
  have hinv : (lorentzSignature 1)⁻¹ = lorentzSignature 1 := by
    refine Matrix.inv_eq_left_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lorentzSignature, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (lorentzSignature 1).det = -1 := by
    simp [lorentzSignature, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hcoef : ∀ σ' ∈ U, ∀ a : Fin 2,
      √(-(h σ').det) • ∑ b, (h σ')⁻¹ a b • worldsheetPartial X b σ' =
        lorentzSignature 1 a a • worldsheetPartial X a σ' := by
    intro σ' hσ' a
    have he : 0 < Real.exp (2 * w σ') := Real.exp_pos _
    rw [hh σ' hσ', sqrt_neg_det_smul, abs_of_pos he, hdet, inv_smul_of_ne_zero _ he.ne', hinv]
    fin_cases a <;> simp [lorentzSignature, Fin.sum_univ_two, smul_smul, he.ne']
  have hloc : ∀ a : Fin 2,
      (fun σ' => √(-(h σ').det) • ∑ b, (h σ')⁻¹ a b • worldsheetPartial X b σ') =ᶠ[nhds σ]
        fun σ' => lorentzSignature 1 a a • worldsheetPartial X a σ' := fun a =>
    Filter.eventually_of_mem (hU.mem_nhds hσ) fun σ' hσ' => hcoef σ' hσ' a
  have hpart : ∀ a : Fin 2, worldsheetPartial
      (fun σ' => √(-(h σ').det) • ∑ b, (h σ')⁻¹ a b • worldsheetPartial X b σ') a σ =
        lorentzSignature 1 a a • worldsheetPartial (worldsheetPartial X a) a σ := by
    intro a
    rw [worldsheetPartial, (hloc a).fderiv_eq, worldsheetPartial]
    have : (fun σ' => lorentzSignature 1 a a • worldsheetPartial X a σ') =
        lorentzSignature 1 a a • worldsheetPartial X a := rfl
    rw [this, fderiv_const_smul_field]
    rfl
  rw [waveOperator, Fin.sum_univ_two, hpart 0, hpart 1]
  simp [lorentzSignature, sub_eq_neg_add]

end PhyslibExt.StringTheory
