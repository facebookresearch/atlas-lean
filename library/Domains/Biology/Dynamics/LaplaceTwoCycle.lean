/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Spatial two-cycles with Laplace dispersal

The update relation, its two-cycles with prescribed limits, the associated vector field and
its reversing symmetry. The two phases of a scalar cycle give equilibria of the field.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LaplaceTwoCycle

open Filter MeasureTheory Topology

noncomputable section

/-- **Growth followed by Laplace dispersal.** For real profiles $N,M$, a real growth function
$F$ and a real parameter $σ$, the update from $N$ to $M$ requires that, at each real $x$,
$y\mapsto (σ/2)e^{-σ|x-y|}F(N(y))$ is Lebesgue integrable on the line with integral $M(x)$.
The dispersal model uses $σ>0$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§2, Theorem 2.1) (not read; unverified)][church2026spatial]. -/
def IsUpdate (F : ℝ → ℝ) (σ : ℝ) (N M : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    let g := fun y : ℝ => σ / 2 * Real.exp (-σ * |x - y|) * F (N y)
    Integrable g ∧ M x = ∫ y, g y

/-- **Spatial two-cycle.** For $F:\mathbb R\to\mathbb R$ and real $σ,a,b$, the real profiles
$N,M$ update to one another by Laplace dispersal. Their limits are $(a,b)$ at negative infinity
and $(b,a)$ at positive infinity. Ordering and scalar cycle conditions on $a,b$ are separate.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§2, Theorem 2.2) (not read; unverified)][church2026spatial]. -/
def IsSpatialCycle (F : ℝ → ℝ) (σ a b : ℝ) (N M : ℝ → ℝ) : Prop :=
  IsUpdate F σ M N ∧ IsUpdate F σ N M ∧
    Tendsto N atBot (𝓝 a) ∧ Tendsto N atTop (𝓝 b) ∧
    Tendsto M atBot (𝓝 b) ∧ Tendsto M atTop (𝓝 a)

/-- **Two-cycle vector field.** For a real function $F$ and real $σ$, the field in coordinates
$(N,u,M,v)$ is $(u,σ^2(N-F(M)),v,σ^2(M-F(N)))$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§2, Theorem 2.2) (not read; unverified)][church2026spatial]. -/
def field (F : ℝ → ℝ) (σ : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((x.1.2, σ ^ 2 * (x.1.1 - F x.2.1)), (x.2.2, σ ^ 2 * (x.2.1 - F x.1.1)))

/-- **Phase exchange with velocity reversal.** The real linear automorphism taking
$(N,u,M,v)$ to $(M,-v,N,-u)$. -/
def reversePhase : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let flip := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (flip.prodCongr flip)

/-- **Reversibility of the two-cycle field.** For every real function $F$ and real $σ$,
phase exchange with velocity reversal is involutive and anticommutes with the vector field. -/
theorem reversePhase_field (F : ℝ → ℝ) (σ : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    reversePhase (reversePhase x) = x ∧
      reversePhase (field F σ x) = -field F σ (reversePhase x) := by
  simp [reversePhase, field]

/-- **Equilibria from a scalar cycle.** If a real function $F$ exchanges real $a,b$, then for
any real $σ$ the two-cycle field vanishes at $(a,0,b,0)$ and $(b,0,a,0)$, and phase exchange
with velocity reversal sends the first point to the second. -/
theorem equilibria {F : ℝ → ℝ} (σ : ℝ) {a b : ℝ} (ha : F a = b) (hb : F b = a) :
    field F σ ((a, 0), (b, 0)) = 0 ∧ field F σ ((b, 0), (a, 0)) = 0 ∧
      reversePhase ((a, 0), (b, 0)) = ((b, 0), (a, 0)) := by
  simp [field, reversePhase, ha, hb, Prod.ext_iff]

end

end Domains.Biology.Dynamics.LaplaceTwoCycle
