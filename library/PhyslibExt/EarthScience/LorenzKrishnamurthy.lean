/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# The conservative Lorenz–Krishnamurthy wave model

Five time-dependent amplitudes describe coupled slow and fast waves.

## i. Overview

In this truncation of shallow water on the $f$-plane, $u,v,w$ are slow Rossby-wave amplitudes
and $x,y$ are fast inertia-gravity variables. The rotational Froude number $b$ stays fixed and
of order one as the Rossby number $R$ decreases to zero. The limit concerns the parameter
$\varepsilon$, not the time derivatives. The equations use the original time variable.

## ii. Key results

- `EarthScience.LorenzKrishnamurthy.IsMotion` specifies the five derivatives.
- `EarthScience.LorenzKrishnamurthy.scale_pos_and_tendsto` describes the small-$R$ regime.
- `EarthScience.LorenzKrishnamurthy.isMotion_iff` recovers the scaled equations.

## iii. Table of contents

- A. Time evolution
- B. Positive scale and slow balance
- C. Scaled equations

## iv. References

The two articles by J. Vanneste are credited with their respective equations under `IsMotion`.
-/

@[expose] public section

open Filter Topology

namespace EarthScience.LorenzKrishnamurthy

/-! ## A. Time evolution -/

/-- A motion of the conservative Lorenz–Krishnamurthy model consists of five real functions of
real time with positive rotational Froude number $b$ and positive Rossby number $R$. Set
$\varepsilon=bR/\sqrt{1+b^2}$. At each time the slow Rossby amplitudes satisfy
$u'=-vw+\varepsilon bvy$, $v'=uw-\varepsilon buy$ and $w'=-uv$. The fast inertia-gravity
variables satisfy $\varepsilon x'=-y$ and $\varepsilon y'=x+buv$. The slow-balance regime
keeps $b$ fixed as $R$ approaches zero from above, not at $R=0$.

Source: J. Vanneste, [*Inertia-gravity-wave generation by balanced motion: revisiting the
Lorenz–Krishnamurthy model*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/lk2.pdf),
Journal of the Atmospheric Sciences 61 (2004), 224–234; June 2003 revision. Section 1, pp. 3–4,
(1.1); Section 2, pp. 6–7, (2.1) and the next two paragraphs (not read; unverified).

Source: J. Vanneste, [*Exponential smallness of inertia-gravity-wave generation at small Rossby
number*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/seattlejas.pdf), Journal of the
Atmospheric Sciences 65 (2008), 1622–1637; author PDF dated 2 April 2007, §3.2, pp. 17–18,
the paragraph introducing (3.12) and equation (3.12) (not read; unverified). -/
def IsMotion (b R : ℝ) (u v w x y : ℝ → ℝ) : Prop :=
  let ε := b * R / Real.sqrt (1 + b ^ 2)
  0 < b ∧ 0 < R ∧ ∀ t : ℝ,
    HasDerivAt u (-v t * w t + ε * b * v t * y t) t ∧
    HasDerivAt v (u t * w t - ε * b * u t * y t) t ∧
    HasDerivAt w (-u t * v t) t ∧
    HasDerivAt x (-y t / ε) t ∧
    HasDerivAt y ((x t + b * u t * v t) / ε) t

/-! ## B. Positive scale and slow balance -/

/-- For each fixed $b>0$, the scale $\varepsilon(R)=bR/\sqrt{1+b^2}$ is positive for $R>0$
and tends to zero as $R$ approaches zero from above. Both facts are derived here.

Source: J. Vanneste, [*Inertia-gravity-wave generation by balanced motion: revisiting the
Lorenz–Krishnamurthy model*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/lk2.pdf),
Journal of the Atmospheric Sciences 61 (2004), 224–234; June 2003 revision. Section 1, pp. 3–4,
(1.1); Section 2, pp. 6–7, (2.1) and the next two paragraphs (not read; unverified). -/
lemma scale_pos_and_tendsto {b : ℝ} (hb : 0 < b) :
    let ε := fun R : ℝ => b * R / Real.sqrt (1 + b ^ 2)
    (∀ R, 0 < R → 0 < ε R) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) := by
  intro ε
  constructor
  · intro R hR
    unfold ε
    positivity
  · have hc : Continuous ε := (continuous_const.mul continuous_id).div_const _
    simpa [ε] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-! ## C. Scaled equations -/

/-- For $\varepsilon=bR/\sqrt{1+b^2}$, a motion is equivalent to $b,R>0$ and differentiable
real amplitudes satisfying $u'=-vw+\varepsilon bvy$, $v'=uw-\varepsilon buy$, $w'=-uv$,
$\varepsilon x'=-y$ and $\varepsilon y'=x+buv$ at every real time. The equivalence with the
prescribed derivatives is derived here.

Source: J. Vanneste, [*Inertia-gravity-wave generation by balanced motion: revisiting the
Lorenz–Krishnamurthy model*](https://webhomes.maths.ed.ac.uk/~vanneste/papers/lk2.pdf),
Journal of the Atmospheric Sciences 61 (2004), 224–234; June 2003 revision. Section 2, pp. 6–7,
(2.1) and the next two paragraphs (not read; unverified). -/
lemma isMotion_iff (b R : ℝ) (u v w x y : ℝ → ℝ) :
    let ε := b * R / Real.sqrt (1 + b ^ 2)
    IsMotion b R u v w x y ↔ 0 < b ∧ 0 < R ∧ ∀ t : ℝ,
      DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧ DifferentiableAt ℝ w t ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      deriv u t = -v t * w t + ε * b * v t * y t ∧
      deriv v t = u t * w t - ε * b * u t * y t ∧ deriv w t = -u t * v t ∧
      ε * deriv x t = -y t ∧ ε * deriv y t = x t + b * u t * v t := by
  intro ε
  constructor
  · rintro ⟨hb, hR, h⟩
    have hε : ε ≠ 0 := ((scale_pos_and_tendsto hb).1 R hR).ne'
    refine ⟨hb, hR, fun t => ?_⟩
    obtain ⟨hu, hv, hw, hx, hy⟩ := h t
    exact ⟨hu.differentiableAt, hv.differentiableAt, hw.differentiableAt,
      hx.differentiableAt, hy.differentiableAt, hu.deriv, hv.deriv, hw.deriv,
      by rw [hx.deriv, mul_div_cancel₀ _ hε], by rw [hy.deriv, mul_div_cancel₀ _ hε]⟩
  · rintro ⟨hb, hR, h⟩
    have hε : ε ≠ 0 := ((scale_pos_and_tendsto hb).1 R hR).ne'
    refine ⟨hb, hR, fun t => ?_⟩
    obtain ⟨hu, hv, hw, hx, hy, du, dv, dw, dx, dy⟩ := h t
    rw [← du, ← dv, ← dw, ← dx, ← dy, mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε]
    exact ⟨hu.hasDerivAt, hv.hasDerivAt, hw.hasDerivAt, hx.hasDerivAt, hy.hasDerivAt⟩

end EarthScience.LorenzKrishnamurthy
