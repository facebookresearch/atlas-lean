/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.UnderdampedStepResponse
public import PhyslibExt.Mechanics.OscillatorResponse

/-!
# Exponential envelope of an underdamped free displacement

For an underdamped mass–spring–damper, a displacement of the form
$e^{-pt}(A \cos(\omega_1 t) + B \sin(\omega_1 t))$ stays between the envelope curves
$\pm \sqrt{A^2 + B^2}\, e^{-pt}$ and tends to zero.

The statement uses main's oscillator `PhyslibExt.Mechanics.OscillatorResponse.massSpringDamper`
for the underdamped regime, its damping rate `PhyslibExt.Mechanics.OscillatorResponse.atlasDamping`
for $p$, and the damped angular frequency `ControlTheory.UnderdampedStep.frequency` for
$\omega_1$.
-/

open PhyslibExt.Mechanics.OscillatorResponse

namespace WantedExt.Physics

/-- **Exponential envelope of an underdamped free displacement.** Let $m$, $c$ and $k$ be the
mass, the damping coefficient and the stiffness of a mass–spring–damper, all positive, and let
the oscillator be underdamped: $c^2 < 4mk$. Put $p = c/(2m)$, $\omega_0 = \sqrt{k/m}$ and
$\omega_1 = \omega_0 \sqrt{1 - (p/\omega_0)^2}$, the damped angular frequency with
$\omega_0$ as natural angular frequency and $p/\omega_0$ as damping ratio; since $k/m > 0$, this
is $\omega_1 = \sqrt{k/m - p^2}$. For real constants $A$ and $B$, let

$$
x(t) = \bigl(A \cos(\omega_1 t) + B \sin(\omega_1 t)\bigr) e^{-pt} \qquad (t \in \mathbb{R})
$$

be the displacement, and let $C = \sqrt{A^2 + B^2}$. Then:

1. for some phase $\gamma \in \mathbb{R}$, $x(t) = C e^{-pt} \cos(\omega_1 t - \gamma)$ for
   every $t$;
2. $|x(t)| \le C e^{-pt}$ for every $t \ge 0$, so $x$ lies between the envelope curves
   $-C e^{-pt}$ and $C e^{-pt}$;
3. $\lim_{t \to \infty} x(t) = 0$;
4. for every phase $\gamma'$ and every $t \ge 0$,
   $|C e^{-pt} \cos(\omega_1 t - \gamma')| \le C e^{-pt}$: a change of the phase alone leaves
   the envelope curves unchanged;
5. if $x(t + T) = x(t)$ for some $T > 0$ and every $t$, then $x(t) = 0$ for every $t$: a nonzero
   displacement of this form is not periodic, and $\omega_1$ is only the angular frequency of
   the cosine factor.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§2.4.3,
underdamping, Figure 2.4 and the footnote on the angular pseudo-frequency, pp. 101–102; §2.4.2,
p. 98, for the phase form)][lebl2026diffyqs], stated there for the solutions of
$x'' + 2px' + \omega_0^2 x = 0$ in the regime $c^2 < 4km$. -/
public theorem_wanted underdamped_displacement_envelope {m c k : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hk : 0 < k) (hunder : (massSpringDamper m c k hm hc.le hk).IsUnderdamped) (A B : ℝ) :
    let p : ℝ := atlasDamping m c
    let ω₀ : ℝ := Real.sqrt (k / m)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let C : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * (A * Real.cos (ω₁ * t) + B * Real.sin (ω₁ * t))
    (∃ γ : ℝ, ∀ t : ℝ, x t = C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ)) ∧
    (∀ t : ℝ, 0 ≤ t → |x t| ≤ C * Real.exp (-(p * t))) ∧
    Filter.Tendsto x Filter.atTop (nhds 0) ∧
    (∀ γ' t : ℝ, 0 ≤ t →
      |C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ')| ≤ C * Real.exp (-(p * t))) ∧
    (∀ T : ℝ, 0 < T → (∀ t : ℝ, x (t + T) = x t) → ∀ t : ℝ, x t = 0)

/-! ### Examples -/

-- The hypotheses can be met: the oscillator with `m = c = k = 1` is underdamped.
example : (massSpringDamper 1 1 1 one_pos zero_le_one one_pos).IsUnderdamped := by
  change (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0
  norm_num

-- For `m = c = 1` the damping rate is `p = 1 / 2`.
example : atlasDamping 1 1 = 1 / 2 := by
  norm_num [atlasDamping]

-- The angular frequency of the statement is the page's `√(k / m - p ^ 2)`.
example {m c k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ControlTheory.UnderdampedStep.frequency (Real.sqrt (k / m))
        (atlasDamping m c / Real.sqrt (k / m)) =
      Real.sqrt (k / m - atlasDamping m c ^ 2) := by
  have hkm : 0 < k / m := div_pos hk hm
  unfold ControlTheory.UnderdampedStep.frequency
  rw [← Real.sqrt_mul hkm.le, div_pow, Real.sq_sqrt hkm.le, mul_sub, mul_one,
    mul_div_cancel₀ _ hkm.ne']

end WantedExt.Physics
