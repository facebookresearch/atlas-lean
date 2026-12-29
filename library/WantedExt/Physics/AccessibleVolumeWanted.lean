/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.DistanceModulus
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace WantedExt.Physics.AccessibleVolumeWanted

open Real

-- At the flux boundary the apparent magnitude is zero.
private theorem limiting_distance_modulus {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let d₀ := sqrt (L / (4 * π * F₀))
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (L / (4 * π * d ^ 2) / F₀)
    d₀ / 10 = (10 : ℝ) ^ (-m 10 / 5) := by
  intro d₀ m
  have hq : 0 < L / (4 * π * F₀) := by positivity
  have hd₀ : 0 < d₀ := sqrt_pos.mpr hq
  have hflux : L / (4 * π * d₀ ^ 2) = F₀ := by
    dsimp [d₀]
    rw [sq_sqrt hq.le]
    field_simp
  have hm : m d₀ = 0 := by
    simp [m, hflux, hF₀.ne']
  have h := (WantedExt.Physics.distance_modulus hL hF₀ d₀ hd₀).2.1
  change d₀ / 10 = (10 : ℝ) ^ ((m d₀ - m 10) / 5) at h
  simpa only [hm, zero_sub] using h

/-- **Accessible volume of a sharp flux-limited survey.** In transparent Euclidean space,
single stars have band luminosity $L > 0$ and uniform mean density $n_s > 0$; unresolved
equally luminous binary systems have luminosity $2L$ and uniform mean system density
$n_b \geq 0$. Both populations share a footprint of solid angle $\Omega > 0$ and the strict
flux threshold $F_0 > 0$, with no other distance cut. For $d > 0$ their fluxes are
$F_s(d) = L/(4\pi d^2)$ and $F_b(d) = 2L/(4\pi d^2) = 2F_s(d)$.

Put $d_0 = \sqrt{L/(4\pi F_0)}$ and $d_b = \sqrt{2}\,d_0$. Then $0 < d_0 < d_b$,
$F_s(d) > F_0$ exactly when $d < d_0$, and $F_b(d) > F_0$ exactly when $d < d_b$.
At the respective limiting distances the flux is $F_0$, so neither endpoint is admitted.
Define $V_s = \int_0^{d_0}\Omega r^2\,dr$, $V_b = \int_0^{d_b}\Omega r^2\,dr$,
$\mathbb E[N_s] = n_s V_s$ and $\mathbb E[N_b] = n_b V_b$, counting each binary system
as one source. Then $V_s = \Omega d_0^3/3$, $V_b = \Omega d_b^3/3$, $V_s < V_b$,
$0 < \mathbb E[N_s]$, $0 \leq \mathbb E[N_b]$, and
$\mathbb E[N_b]/\mathbb E[N_s] = (n_b/n_s)2^{3/2}$.

Source: L. G. Bouma, K. Masuda and J. N. Winn, *Biases in Planet Occurrence Caused by
Unresolved Binaries in Transit Surveys*, Astronomical Journal **155**, 244 (2018),
§3.1, Eqs. (3)–(5) and Fig. 1, https://doi.org/10.3847/1538-3881/aabfb8. -/
theorem_wanted accessible_volume {L F₀ n_s n_b Ω : ℝ}
    (hL : 0 < L) (hF₀ : 0 < F₀) (hn_s : 0 < n_s) (hn_b : 0 ≤ n_b) (hΩ : 0 < Ω) :
    let F_s : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let F_b : ℝ → ℝ := fun d => (2 * L) / (4 * π * d ^ 2)
    let d₀ : ℝ := sqrt (L / (4 * π * F₀))
    let d_b : ℝ := sqrt 2 * d₀
    let V_s : ℝ := ∫ r in (0 : ℝ)..d₀, Ω * r ^ 2
    let V_b : ℝ := ∫ r in (0 : ℝ)..d_b, Ω * r ^ 2
    let E_s : ℝ := n_s * V_s
    let E_b : ℝ := n_b * V_b
    0 < d₀ ∧ d₀ < d_b ∧
      (∀ d : ℝ, 0 < d →
        F_b d = 2 * F_s d ∧ (F₀ < F_s d ↔ d < d₀) ∧ (F₀ < F_b d ↔ d < d_b)) ∧
      F_s d₀ = F₀ ∧ F_b d_b = F₀ ∧
      V_s = Ω * d₀ ^ 3 / 3 ∧ V_b = Ω * d_b ^ 3 / 3 ∧ V_s < V_b ∧
      0 < E_s ∧ 0 ≤ E_b ∧ E_b / E_s = (n_b / n_s) * (2 : ℝ) ^ (3 / 2 : ℝ)

end WantedExt.Physics.AccessibleVolumeWanted
