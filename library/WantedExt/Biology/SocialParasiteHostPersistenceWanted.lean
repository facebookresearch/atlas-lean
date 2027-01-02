/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SocialParasiteHostPersistence

/-! # Persistence and one-species extinction in the social parasite model -/

@[expose] public section

namespace WantedExt.Biology.SocialParasiteHostPersistenceWanted

open Filter Set Topology

open Params

/-- **Persistence and one-species extinction in the obligate–facultative social parasite model**
(Kang and Fewell). For admissible parameters:

0. The trivial equilibrium is a saddle if `r₂ < d` and a source if `r₂ > d`. The host-only
   equilibrium is locally asymptotically stable if the invasion rate
   `e a K₁ / (1 + h a K₁) - d + r₂` is negative and a saddle if it is positive. If `r₂ > d`, the
   parasite-only equilibrium is locally asymptotically stable if `r₁ / a < K₂ (1 - d / r₂)` and a
   saddle if the inequality is reversed.
1. (Persistence, in the uniform sense defined here) The host is persistent if `d > r₂` or
   `d < r₂` and `r₁ / a > K₂ (1 - d / r₂)`; the parasite is persistent if the invasion rate is
   positive; the system is permanent if the invasion rate is positive and `d > r₂`, or `d < r₂` and
   `r₁ / a > K₂ (1 - d / r₂)`.
2. (Global extinction of one species) If the invasion rate is negative, the host-only equilibrium
   attracts every solution starting in the closed quadrant with positive host density. If `d < r₂`,
   `r₁ / a < K₂ (1 - d / r₂)` and one of the three conditions below holds, the parasite-only
   equilibrium attracts every solution starting in the closed quadrant with positive parasite
   density: `a² K₁ K₂ (h (r₂ - d) + e) > r₁ r₂ (1 + a h K₁)² / 3`; `K₁ < 1 / (a h)`;
   `K₁ > 1 / (a h)` and `r₁ (1 + a h K₁)² / (4 a² h K₁ K₂) < 1 - d / r₂`. The first condition is the
   criterion `c₁ > c₂² / (3 c₃)` that the source proves in Theorem 3.2, case 3(b); only its
   expansion in terms of the parameters in Theorem 3.3 and Table 2 is wrong. The source prints
   `a² r₂ K₁ K₂ (h + d / r₂ - e / r₂) > r₁ r₂ (1 + a h K₁)² / 3`, and Theorem 3.3 is false under
   that printed condition: for `(r₁, K₁, r₂, K₂, a, h, e, d) = (1, 10, 1, 36/11, 1, 1, 1/10, 1/2)`
   one has `d < r₂`, `r₁ / a < K₂ (1 - d / r₂)` and the printed condition, the other two conditions
   fail, and the field vanishes at the interior point `(1, 9/5)`, so the parasite-only equilibrium
   does not attract every such solution.
3. There are at most three interior equilibria.

The source supports the page's remark that bistability is possible only through numerical
simulations (the parasite-only equilibrium against an interior attractor); it is not stated. The
conditions `r₁ / a > K₂ (1 - d / r₂) > 0` of the source are written with `d < r₂` so that the
quotient is meaningful.

Source: Kang and Fewell (2015), Proposition 3.1 and Theorems 3.1–3.3,
<https://doi.org/10.48550/arXiv.1505.04348>. -/
theorem_wanted social_parasite_persistence_and_extinction (P : Params) (hP : P.Admissible) :
    (P.r₂ < P.d → MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field E00) ∧
    (P.d < P.r₂ → P.IsSource E00) ∧
    (P.invasionRate < 0 → P.IsLocallyAsymptoticallyStable P.E10) ∧
    (0 < P.invasionRate → MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field P.E10) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      P.IsLocallyAsymptoticallyStable P.E01) ∧
    (P.d < P.r₂ → P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a →
      MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field P.E01) ∧
    ((P.r₂ < P.d ∨ P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) → P.HostPersistent) ∧
    (0 < P.invasionRate → P.ParasitePersistent) ∧
    ((0 < P.invasionRate ∧ P.r₂ < P.d ∨
        P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) → P.Permanent) ∧
    (P.invasionRate < 0 → ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → 0 < (y 0).1 → 0 ≤ (y 0).2 →
        Tendsto y atTop (𝓝 P.E10)) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      (P.a ^ 2 * P.K₁ * P.K₂ * (P.h * (P.r₂ - P.d) + P.e) >
          P.r₁ * P.r₂ * (1 + P.h * P.a * P.K₁) ^ 2 / 3 ∨
        P.K₁ < 1 / (P.a * P.h) ∨
        (1 / (P.a * P.h) < P.K₁ ∧
          P.r₁ * (1 + P.h * P.a * P.K₁) ^ 2 / (4 * P.a ^ 2 * P.h * P.K₁ * P.K₂) <
            1 - P.d / P.r₂)) →
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
        0 ≤ (y 0).1 → 0 < (y 0).2 → Tendsto y atTop (𝓝 P.E01)) ∧
    ({x | x ∈ MathlibExt.Biology.Ecology.NicholsonBailey.positiveQuadrant ∧ P.field x = 0}.Finite ∧
      {x | x ∈ MathlibExt.Biology.Ecology.NicholsonBailey.positiveQuadrant ∧
        P.field x = 0}.ncard ≤ 3)

end WantedExt.Biology.SocialParasiteHostPersistenceWanted
