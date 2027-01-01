/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Bondi–Sachs mass-loss theorem -/

open Set Filter Topology Asymptotics Matrix
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

open Real

/-- **Bondi–Sachs mass-loss theorem.** Units `G = c = 1`. Let `g = asBondiSachsMetric V β U h`
be a metric in Bondi–Sachs coordinates `x = (u, r, θ, φ)`,
`ds² = -(V/r) e^{2β} du² - 2 e^{2β} du dr + r² h_AB (dx^A - U^A du)(dx^B - U^B du)`, which on
the exterior region `r > R > 0`, `θ ∈ (0, π)` (`asBondiRegion R`) is smooth, has `h_AB`
symmetric with `det h_AB = det q_AB` for the round metric `q = dθ² + sin² θ dφ²`, and solves
the vacuum Einstein equations `R_ab = 0` (`asCoordRicci`). Assume the Bondi fall-off conditions
(`asBondiFalloff`) `h_AB = q_AB + C_AB/r + O(r⁻²)`, `β = O(r⁻²)`, `U^A = O(r⁻²)`,
`V/r = 1 - 2M/r + O(r⁻²)` with shear `C_AB(u, θ, φ)` and mass aspect `M(u, θ, φ)`; that the
metric functions are smooth in `1/r` up to null infinity (`asSmoothAtNullInfinity`, the class in
which Bondi and Sachs expand in powers of `1/r`); and that `C_AB` and `M` are smooth on
`ℝ × S²`, poles included. Let `N_AB = ∂_u C_AB` be the news (`asNews`), `N^AB = q^AC q^BD N_CD`,
`D_A` the round connection, and `m_B(u) = (1/4π) ∮ M dΩ` the Bondi mass (`asBondiMass`). Then:

1. the mass aspect obeys `∂_u M = -(1/8) N_AB N^AB + (1/4) D_A D_B N^AB`;
2. `dm_B/du = -(1/32π) ∮ N_AB N^AB dΩ`;
3. `dm_B/du ≤ 0`;
4. for `a < b`, `m_B` is constant on `[a, b]` if and only if the news vanishes identically there.

Sources: H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, "Gravitational waves in general
relativity. VII. Waves from axi-symmetric isolated systems", Proc. R. Soc. Lond. A 269 (1962),
21–52, doi:10.1098/rspa.1962.0161; R. K. Sachs, "Gravitational waves in general relativity.
VIII. Waves in asymptotically flat space-time", Proc. R. Soc. Lond. A 270 (1962), 103–126,
doi:10.1098/rspa.1962.0206; R. M. Wald, *General Relativity* (1984), Chapter 11. -/
public theorem_wanted bondiSachs_massLoss (R : ℝ) (hR : 0 < R) (V β : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 2 → ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => asBondiSachsMetric V β U h x i j)
      (asBondiRegion R))
    (hsymm : ∀ x ∈ asBondiRegion R, (h x)ᵀ = h x)
    (hdet : ∀ x ∈ asBondiRegion R, (h x).det = (asRoundMetric (x 2)).det)
    (hvac : ∀ x ∈ asBondiRegion R, ∀ j l,
      asCoordRicci (asBondiSachsMetric V β U h) x j l = 0)
    (hscri : asSmoothAtNullInfinity R V β U h)
    (hfall : asBondiFalloff V β U h C M)
    (hCsmooth : asIsSmoothSphereTensor C) (hMsmooth : asIsSmoothSphereScalar M) :
    let N := asNews C
    (∀ u θ φ : ℝ, θ ∈ Ioo 0 π →
      deriv (fun v => M v θ φ) u =
        -(1 / 8) * asSphereNormSq θ (N u θ φ) +
          1 / 4 * asSphereDoubleDiv (fun y => asRaise (y 0) (N u (y 0) (y 1))) ![θ, φ]) ∧
    (∀ u : ℝ, HasDerivAt (asBondiMass M)
      (-(1 / (32 * π)) * asSphereIntegral (fun θ φ => asSphereNormSq θ (N u θ φ))) u) ∧
    (∀ u : ℝ, deriv (asBondiMass M) u ≤ 0) ∧
    ∀ a b : ℝ, a < b →
      ((∀ u ∈ Icc a b, asBondiMass M u = asBondiMass M a) ↔
        ∀ u ∈ Icc a b, ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ, N u θ φ = 0)

end WantedExt.Physics.AsymptoticStructure
