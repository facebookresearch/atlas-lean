/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Gyromagnetic ratio and magnetization-induced rotation -/

namespace WantedExt.Physics

open Matrix

/-- For finitely many point particles with masses `m i > 0`, charges `q i = γ * m i` and
`C¹` trajectories `r i : ℝ → ℝ³`, let `v i = deriv (r i)`. About the same origin, define
the orbital angular momentum `L t = ∑ i, m i • (r i t × v i t)` and the nonrelativistic
magnetic dipole moment `μ t = (1 / 2) • ∑ i, q i • (r i t × v i t)`.
Then `μ t = (γ / 2) • L t` for every time, including when `γ = 0`.

If `γ ≠ 0`, the carriers' angular momentum is exactly this orbital `L`, and the remaining
matter has angular momentum `Llat`, conservation of the component of `L + Llat` along a unit
axis `ê` between `t₀ < t₁` gives `ê · ΔLlat = -(2 / γ) * (ê · Δμ)`, where
`Δf = f t₁ - f t₀`. The conservation hypothesis follows, for this isolated model, from the absence
of external torque about `ê` and of angular momentum stored in the electromagnetic field. For
electrons, with positive
elementary charge magnitude `e`, positive electron mass `mₑ` and `γ = -e / mₑ`, this becomes
`ê · ΔLlat = (2 * mₑ / e) * (ê · Δμ)`.

Vectors are represented by `Fin 3 → ℝ`; the unit-axis condition is `ê ⬝ᵥ ê = 1`.

Sources: A. Einstein and W. J. de Haas, *Experimenteller Nachweis der Ampèreschen
Molekularströme*, Verhandlungen der Deutschen Physikalischen Gesellschaft 17 (1915), 152–170;
English translation, doi:10.1515/9780691272184-014. D. Tong, *Electromagnetism* (2015),
Section 3.3.2, eq. (3.24). A. San Miguel and B. Pallandre, *Revisiting the Einstein–de Haas
experiment: the Ampère Museum's hidden treasure*, arXiv:2505.07826v1. V. Ya. Frenkel,
*On the history of the Einstein–de Haas effect*, doi:10.1070/PU1979v022n07ABEH005587. -/
public theorem_wanted gyromagnetic_ratio_and_rotation {ι : Type*} [Fintype ι]
    (m q : ι → ℝ) (γ : ℝ) (hm : ∀ i, 0 < m i) (hq : ∀ i, q i = γ * m i)
    (r : ι → ℝ → Fin 3 → ℝ) (hr : ∀ i, ContDiff ℝ 1 (r i)) :
    let v : ι → ℝ → Fin 3 → ℝ := fun i => deriv (r i)
    let L : ℝ → Fin 3 → ℝ := fun t => ∑ i, m i • (r i t ⨯₃ v i t)
    let μ : ℝ → Fin 3 → ℝ := fun t => (1 / 2 : ℝ) • ∑ i, q i • (r i t ⨯₃ v i t)
    (∀ t : ℝ, μ t = (γ / 2) • L t) ∧
    ∀ (hγ : γ ≠ 0) (Llat : ℝ → Fin 3 → ℝ) (ê : Fin 3 → ℝ) (t₀ t₁ : ℝ)
      (hAxis : ê ⬝ᵥ ê = 1) (hTime : t₀ < t₁)
      (hConserved : ê ⬝ᵥ (L t₁ + Llat t₁) = ê ⬝ᵥ (L t₀ + Llat t₀)),
      ê ⬝ᵥ (Llat t₁ - Llat t₀) = -(2 / γ) * (ê ⬝ᵥ (μ t₁ - μ t₀)) ∧
      ∀ (e mₑ : ℝ) (he : 0 < e) (hmₑ : 0 < mₑ) (hElectron : γ = -e / mₑ),
        ê ⬝ᵥ (Llat t₁ - Llat t₀) = (2 * mₑ / e) * (ê ⬝ᵥ (μ t₁ - μ t₀))

end WantedExt.Physics
