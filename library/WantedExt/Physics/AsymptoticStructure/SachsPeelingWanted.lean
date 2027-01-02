/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Sachs peeling theorem -/

open Set Filter Topology Asymptotics Matrix
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

open Real

/-- **Sachs peeling theorem.** Let `g = asBondiSachsMetric V β U h` be a vacuum (`R_ab = 0`)
Bondi–Sachs metric on `r > R > 0`, `θ ∈ (0, π)`, with the Bondi fall-off (`asBondiFalloff`), smooth
null infinity (`asSmoothAtNullInfinity`: the metric functions are smooth in `(u, 1/r, θ, φ)` across
`ℐ⁺ = {1/r = 0}`, the conformal compactification `Ω = 1/r`), and shear and mass aspect smooth on
`ℝ × S²`. Fix `(u₀, θ₀, φ₀)` with `θ₀ ∈ (0, π)` and the outgoing null ray `γ(r) = (u₀, r, θ₀, φ₀)`,
a future null geodesic ending on `ℐ⁺`. Let `(l, n, e₂, e₃)` (`e r k`) be a tetrad parallelly
propagated along `γ` (`∂_r e^a = -Γ^a_{r c} e^c`), normalized (`l·n = -1`, `m·m̄ = 1` for
`m = (e₂ + i e₃)/√2`), with `l` a positive multiple of `∂_r = γ'` (so `l` is the affinely
parametrized tangent and its affine parameter is `c r + O(1)` for some `c > 0`). With `C_abcd` the
Weyl tensor (`asCoordWeyl`) and the Weyl scalars `Ψ₀ = C(l,m,l,m)`, `Ψ₁ = C(l,n,l,m)`,
`Ψ₂ = C(l,m,m̄,n)`, `Ψ₃ = C(l,n,m̄,n)`, `Ψ₄ = C(n,m̄,n,m̄)` (`asWeylScalars`), along `γ` as `r → ∞`:

`Ψ_k = O(r^{k-5})`, `k = 0, 1, 2, 3, 4`.

This is the peeling property in the Bondi–Sachs realization of a smooth null infinity used by
Sachs (1962); an expansion of `C_abcd` with successive coefficients of Petrov type N, III, II, I
or more special (possibly zero) is not separately encoded.

Sources: R. K. Sachs, "Gravitational waves in general relativity. VI. The outgoing radiation
condition", Proc. R. Soc. Lond. A 264 (1961), 309–338, doi:10.1098/rspa.1961.0202; R. K. Sachs,
Proc. R. Soc. Lond. A 270 (1962), 103–126, doi:10.1098/rspa.1962.0206; R. Penrose, "Zero
rest-mass fields including gravitation: asymptotic behaviour", Proc. R. Soc. Lond. A 284 (1965),
159–203; E. T. Newman, R. Penrose, J. Math. Phys. 3 (1962), 566–578, doi:10.1063/1.1724257. -/
public theorem_wanted sachs_peeling (R : ℝ) (hR : 0 < R) (V β : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 2 → ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => asBondiSachsMetric V β U h x i j)
      (asBondiRegion R))
    (hsymm : ∀ x ∈ asBondiRegion R, (h x)ᵀ = h x)
    (hdet : ∀ x ∈ asBondiRegion R, (h x).det = (asRoundMetric (x 2)).det)
    (hvac : ∀ x ∈ asBondiRegion R, ∀ j l,
      asCoordRicci (asBondiSachsMetric V β U h) x j l = 0)
    (hscri : asSmoothAtNullInfinity R V β U h) (hfall : asBondiFalloff V β U h C M)
    (hCsmooth : asIsSmoothSphereTensor C) (hMsmooth : asIsSmoothSphereScalar M)
    (u₀ θ₀ φ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 π) (e : ℝ → Fin 4 → Fin 4 → ℝ) (f : ℝ → ℝ)
    (hparallel : ∀ r : ℝ, R < r → ∀ k a : Fin 4,
      HasDerivAt (fun s => e s k a)
        (-∑ c, coordChristoffel (asBondiSachsMetric V β U h) ![u₀, r, θ₀, φ₀] a 1 c * e r k c) r)
    (htangent : ∀ r : ℝ, R < r → 0 < f r ∧ e r 0 = f r • Pi.single 1 1)
    (hnormal : ∀ r : ℝ, R < r → ∀ k l : Fin 4,
      e r k ⬝ᵥ (asBondiSachsMetric V β U h ![u₀, r, θ₀, φ₀] *ᵥ e r l) = asNullTetradGram k l) :
    ∀ k : Fin 5,
      (fun r : ℝ =>
        ‖asWeylScalars (asCoordWeyl (asBondiSachsMetric V β U h) ![u₀, r, θ₀, φ₀]) (e r) k‖)
        =O[atTop] (fun r : ℝ => r ^ (((k : ℕ) : ℤ) - 5))

end WantedExt.Physics.AsymptoticStructure
