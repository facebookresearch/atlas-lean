/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sobolev and Bochner–Sobolev classes on a space-time cylinder

Function spaces for evolution equations on a set `U ⊆ ℝⁿ` over a time interval `(0, T)`: Sobolev
classes `W^{k,p}(U)` of any order, the classes `L^q(0, T; W^{k,p}(U))`, `C([0, T]; H^k(U))`,
`H¹(0, T; H^k(U))`, a dual norm for time derivatives in `L²(0, T; (H¹(U))')`, and weak forms of the
boundary conditions `∂ₙ f = 0` and `w · n = 0` on `∂U`.

## Conventions

* A time-dependent function is a map `f : ℝ → ℝⁿ → ℝ`, `f t` being its profile at time `t`; the
  cylinder is `(0, T) × U` (`cylinder T U`), time first, with Lebesgue measure.
* Weak derivatives of order `m` on `U` are tested against `C_c^∞(U)` (`IsTestFunctionOn`), and the
  function and its weak derivative are required to be locally integrable on `U`
  (`LocallyIntegrableOn`); weak time derivatives, Laplacians and divergences likewise.
* `‖D^m f‖_{L^p(U)}` is the infimum of `‖g‖_{L^p(U)}` over the weak derivatives `g`, `⊤` if there is
  none (`weakDerivNorm`), and `‖f‖_{W^{k,p}(U)}` is the sum of these over `|m| ≤ k`
  (`sobolevNorm`).
* `‖f‖_{L^q(0,T;W^{k,p}(U))}` is the `L^q(0, T)` norm of `t ↦ ‖f t‖_{W^{k,p}(U)}`; membership also
  asks for almost everywhere strong measurability on the cylinder.
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
  Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
  arXiv:2308.01569v3 (2024), <https://arxiv.org/abs/2308.01569>: Section 2 (the Sobolev spaces
  `W^{k,p}(Ω)` and `H^m(Ω)`, the Bochner spaces `L^p(I; X)`, `H²_N(Ω)`, the spatial mean, `Hσ`,
  `Q = Ω × (0, T)`), assumption (A3), Theorem 3.1 and Section 3.2 (the spaces `𝒰`, `X` and `Y`),
  where these spaces are used.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.CylinderSobolev

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {n : ℕ}

/-- **Weak derivative of order `m` on a set.** For a multi-index `m = (m₀, …, m_{n-1})` of
order `|m| = m₀ + ⋯ + m_{n-1}`, `g` is a weak derivative `D^m f` of `f` on `U` when `f` and `g`
are locally integrable on `U` (`LocallyIntegrableOn`: integrable on a neighbourhood within `U` of
each point of `U`) and `∫_U f D^m ψ = (-1)^{|m|} ∫_U g ψ` for every `ψ ∈ C_c^∞(U)`
(`IsTestFunctionOn`), with `D^m ψ` the classical mixed partial derivative (`mixedDeriv`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`). -/
def IsWeakDerivOn (U : Set (E n)) (m : Fin n → ℕ) (f g : E n → ℝ) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn g U ∧
    ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
      ∫ x in U, f x * mixedDeriv m ψ x = (-1) ^ (∑ i, m i) * ∫ x in U, g x * ψ x

/-- **`L^p` norm of a weak derivative.** `‖D^m f‖_{L^p(U)}`: the infimum of `‖g‖_{L^p(U)}` over
the almost everywhere strongly measurable weak derivatives `g` of order `m` of `f` on `U`
(`IsWeakDerivOn`); it is `⊤` when there is no such `g`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`). -/
noncomputable def weakDerivNorm (U : Set (E n)) (p : ℝ≥0∞) (m : Fin n → ℕ) (f : E n → ℝ) :
    ℝ≥0∞ :=
  ⨅ (g : E n → ℝ) (_ : AEStronglyMeasurable g (volume.restrict U) ∧ IsWeakDerivOn U m f g),
    eLpNorm g p (volume.restrict U)

/-- **Multi-indices of order at most `k`.** The finite set of `m : Fin n → ℕ` with
`m₀ + ⋯ + m_{n-1} ≤ k`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`). -/
def multiIndices (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter fun m => ∑ i, m i ≤ k

/-- **Sobolev norm `‖f‖_{W^{k,p}(U)}`.** `∑_{|m| ≤ k} ‖D^m f‖_{L^p(U)}`, the sum of
`weakDerivNorm` over the multi-indices `m` of order at most `k` (`multiIndices`); it is `⊤` when
some weak derivative of order at most `k` is missing.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`). -/
noncomputable def sobolevNorm (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) (f : E n → ℝ) : ℝ≥0∞ :=
  ∑ m ∈ multiIndices n k, weakDerivNorm U p m f

/-- **Sobolev class `W^{k,p}(U)`.** `f ∈ L^p(U)` and `‖f‖_{W^{k,p}(U)} < ∞` (`sobolevNorm`). The
class `H^k(U)` is `W^{k,2}(U)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`). -/
def MemSobolevOn (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) (f : E n → ℝ) : Prop :=
  MemLp f p (volume.restrict U) ∧ sobolevNorm k p U f < ⊤

/-- **Product cylinder `(0, T) × U`.** The set of `(t, x) ∈ ℝ × ℝⁿ` with `0 < t < T` and
`x ∈ U`, time first.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (`Q = Ω × (0, T)` and `Q_t = Ω × (0, t)`). -/
def cylinder (T : ℝ) (U : Set (E n)) : Set (ℝ × E n) :=
  Ioo 0 T ×ˢ U

/-- **Norm `‖f‖_{L^q(0,T;W^{k,p}(U))}`.** The `L^q(0, T)` norm of `t ↦ ‖f t‖_{W^{k,p}(U)}`
(`sobolevNorm`), the essential supremum for `q = ∞`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Bochner spaces `L^p(I; X)`). -/
noncomputable def lqSobolevNorm (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n))
    (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => sobolevNorm k p U (f t)) q (volume.restrict (Ioo 0 T))

/-- **Class `L^q(0, T; W^{k,p}(U))`.** `f` is almost everywhere strongly measurable on the
cylinder `(0, T) × U`, `f t ∈ W^{k,p}(U)` for almost every `t ∈ (0, T)`, and
`‖f‖_{L^q(0,T;W^{k,p}(U))} < ∞` (`lqSobolevNorm`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the Bochner spaces `L^p(I; X)`). -/
def MemLqSobolev (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n))
    (f : ℝ → E n → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry f) (volume.restrict (cylinder T U)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemSobolevOn k p U (f t)) ∧
    lqSobolevNorm q k p T U f < ⊤

/-- **Norm `‖f‖_{C([0,T];H^k(U))}`.** `sup_{t ∈ [0, T]} ‖f t‖_{H^k(U)}` (`sobolevNorm` with
`p = 2`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1 and Section 3.2 (the spaces `X` and `Y`). -/
noncomputable def cSobolevNorm (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 T, sobolevNorm k 2 U (f t)

/-- **Class `C([0, T]; H^k(U))`.** `f t ∈ H^k(U)` for every `t ∈ [0, T]`, and
`‖f s - f t‖_{H^k(U)} → 0` as `s → t` within `[0, T]`, for every `t ∈ [0, T]`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem
3.1 and Section 3.2 (the spaces `X` and `Y`). -/
def MemCSobolev (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemSobolevOn k 2 U (f t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun s => sobolevNorm k 2 U (f s - f t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- **Classical time derivative.** `∂ₜψ (t, x)`, the derivative of `s ↦ ψ s x` at `t` (`0` where
it does not exist).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), system
(1.4) and Theorem 3.1. -/
noncomputable def timeDeriv (ψ : ℝ → E n → ℝ) (t : ℝ) (x : E n) : ℝ :=
  deriv (fun s => ψ s x) t

/-- **Test function on the cylinder.** `ψ` is smooth on `ℝ × ℝⁿ` and compactly supported, with
support in `(0, T) × U`: `ψ ∈ C_c^∞((0, T) × U)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
assumption (A3) and Theorem 3.1. -/
def IsCylinderTestFunction (T : ℝ) (U : Set (E n)) (ψ : ℝ → E n → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧ HasCompactSupport (Function.uncurry ψ) ∧
    tsupport (Function.uncurry ψ) ⊆ cylinder T U

/-- **Weak time derivative on the cylinder.** `g` is a weak derivative `∂ₜ f` of `f` on
`(0, T) × U` when `(t, x) ↦ f t x` and `(t, x) ↦ g t x` are locally integrable on `(0, T) × U` and
`∬ f ∂ₜψ = -∬ g ψ` over `(0, T) × U` for every `ψ ∈ C_c^∞((0, T) × U)`
(`IsCylinderTestFunction`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
assumption (A3) and Theorem 3.1. -/
def IsWeakTimeDerivOn (T : ℝ) (U : Set (E n)) (f g : ℝ → E n → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry f) (cylinder T U) ∧
    LocallyIntegrableOn (Function.uncurry g) (cylinder T U) ∧
    ∀ ψ : ℝ → E n → ℝ, IsCylinderTestFunction T U ψ →
      ∫ p in cylinder T U, f p.1 p.2 * timeDeriv ψ p.1 p.2 =
        -∫ p in cylinder T U, g p.1 p.2 * ψ p.1 p.2

/-- **Norm of `∂ₜ f` in `L²(0, T; H^k(U))`.** The infimum of `‖g‖_{L²(0,T;H^k(U))}` over the
almost everywhere strongly measurable weak time derivatives `g` of `f` on `(0, T) × U`
(`IsWeakTimeDerivOn`); `⊤` if there is none.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
assumption (A3) and Theorem 3.1. -/
noncomputable def timeDerivNorm (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → E n → ℝ) (_ : AEStronglyMeasurable (Function.uncurry g)
      (volume.restrict (cylinder T U)) ∧ IsWeakTimeDerivOn T U f g),
    lqSobolevNorm 2 k 2 T U g

/-- **Class `H¹(0, T; H^k(U))`.** `f ∈ L²(0, T; H^k(U))` (`MemLqSobolev`) and `f` has a weak time
derivative `g` on `(0, T) × U` (`IsWeakTimeDerivOn`) with `g ∈ L²(0, T; H^k(U))`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
assumption (A3) and Theorem 3.1. -/
def MemH1TimeSobolev (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : Prop :=
  MemLqSobolev 2 k 2 T U f ∧ ∃ g, IsWeakTimeDerivOn T U f g ∧ MemLqSobolev 2 k 2 T U g

/-- **Norm `‖f‖_{L²(0,T;H¹(U))}`.** `(∫₀ᵀ (‖f t‖²_{L²(U)} + ∑ᵢ ‖∂ᵢ f t‖²_{L²(U)}) dt)^{1/2}`, with
the weak partial derivatives `∂ᵢ f t` measured by `weakDerivNorm` (`⊤` for a missing one).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3.2 (the norm of `𝒰`). -/
noncomputable def l2H1Norm (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioo 0 T, (eLpNorm (f t) 2 (volume.restrict U) ^ 2 +
      ∑ i, weakDerivNorm U 2 (Pi.single i 1) (f t) ^ 2)) ^ (1 / 2 : ℝ)

/-- **Test function in time.** `ψ` is smooth on `ℝ × ℝⁿ` and compactly supported, with support in
`(0, T) × ℝⁿ`; it need not vanish on `(0, T) × ∂U`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (dual spaces) and assumption (A3) (the space `H¹(0, T; (H¹(Ω))′)`). -/
def IsTimeTestFunction (T : ℝ) (ψ : ℝ → E n → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧ HasCompactSupport (Function.uncurry ψ) ∧
    tsupport (Function.uncurry ψ) ⊆ Ioo 0 T ×ˢ univ

/-- **`L²(0, T; H¹(U))` norm of a smooth function.** `(∬ (ψ² + |∇ₓψ|²))^{1/2}` over `(0, T) × U`,
with the classical spatial partial derivatives `∂ᵢψ (t, ·)` (`0` when the integrand is not
integrable).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3.2 (the norm of `𝒰`). -/
noncomputable def smoothL2H1Norm (T : ℝ) (U : Set (E n)) (ψ : ℝ → E n → ℝ) : ℝ :=
  √(∫ p in cylinder T U, (ψ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (ψ p.1) p.2 ^ 2))

/-- **Dual norm of `∂ₜ f` against `L²(0, T; H¹(U))`.** The least `C ≥ 0` with
`|∬ f ∂ₜψ| ≤ C ‖ψ‖_{L²(0,T;H¹(U))}` (integral over `(0, T) × U`) for every smooth `ψ` compactly
supported in `(0, T) × ℝⁿ` (`IsTimeTestFunction`, `smoothL2H1Norm`); `⊤` if there is none. It
plays the role of `‖∂ₜ f‖_{L²(0,T;(H¹(U))')}`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
assumption (A3) and Section 3.2 (the norm `‖∂ₜR‖_{L²(0,T;(H¹(Ω))′)}` of `𝒰`). -/
noncomputable def dualTimeDerivNorm (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : ∀ ψ : ℝ → E n → ℝ, IsTimeTestFunction T ψ →
      |∫ p in cylinder T U, f p.1 p.2 * timeDeriv ψ p.1 p.2| ≤ C * smoothL2H1Norm T U ψ),
    (C : ℝ≥0∞)

/-- **Weak Laplacian on a set.** `g = Δf` weakly on `U`: `f` and `g` are locally integrable on
`U` and `∫_U f Δψ = ∫_U g ψ` for every `ψ ∈ C_c^∞(U)`, where `Δψ = ∑ᵢ ∂ᵢ∂ᵢψ`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), system
(1.4) and Section 2 (the Neumann operator `A`). -/
def IsWeakLaplacianOn (U : Set (E n)) (f g : E n → ℝ) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn g U ∧
    ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
      ∫ x in U, f x * ∑ i, partialDeriv i (partialDeriv i ψ) x = ∫ x in U, g x * ψ x

/-- **Weak divergence on a set.** `g = div w` weakly on `U` for a vector field
`w = (w₀, …, w_{n-1})`: each `wᵢ` and `g` are locally integrable on `U` and
`∫_U ∑ᵢ wᵢ ∂ᵢψ = -∫_U g ψ` for every `ψ ∈ C_c^∞(U)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), system
(1.4) and Section 2 (the space `Hσ`). -/
def IsWeakDivergenceOn (U : Set (E n)) (w : Fin n → E n → ℝ) (g : E n → ℝ) : Prop :=
  (∀ i, LocallyIntegrableOn (w i) U) ∧ LocallyIntegrableOn g U ∧
    ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
      ∫ x in U, ∑ i, w i x * partialDeriv i ψ x = -∫ x in U, g x * ψ x

/-- **Weak homogeneous Neumann condition.** The weak form of `∂ₙ f = 0` on `∂U`: `f` has weak
first partial derivatives `g₀, …, g_{n-1} ∈ L²(U)` and a weak Laplacian `h ∈ L²(U)` on `U` with
`∫_U (h v + ∑ᵢ gᵢ ∂ᵢv) = 0` for every `v ∈ C_c^∞(ℝⁿ)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
condition (1.3) and Section 2 (the space `H²_N(Ω)`). -/
def HasZeroNormalDerivOn (U : Set (E n)) (f : E n → ℝ) : Prop :=
  ∃ g : Fin n → E n → ℝ, ∃ h : E n → ℝ,
    (∀ i, MemLp (g i) 2 (volume.restrict U) ∧
      IsWeakDerivOn U (Pi.single i 1) f (g i)) ∧
    MemLp h 2 (volume.restrict U) ∧ IsWeakLaplacianOn U f h ∧
    ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x in U, (h x * v x + ∑ i, g i x * partialDeriv i v x) = 0

/-- **Weak impermeability condition.** The weak form of `w · n = 0` on `∂U` for a vector field
`w`: each `wᵢ ∈ L²(U)`, and `w` has a weak divergence `h ∈ L²(U)` on `U` with
`∫_U (h v + ∑ᵢ wᵢ ∂ᵢv) = 0` for every `v ∈ C_c^∞(ℝⁿ)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
condition (1.3) and Section 2 (the space `Hσ`). -/
def HasZeroNormalComponentOn (U : Set (E n)) (w : Fin n → E n → ℝ) : Prop :=
  (∀ i, MemLp (w i) 2 (volume.restrict U)) ∧
    ∃ h : E n → ℝ, MemLp h 2 (volume.restrict U) ∧ IsWeakDivergenceOn U w h ∧
      ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        ∫ x in U, (h x * v x + ∑ i, w i x * partialDeriv i v x) = 0

/-- **Spatial mean.** `f̄ = |U|⁻¹ ∫_U f`, with `|U|` the Lebesgue measure of `U`; it is `0` when
`|U|` is `0` or infinite.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
2 (the mean value `f̄ = |Ω|⁻¹ ∫_Ω f`). -/
noncomputable def spatialMean (U : Set (E n)) (f : E n → ℝ) : ℝ :=
  (volume U).toReal⁻¹ * ∫ x in U, f x

/-! ### The zero function and constants -/

theorem isWeakDerivOn_zero (U : Set (E n)) (m : Fin n → ℕ) :
    IsWeakDerivOn U m (0 : E n → ℝ) 0 :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => by simp⟩

theorem weakDerivNorm_zero (U : Set (E n)) (p : ℝ≥0∞) (m : Fin n → ℕ) :
    weakDerivNorm U p m (0 : E n → ℝ) = 0 :=
  le_antisymm ((iInf₂_le (0 : E n → ℝ) ⟨aestronglyMeasurable_zero, isWeakDerivOn_zero U m⟩).trans
    (by simp)) zero_le

@[simp]
theorem sobolevNorm_zero (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) :
    sobolevNorm k p U (0 : E n → ℝ) = 0 := by
  simp [sobolevNorm, weakDerivNorm_zero]

theorem memSobolevOn_zero (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) :
    MemSobolevOn k p U (0 : E n → ℝ) :=
  ⟨MemLp.zero, by simp⟩

theorem memLqSobolev_zero (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n)) :
    MemLqSobolev q k p T U (0 : ℝ → E n → ℝ) := by
  refine ⟨?_, ae_of_all _ fun t => memSobolevOn_zero k p U, ?_⟩
  · exact (aestronglyMeasurable_zero (α := ℝ × E n)).congr (ae_of_all _ fun x => rfl)
  · simp [lqSobolevNorm]

theorem memCSobolev_zero (k : ℕ) (T : ℝ) (U : Set (E n)) :
    MemCSobolev k T U (0 : ℝ → E n → ℝ) :=
  ⟨fun _ _ => memSobolevOn_zero k 2 U, fun _ _ => by simpa using tendsto_const_nhds⟩

theorem isWeakTimeDerivOn_zero (T : ℝ) (U : Set (E n)) :
    IsWeakTimeDerivOn T U (0 : ℝ → E n → ℝ) 0 :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => by simp⟩

theorem memH1TimeSobolev_zero (k : ℕ) (T : ℝ) (U : Set (E n)) :
    MemH1TimeSobolev k T U (0 : ℝ → E n → ℝ) :=
  ⟨memLqSobolev_zero 2 k 2 T U, 0, isWeakTimeDerivOn_zero T U, memLqSobolev_zero 2 k 2 T U⟩

theorem dualTimeDerivNorm_zero (T : ℝ) (U : Set (E n)) :
    dualTimeDerivNorm T U (0 : ℝ → E n → ℝ) = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ≥0) fun ψ _ => by simp).trans (by simp)) zero_le

theorem isWeakLaplacianOn_zero (U : Set (E n)) : IsWeakLaplacianOn U (0 : E n → ℝ) 0 :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => by simp⟩

theorem isWeakDivergenceOn_zero (U : Set (E n)) :
    IsWeakDivergenceOn U (0 : Fin n → E n → ℝ) 0 :=
  ⟨fun _ => locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => by simp⟩

theorem hasZeroNormalDerivOn_zero (U : Set (E n)) : HasZeroNormalDerivOn U (0 : E n → ℝ) :=
  ⟨0, 0, fun i => ⟨MemLp.zero, isWeakDerivOn_zero U _⟩, MemLp.zero, isWeakLaplacianOn_zero U,
    fun v _ _ => by simp⟩

theorem hasZeroNormalComponentOn_zero (U : Set (E n)) :
    HasZeroNormalComponentOn U (0 : Fin n → E n → ℝ) :=
  ⟨fun _ => MemLp.zero, 0, MemLp.zero, isWeakDivergenceOn_zero U, fun v _ _ => by simp⟩

theorem isWeakDerivOn_zero_self {U : Set (E n)} {f : E n → ℝ} (hf : LocallyIntegrableOn f U) :
    IsWeakDerivOn U 0 f f := by
  refine ⟨hf, hf, fun ψ _ => ?_⟩
  have h : mixedDeriv (0 : Fin n → ℕ) ψ = ψ := by
    rw [mixedDeriv]
    induction (List.finRange n) with
    | nil => simp
    | cons j l ih => simp
  simp [h]

theorem multiIndices_zero : multiIndices n 0 = {0} := by
  ext m
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext i
    simpa using h i
  · rintro rfl
    simp

theorem memSobolevOn_zero_order {p : ℝ≥0∞} {U : Set (E n)} {f : E n → ℝ}
    (hf : MemLp f p (volume.restrict U)) (hloc : LocallyIntegrableOn f U) :
    MemSobolevOn 0 p U f := by
  refine ⟨hf, ?_⟩
  rw [sobolevNorm, multiIndices_zero, Finset.sum_singleton]
  exact lt_of_le_of_lt (iInf₂_le f ⟨hf.aestronglyMeasurable, isWeakDerivOn_zero_self hloc⟩)
    hf.eLpNorm_lt_top

theorem l2H1Norm_zero (T : ℝ) (U : Set (E n)) : l2H1Norm T U (0 : ℝ → E n → ℝ) = 0 := by
  simp [l2H1Norm, weakDerivNorm_zero, ENNReal.zero_rpow_of_pos]

theorem memLqSobolev_top_const {k : ℕ} {p : ℝ≥0∞} {T : ℝ} {U : Set (E n)} {g : E n → ℝ}
    (hg : MemSobolevOn k p U g) : MemLqSobolev ⊤ k p T U (fun _ => g) := by
  refine ⟨?_, ae_of_all _ fun _ => hg, ?_⟩
  · have h := hg.1.aestronglyMeasurable.comp_snd (μ := volume.restrict (Ioo 0 T))
    rw [Measure.prod_restrict] at h
    exact h
  · have hconst : MemLp (fun _ : ℝ => sobolevNorm k p U g) ⊤
        (volume.restrict (Ioo 0 T)) :=
      memLp_top_const_eNorm (by simpa using hg.2.ne)
    simpa only [lqSobolevNorm] using hconst.eLpNorm_lt_top

end MathlibExt.Analysis.PDE.CylinderSobolev
