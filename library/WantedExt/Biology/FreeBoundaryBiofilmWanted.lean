/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Local well-posedness of a free-boundary biofilm -/

@[expose] public section

namespace WantedExt.Biology.FreeBoundaryBiofilmWanted

open scoped BigOperators

/-- The type `ℝ × ℝ × (Fin n → ℝ) × (Fin m → ℝ)` of tuples `(c, J, x, s)`:
a characteristic position `c`, its spatial Jacobian `J`, the `n` microbial volume fractions
`x` and the `m` substrate concentrations `s`. -/
abbrev State (n m : ℕ) := ℝ × ℝ × (Fin n → ℝ) × (Fin m → ℝ)

abbrev Field (n m : ℕ) := ℝ × ℝ → State n m

/-- The rectangle `[0, L₀] × [0, T]` of reference points `(a, t)`: space `a` is the first
coordinate and time `t` the second. -/
def rectangle (L₀ T : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 L₀ ×ˢ Set.Icc 0 T

def totalGrowth {n m : ℕ}
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (v : State n m) : ℝ :=
  ∑ i, rM v.2.2.1 v.2.2.2 i

/-- The growth flux `G J` at `(a, t)`: with `F (a, t) = (c, J, x, s)`, the total growth
`G = ∑ᵢ rM x s i` times the Jacobian `J`. -/
def growthFlux {n m : ℕ}
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (F : Field n m) (a t : ℝ) : ℝ :=
  totalGrowth rM (F (a, t)) * (F (a, t)).2.1

/-- The rate of the `i`-th fraction at `(a, t)`: with `F (a, t) = (c, J, x, s)` and
`G = ∑ₖ rM x s k`, it is `rM x s i + R a t (F (·, t)) i - xᵢ G`. The transformed
conversion operator `R` may use the entire current spatial profile `F (·, t)`. -/
def fractionRate {n m : ℕ}
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (R : ℝ → ℝ → (ℝ → State n m) → Fin n → ℝ)
    (F : Field n m) (a t : ℝ) (i : Fin n) : ℝ :=
  rM (F (a, t)).2.2.1 (F (a, t)).2.2.2 i + R a t (fun b => F (b, t)) i -
    (F (a, t)).2.2.1 i * totalGrowth rM (F (a, t))

/-- The substrate integrand `J(b, t) · rS (x(a, t)) (s(a, t)) j · J(a, t) / D j`, where
`F p = (c p, J p, x p, s p)` (it is `0` when `D j = 0`); it carries both Jacobians and
the diffusivity. -/
noncomputable def substrateKernel {n m : ℕ}
    (rS : (Fin n → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (D : Fin m → ℝ)
    (F : Field n m) (a b t : ℝ) (j : Fin m) : ℝ :=
  (F (b, t)).2.1 * rS (F (a, t)).2.2.1 (F (a, t)).2.2.2 j *
    (F (a, t)).2.1 / D j

/-- `F` is continuous on `rectangle L₀ T`, and at each `(a, t)` there, with
`F (a, t) = (c, J, x, s)`: `|c - a| ≤ bc`, `|J - 1| ≤ bJ`, `|xᵢ - f₀ a i| ≤ bx` for
each `i`, and `|sⱼ - Sstar t j| ≤ bs` for each `j`. No initial substrate profile is
prescribed. -/
def Admissible {n m : ℕ} (L₀ T bc bJ bx bs : ℝ)
    (f₀ : ℝ → Fin n → ℝ) (Sstar : ℝ → Fin m → ℝ) (F : Field n m) : Prop :=
  ContinuousOn F (rectangle L₀ T) ∧
    ∀ p ∈ rectangle L₀ T,
      |(F p).1 - p.1| ≤ bc ∧ |(F p).2.1 - 1| ≤ bJ ∧
      (∀ i, |(F p).2.2.1 i - f₀ p.1 i| ≤ bx) ∧
      (∀ j, |(F p).2.2.2 j - Sstar p.2 j| ≤ bs)

/-- `growthFlux rM F` and each `fractionRate rM R F · · i` are continuous on
`rectangle L₀ T`, and each `substrateKernel rS D F a b t j`, as a function of `(a, b, t)`,
is continuous on `[0, L₀] × [0, L₀] × [0, T]`. -/
def ContinuousRates {n m : ℕ} (L₀ T : ℝ)
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (rS : (Fin n → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (R : ℝ → ℝ → (ℝ → State n m) → Fin n → ℝ)
    (D : Fin m → ℝ) (F : Field n m) : Prop :=
  ContinuousOn (fun p => growthFlux rM F p.1 p.2) (rectangle L₀ T) ∧
    (∀ i, ContinuousOn (fun p => fractionRate rM R F p.1 p.2 i) (rectangle L₀ T)) ∧
    ∀ j, ContinuousOn (fun p : ℝ × ℝ × ℝ => substrateKernel rS D F p.1 p.2.1 p.2.2 j)
      (Set.Icc 0 L₀ ×ˢ Set.Icc 0 L₀ ×ˢ Set.Icc 0 T)

/-- `ContinuousRates L₀ T rM rS R D F` holds and, at each `(a, t)` in `rectangle L₀ T`,
with `F (a, t) = (c, J, x, s)`:
`c = a + ∫₀ᵗ ∫₀ᵃ growthFlux rM F α θ dα dθ`,
`J = 1 + ∫₀ᵗ growthFlux rM F a θ dθ`,
`xᵢ = f₀ a i + ∫₀ᵗ fractionRate rM R F a θ i dθ` for each `i`, and
`sⱼ = Sstar t j + ∫ₐ^L₀ ∫₀ᵇ substrateKernel rS D F α b t j dα db` for each `j`.
This has the form of the integral system (A11)–(A14) of Appendix A of J. Vincent,
A. Tenore, M. R. Mattei and L. Frunzo, Bull. Math. Biol. 86 (2024), 63, for zero
detachment and quasi-steady substrates, with all conversion terms, the nonlocal
gene-expression integral included, combined into one operator `R`.
The positive substrate sign corresponds to `-D S'' = rS`, no flux at zero, and
Dirichlet data at the moving surface. -/
def IntegralSolution {n m : ℕ} (L₀ T : ℝ)
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (rS : (Fin n → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (R : ℝ → ℝ → (ℝ → State n m) → Fin n → ℝ)
    (D : Fin m → ℝ) (f₀ : ℝ → Fin n → ℝ) (Sstar : ℝ → Fin m → ℝ)
    (F : Field n m) : Prop :=
  ContinuousRates L₀ T rM rS R D F ∧
    ∀ p ∈ rectangle L₀ T,
      (F p).1 = p.1 + ∫ t in (0 : ℝ)..p.2, ∫ a in (0 : ℝ)..p.1, growthFlux rM F a t ∧
      (F p).2.1 = 1 + ∫ t in (0 : ℝ)..p.2, growthFlux rM F p.1 t ∧
      (∀ i, (F p).2.2.1 i = f₀ p.1 i +
        ∫ t in (0 : ℝ)..p.2, fractionRate rM R F p.1 t i) ∧
      (∀ j, (F p).2.2.2 j = Sstar p.2 j +
        ∫ b in p.1..L₀, ∫ a in (0 : ℝ)..b, substrateKernel rS D F a b p.2 j)

/-- The time `min {T₀, bx / (2 MB), bc / (L₀ MA), bJ / MA}`, with one bound `bx` and one
bound `MB` for all fractions (a division by `0` gives `0`). -/
noncomputable def lifespan (L₀ T₀ bc bJ bx MA MB : ℝ) : ℝ :=
  min T₀ (min (bx / (2 * MB)) (min (bc / (L₀ * MA)) (bJ / MA)))

/-- Local existence and uniqueness for the biofilm model with zero detachment and
quasi-steady substrates, in characteristic coordinates. The unknown tuple is `(c,J,x,s)`;
`J` is the spatial derivative of `c`, and the characteristic velocity is the integral of
`G J` from the substratum. The species and substrate index sets are finite and nonempty.
Initial fractions are continuous and lie in the simplex, boundary substrates are continuous
and positive, and constant positive substrate diffusivities are used. Conversions conserve
volume and may be nonlocal in space. No initial substrate data are imposed.

The integral system has the form of (A11)–(A14) of the source's Appendix A, with all
conversion terms, the nonlocal gene-expression integral included, combined into one
operator `R`. On the continuous box with positive deviations `bc,bJ,bx,bs`,
`MA,MB,MS` bound `G J`, the fraction rate, and the
substrate kernel, and `KA,KB,KS` are Lipschitz constants in the supremum norm of the
current spatial profile. These profile bounds compare only reference points in `[0,L₀]`.
For every `τ ∈ [0,T₀]` and every field in the continuous box on `[0,L₀] × [0,τ]`,
`G J` and the fraction rates are continuous on `[0,L₀] × [0,τ]`, and the substrate kernel
is continuous on `[0,L₀] × [0,L₀] × [0,τ]`. The initial thickness `L₀` and the data
horizon `T₀` are positive.
The positive-growth convention is `G ≥ gmin > 0` throughout the box. Spatial smallness
is `L₀² MS / 2 ≤ bs` and `L₀² KS < 1`. The positive bounds `MA,MB` give the explicit time
`T = min {T₀, bx/(2 MB), bc/(L₀ MA), bJ/MA}`, depending only on the data horizon, initial
thickness, bounds, and deviations. The solution is unique within the continuous box on
the solution rectangle; extensions outside the rectangle are not compared.

Source: a generalized form of Theorem 1 (Appendix A) of J. Vincent, A. Tenore,
M. R. Mattei, and L. Frunzo, "Modelling plasmid-mediated horizontal gene transfer in
biofilms", Bulletin of Mathematical Biology 86 (2024), 63,
https://doi.org/10.1007/s11538-024-01289-x. The source assumes its integrands bounded
and Lipschitz in their pointwise arguments, with per-species deviations `h_{f,i}`,
bounds `M_i = max(M_{F,i}, L₀ M_{I,i})`, `h_{s,j} = M_{s,j} L₀²` and `L₀` small;
the general operator `R`, the profile conditions, the smallness conditions and the
common bounds here are this statement's own. -/
public theorem_wanted free_boundary_biofilm_local_existsUnique
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (L₀ T₀ bc bJ bx bs gmin MA MB MS KA KB KS : ℝ)
    (hL₀ : 0 < L₀) (hT₀ : 0 < T₀)
    (hdev : 0 < bc ∧ 0 < bJ ∧ 0 < bx ∧ 0 < bs)
    (hgmin : 0 < gmin)
    (hconstants : 0 < MA ∧ 0 < MB ∧ 0 ≤ MS ∧ 0 ≤ KA ∧ 0 ≤ KB ∧ 0 ≤ KS)
    (hsmall : L₀ ^ 2 * MS / 2 ≤ bs ∧ L₀ ^ 2 * KS < 1)
    (rM : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (rS : (Fin n → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (R : ℝ → ℝ → (ℝ → State n m) → Fin n → ℝ)
    (D : Fin m → ℝ) (hD : ∀ j, 0 < D j)
    (f₀ : ℝ → Fin n → ℝ) (Sstar : ℝ → Fin m → ℝ)
    (hf₀ : ContinuousOn f₀ (Set.Icc 0 L₀))
    (hsimplex : ∀ a ∈ Set.Icc 0 L₀, (∀ i, 0 ≤ f₀ a i) ∧ ∑ i, f₀ a i = 1)
    (hSstar : ContinuousOn Sstar (Set.Icc 0 T₀))
    (hboundary : ∀ t ∈ Set.Icc 0 T₀, ∀ j, 0 < Sstar t j)
    (hconversion : ∀ a ∈ Set.Icc 0 L₀, ∀ t ∈ Set.Icc 0 T₀,
      ∀ v : ℝ → State n m, ∑ i, R a t v i = 0)
    (hregularity : ∀ τ ∈ Set.Icc 0 T₀, ∀ F : Field n m,
      Admissible L₀ τ bc bJ bx bs f₀ Sstar F → ContinuousRates L₀ τ rM rS R D F)
    (hbounds : ∀ τ ∈ Set.Icc 0 T₀, ∀ F : Field n m,
      Admissible L₀ τ bc bJ bx bs f₀ Sstar F →
      ∀ t ∈ Set.Icc 0 τ, ∀ a ∈ Set.Icc 0 L₀,
        gmin ≤ totalGrowth rM (F (a, t)) ∧ |growthFlux rM F a t| ≤ MA ∧
        (∀ i, |fractionRate rM R F a t i| ≤ MB) ∧
        (∀ b ∈ Set.Icc 0 L₀, ∀ j, |substrateKernel rS D F a b t j| ≤ MS))
    (hlipschitz : ∀ τ ∈ Set.Icc 0 T₀, ∀ F H : Field n m,
      Admissible L₀ τ bc bJ bx bs f₀ Sstar F →
      Admissible L₀ τ bc bJ bx bs f₀ Sstar H →
      ∀ t ∈ Set.Icc 0 τ, ∀ ε : ℝ, 0 ≤ ε →
      (∀ a ∈ Set.Icc 0 L₀, dist (F (a, t)) (H (a, t)) ≤ ε) →
      ∀ a ∈ Set.Icc 0 L₀,
        |growthFlux rM F a t - growthFlux rM H a t| ≤ KA * ε ∧
        (∀ i, |fractionRate rM R F a t i - fractionRate rM R H a t i| ≤ KB * ε) ∧
        (∀ b ∈ Set.Icc 0 L₀, ∀ j,
          |substrateKernel rS D F a b t j - substrateKernel rS D H a b t j| ≤ KS * ε)) :
    let T := lifespan L₀ T₀ bc bJ bx MA MB
    0 < T ∧ T ≤ T₀ ∧
    ∃ F : Field n m,
      Admissible L₀ T bc bJ bx bs f₀ Sstar F ∧
      IntegralSolution L₀ T rM rS R D f₀ Sstar F ∧
      (∀ p ∈ rectangle L₀ T,
        HasDerivWithinAt (fun a => (F (a, p.2)).1) (F p).2.1 (Set.Icc 0 L₀) p.1 ∧
        HasDerivWithinAt (fun t => (F (p.1, t)).1)
          (∫ a in (0 : ℝ)..p.1, growthFlux rM F a p.2) (Set.Icc 0 T) p.2) ∧
      ∀ H : Field n m,
        Admissible L₀ T bc bJ bx bs f₀ Sstar H →
        IntegralSolution L₀ T rM rS R D f₀ Sstar H →
        Set.EqOn H F (rectangle L₀ T)

end WantedExt.Biology.FreeBoundaryBiofilmWanted
