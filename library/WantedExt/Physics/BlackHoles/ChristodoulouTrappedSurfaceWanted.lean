/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Christodoulou's trapped surface formation in vacuum

Coordinates `x = (u, ỹ)` with `ỹ ∈ ℝ³`: the double null foliation has optical functions `u` and
`v = |ỹ| - r₀`, the sphere `S_{u,v}` being `{u} × {|ỹ| = r₀ + v}` with angular point
`ω = ỹ/|ỹ|`. This chart is smooth on the whole slab (no polar singularities). Data on the
outgoing null hypersurface `H₀ = {u = 0}` are its degenerate induced metric `γH(ỹ)`, a symmetric
`3 × 3` matrix with kernel spanned by `ω` and positive on `ω^⊥`; on the incoming cone
`{v = 0}` the data are those of Minkowski space.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The radial unit direction `ω = ỹ / |ỹ|` of `ỹ ∈ ℝ³ \ {0}`. -/
def bhRadialDir (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (bhEuclidRadius y)⁻¹ • y

/-- The directional derivative `D_X f (y) = Df(y)(X y)` of `f` along a vector field `X`. -/
def bhDirDeriv {n : ℕ} (X : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    ℝ :=
  fderiv ℝ f y (X y)

/-- The iterated derivative `D_{X₁} ⋯ D_{X_k} f` along a list of vector fields. -/
def bhIterDirDeriv {n : ℕ} : List ((Fin n → ℝ) → Fin n → ℝ) → ((Fin n → ℝ) → ℝ) →
    (Fin n → ℝ) → ℝ
  | [], f => f
  | X :: Xs, f => bhDirDeriv X (bhIterDirDeriv Xs f)

/-- The rotation field `Ω_{ab} = ỹ_a ∂_b - ỹ_b ∂_a` on `ℝ³`, tangent to the spheres `|ỹ| = c`;
the three of them span every tangent space of the spheres and generate their angular
derivatives. -/
def bhRotationField (a b : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  y a • Pi.single b 1 - y b • Pi.single a 1

/-- The inverse `γH⁺ = (γH + ωωᵀ)⁻¹ - ωωᵀ` of a degenerate sphere metric `γH` on the tangent
space `ω^⊥` of the sphere through `ỹ`. -/
def bhSphereInverse (γH : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (γH + Matrix.vecMulVec (bhRadialDir y) (bhRadialDir y))⁻¹ -
    Matrix.vecMulVec (bhRadialDir y) (bhRadialDir y)

/-- The outgoing null second fundamental form `χ = ½ 𝓛_L γH` of the spheres of `H₀`, with
`L = ω · ∇_ỹ` the generator field (in the gauge `Ω = 1`, `b = 0` on `H₀`):
`χᵢⱼ = ½ (Lᵏ ∂ₖ γHᵢⱼ + γHₖⱼ ∂ᵢ Lᵏ + γHᵢₖ ∂ⱼ Lᵏ)`. -/
def bhNullSecondFF (γH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 / 2) * bhLieDerivTensor γH bhRadialDir y i j

/-- The shear `χ̂ = χ - ½ (tr χ) γH`, the trace-free part of `χ`, with `tr χ = (γH⁺)ⁱʲ χᵢⱼ`. -/
def bhShear (γH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  bhNullSecondFF γH y - ((1 / 2) * ∑ i, ∑ j, bhSphereInverse (γH y) y i j *
    bhNullSecondFF γH y i j) • γH y

/-- The squared norm `|χ̂|² = (γH⁺)ⁱᵃ (γH⁺)ʲᵇ χ̂ᵢⱼ χ̂ₐᵦ` of the shear. -/
def bhShearNormSq (γH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, bhSphereInverse (γH y) y i a * bhSphereInverse (γH y) y j b *
    bhShear γH y i j * bhShear γH y a b

/-- The Minkowski metric in the double null chart `x = (u, ỹ)`, where `t = u + v`,
`r = r₀ + v - u`, `v = |ỹ| - r₀`, angular point `ω = ỹ/|ỹ|`:
`η = -4 du dv + (r₀ + v - u)² |dω|²`, with `dv = ω · dỹ` and
`|dω|² = |ỹ|⁻² (|dỹ|² - (ω · dỹ)²)`. -/
def bhMinkowskiDoubleNull (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let y : Fin 3 → ℝ := ![x 1, x 2, x 3]
  let ρ := bhEuclidRadius y
  let dir := bhRadialDir y
  let rr := ρ - x 0
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) 0 (fun b => -2 * dir b) j)
      (fun a => Fin.cases (motive := fun _ => ℝ) (-2 * dir a)
        (fun b => (rr / ρ) ^ 2 * ((if a = b then (1 : ℝ) else 0) - dir a * dir b)) j) i

/-- The expansion of the null hypersurfaces `{f = c}` through the codimension-two surfaces
`{u = c₁, v = c₂}`: `θ_f = -qⁱʲ ∇ᵢ∇ⱼ f`, the expansion of the future null normal `-∇f`, where
`qⁱʲ = gⁱʲ - (Lⁱ L̲ʲ + L̲ⁱ Lʲ) / g(L, L̲)` with `L = ∇u`, `L̲ = ∇v` is the inverse induced
metric. -/
def bhDoubleNullExpansion (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (u v f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let L := (g x)⁻¹ *ᵥ bhGrad u x
  let Lb := (g x)⁻¹ *ᵥ bhGrad v x
  let q := (g x)⁻¹ -
    (Matrix.toBilin' (g x) L Lb)⁻¹ • (Matrix.vecMulVec L Lb + Matrix.vecMulVec Lb L)
  (-1 : ℝ) * ∑ i, ∑ j, q i j * bhCoordHessian g f x i j

/-- **Christodoulou's trapped surface formation (Christodoulou 2009; Klainerman–Rodnianski
2012).** Let `r₀ > 0` and `u_* ∈ (0, r₀)`. There are a number `N₀` of derivatives and a threshold
below `2/r₀` such that for every `C` and every `M_*` above the threshold there is `δ₀ > 0` with the
following property. For every `δ ∈ (0, δ₀)` and all data `γH` on `H₀ = {u = 0, r₀ ≤ |ỹ| ≤ r₀ + δ}`
that equal the flat metric `1 - ωωᵀ` of the spheres on an inner collar `{r₀ - η < |ỹ| ≤ r₀}`, are
degenerate exactly along `ω`, and satisfy the Raychaudhuri constraint
`∂_v tr χ + ½ (tr χ)² + |χ̂|² = 0`, the short-pulse bounds `|(δ∂_v)^j Ω^k χ̂| ≤ C δ^{-1/2}` for
`j + k ≤ N₀` (rotation fields `Ω_{ab}`) and `inf_ω ∫_0^δ |χ̂|²(v, ω) dv ≥ M_*`: the vacuum
development exists on the whole slab `{0 ≤ u ≤ u_*, 0 ≤ v ≤ δ}`, i.e. there is a smooth Ricci-flat
metric `g` there for which `u` and `v` are optical functions (`g⁻¹(du, du) = g⁻¹(dv, dv) = 0`),
equal to Minkowski on `{v = 0}` and inducing `γH` on `H₀`, and the sphere `S_{u_*, δ}` is a closed
trapped surface: both null expansions are negative. If moreover `∫_0^δ |χ̂|² dv < 2/(r₀ + δ)` for
every `ω`, no sphere of the initial foliation of `H₀` is trapped (its outgoing expansion stays
positive), so the trapped surface forms dynamically.

Sources: D. Christodoulou, *The Formation of Black Holes in General Relativity*, EMS Monographs
in Mathematics, 2009; S. Klainerman and I. Rodnianski, On the formation of trapped surfaces,
Acta Math. 208 (2012), 211–333; M. Dafermos, Séminaire Bourbaki Exp. 1051, Astérisque 352
(2013), 243–313. -/
public theorem_wanted christodoulou_trapped_surface_formation (r₀ uS : ℝ) (hr₀ : 0 < r₀)
    (huS : uS ∈ Ioo 0 r₀) :
    ∃ (N₀ : ℕ) (Mthr : ℝ), Mthr < 2 / r₀ ∧ ∀ (C MS : ℝ), Mthr < MS → ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∀ γH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      let shell : Set (Fin 3 → ℝ) := {y | r₀ ≤ bhEuclidRadius y ∧ bhEuclidRadius y ≤ r₀ + δ}
      let rot : List ((Fin 3 → ℝ) → Fin 3 → ℝ) :=
        [bhRotationField 0 1, bhRotationField 1 2, bhRotationField 2 0, fun y => δ • bhRadialDir y]
      (∃ O, IsOpen O ∧ shell ⊆ O ∧ ∀ i j, ContDiffOn ℝ ∞ (fun y => γH y i j) O) →
      (∀ y ∈ shell, (γH y)ᵀ = γH y ∧ γH y *ᵥ bhRadialDir y = 0 ∧
        ∀ w : Fin 3 → ℝ, w ≠ 0 → ∑ i, w i * bhRadialDir y i = 0 → 0 < Matrix.toBilin' (γH y) w w) →
      (∃ η > 0, ∀ y, r₀ - η < bhEuclidRadius y → bhEuclidRadius y ≤ r₀ →
        γH y = (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          Matrix.vecMulVec (bhRadialDir y) (bhRadialDir y)) →
      (∀ y ∈ shell, let trχ : (Fin 3 → ℝ) → ℝ := fun z => ∑ i, ∑ j,
          bhSphereInverse (γH z) z i j * bhNullSecondFF γH z i j
        bhDirDeriv bhRadialDir trχ y + (1 / 2) * trχ y ^ 2 + bhShearNormSq γH y = 0) →
      (∀ ops : List ((Fin 3 → ℝ) → Fin 3 → ℝ), (∀ X ∈ ops, X ∈ rot) → ops.length ≤ N₀ →
        ∀ y ∈ shell, ∀ i j, |bhIterDirDeriv ops (fun z => bhShear γH z i j) y| ≤ C / √δ) →
      (∀ dir : Fin 3 → ℝ, bhEuclidRadius dir = 1 →
        MS ≤ ∫ v in (0 : ℝ)..δ, bhShearNormSq γH ((r₀ + v) • dir)) →
      ∃ g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        let u : (Fin 4 → ℝ) → ℝ := fun x => x 0
        let v : (Fin 4 → ℝ) → ℝ := fun x => bhEuclidRadius ![x 1, x 2, x 3] - r₀
        let slab : Set (Fin 4 → ℝ) := {x | 0 ≤ u x ∧ u x ≤ uS ∧ 0 ≤ v x ∧ v x ≤ δ}
        (∃ O, slab ⊆ O ∧ bhIsSmoothLorentzianOn g O) ∧
        (∀ x ∈ slab, ∀ i j, KaluzaKlein.ricci g x i j = 0) ∧
        (∀ x ∈ slab, Matrix.toBilin' (g x)⁻¹ (bhGrad u x) (bhGrad u x) = 0 ∧
          Matrix.toBilin' (g x)⁻¹ (bhGrad v x) (bhGrad v x) = 0) ∧
        (∀ x ∈ slab, v x = 0 → g x = bhMinkowskiDoubleNull x) ∧
        (∀ x ∈ slab, u x = 0 → ∀ i j : Fin 3, g x i.succ j.succ = γH ![x 1, x 2, x 3] i j) ∧
        (∀ x ∈ slab, u x = uS → v x = δ →
          bhDoubleNullExpansion g u v u x < 0 ∧ bhDoubleNullExpansion g u v v x < 0) ∧
        ((∀ dir : Fin 3 → ℝ, bhEuclidRadius dir = 1 →
            ∫ v in (0 : ℝ)..δ, bhShearNormSq γH ((r₀ + v) • dir) < 2 / (r₀ + δ)) →
          ∀ x ∈ slab, u x = 0 → 0 < bhDoubleNullExpansion g u v u x)

end WantedExt.Physics.BlackHoles
