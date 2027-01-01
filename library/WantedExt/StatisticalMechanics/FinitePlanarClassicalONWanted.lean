/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteKernelLearner
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WantedExt.StatisticalMechanics

open MathlibExt.Probability.FiniteKernelLearner (UnitSphere)

theorem classicalONSpinPair_symmetric (n : ℕ) (V : Finset (ℤ × ℤ))
    (σ : ↥V → ↥(UnitSphere n)) :
    ∀ u v : ↥V, inner ℝ (σ u).val (σ v).val = inner ℝ (σ v).val (σ u).val :=
  fun u v => real_inner_comm (σ v).val (σ u).val

/-- **The finite planar classical O(n) spin model.** For a natural number `n ≥ 1`, a finite
vertex set `V ⊆ ℤ²`, unordered nearest-neighbor edges `E`, and nonnegative couplings `J_e`,
configurations are `σ ∈ (𝕊^{n-1})^V` in standard Euclidean space. The reference measure `dσ`
is the product of uniform sphere probability measures; each sphere measure is Euclidean
surface measure normalized by its total mass. An edge is nearest-neighbor precisely when
`|u₁ - v₁| + |u₂ - v₂| = 1`.

The model consists of the probability law `μ` and its correlations `ρ`, defined by
`dμ(σ) = Z⁻¹ exp(∑ {u,v} ∈ E, J_{ {u,v} } ⟪σ_u, σ_v⟫) dσ`,
`Z = ∫ exp(∑ {u,v} ∈ E, J_{ {u,v} } ⟪σ_u, σ_v⟫) dσ`, and
`ρ_{x,y} = ∫ ⟪σ_x, σ_y⟫ dμ(σ)`. The sum counts each unordered edge once.

Source: R. Peled and Y. Spinka, *Lectures on the spin and loop O(n) models*,
arXiv:1708.00058v3 (2019), §§2.1 and 2.3, equations (1) and (9),
https://arxiv.org/abs/1708.00058v3; published in *Sojourns in Probability Theory and
Statistical Physics – I* (2019), 246–320,
https://doi.org/10.1007/978-981-15-0294-1_10. -/
def_wanted classicalONSpinModel (n : ℕ) (hn : 1 ≤ n) (V : Finset (ℤ × ℤ))
    (E : Finset (Sym2 ↥V))
    (hE : ∀ u v : ↥V, s(u, v) ∈ E →
      |u.val.1 - v.val.1| + |u.val.2 - v.val.2| = 1)
    (J : ↥E → ℝ) (hJ : ∀ e : ↥E, 0 ≤ J e) :
    let surface : Measure (↥(UnitSphere n)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let uniform : Measure (↥(UnitSphere n)) := (surface Set.univ)⁻¹ • surface
    let dσ : Measure (↥V → ↥(UnitSphere n)) := Measure.pi (fun _ : ↥V => uniform)
    let interaction : (↥V → ↥(UnitSphere n)) → ℝ := fun σ =>
      ∑ e : ↥E, J e * Sym2.lift
        ⟨fun u v : ↥V => inner ℝ (σ u).val (σ v).val,
          classicalONSpinPair_symmetric n V σ⟩ e.val
    let Z : ℝ := ∫ σ, Real.exp (interaction σ) ∂dσ
    {model : ProbabilityMeasure (↥V → ↥(UnitSphere n)) × (↥V → ↥V → ℝ) //
      (model.1 : Measure (↥V → ↥(UnitSphere n))) =
        dσ.withDensity (fun σ => ENNReal.ofReal (Real.exp (interaction σ) / Z)) ∧
      ∀ x y : ↥V, model.2 x y =
        ∫ σ, inner ℝ (σ x).val (σ y).val
          ∂(model.1 : Measure (↥V → ↥(UnitSphere n)))}

end WantedExt.StatisticalMechanics
