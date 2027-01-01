/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open scoped BigOperators Pointwise

namespace WantedExt.GraphTheory.SL2RandomWalkNonconcentration

/-- A subgroup of `SL₂(ℤ)` is Zariski dense if every rational polynomial in the matrix
entries vanishing on it vanishes on all of `SL₂(ℚ)`. -/
private def zariskiDense (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  ∀ P : MvPolynomial (Fin 2 × Fin 2) ℚ,
    (∀ γ : Γ, MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => ((γ.val.val ij.1 ij.2 : ℤ) : ℚ)) P = 0) →
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2) P = 0

/-- The pushforward to `SL₂(𝔽_p)` of the uniform probability measure on `S`: the weight of `x` is
`#{s ∈ S : s mod p = x} / |S|` (the zero function when `S` is empty). -/
private noncomputable def walkMeasure (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (p : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) → ℝ :=
  fun x => ((S.filter (fun s => Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) s =
    x)).card : ℝ) /
    (S.card : ℝ)

/-- Convolution powers of a real-valued function `μ` on a finite group: `μ^{*0} = δ₁`, the
indicator of the identity, and `μ^{*(k+1)}(x) = ∑_y μ^{*k}(y) μ(y⁻¹ x)`. -/
private noncomputable def convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G] (μ : G → ℝ) :
    ℕ → G → ℝ
  | 0 => fun x => if x = 1 then 1 else 0
  | k + 1 => fun x => ∑ y : G, convPow μ k y * μ (y⁻¹ * x)

open Classical in
/-- Mass assigned by `μ` to the left coset `g * H`, as a sum over `H`. -/
private noncomputable def cosetMass {G : Type*} [Group G] [Fintype G] (μ : G → ℝ)
    (H : Subgroup G) (g : G) : ℝ :=
  ∑ h : H, μ (g * h)

/-- The `ℓ²`-norm `‖μ‖₂ = √(∑_x μ(x)²)` of a real-valued function `μ` on a finite group. -/
private noncomputable def l2norm {G : Type*} [Group G] [Fintype G] (μ : G → ℝ) : ℝ :=
  Real.sqrt (∑ x : G, μ x ^ 2)

/-- Non-concentration of the `k`-step random walk on proper subgroups of `SL₂(𝔽_p)`: for a
finite symmetric `S ⊆ SL₂(ℤ)` generating a Zariski-dense subgroup, there are `c₁, κ > 0`
depending on `S` such that for every sufficiently large prime `p`, with `k = ⌊c₁ log p⌋`,
every coset of every proper subgroup gets mass at most `p ^ (-κ)` and the `ℓ²`-norm is at
most `p ^ (-κ)`. Nonemptiness of `S` is supplied as a standard source-backed hypothesis.

Source: J. Bourgain and A. Gamburd, Uniform expansion bounds for Cayley graphs of
`SL₂(𝔽_p)`, Ann. of Math. 167(2) (2008), 625–642, §3, Proposition 1,
https://doi.org/10.4007/annals.2008.167.625. -/
public theorem_wanted sl2RandomWalkNonconcentration
    (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hSsymm : S⁻¹ = S) (hSnonempty : S.Nonempty)
    (hSzar : zariskiDense (Subgroup.closure (S : Set _))) :
    ∃ c₁ κ : ℝ, 0 < c₁ ∧ 0 < κ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)], p₀ ≤ p →
      let k := Nat.floor (c₁ * Real.log (p : ℝ))
      (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)), H ≠ ⊤ →
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
          cosetMass (convPow (walkMeasure S p) k) H g ≤ Real.rpow (p : ℝ) (-κ)) ∧
      l2norm (convPow (walkMeasure S p) k) ≤ Real.rpow (p : ℝ) (-κ)

end WantedExt.GraphTheory.SL2RandomWalkNonconcentration
