/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs
public import MathlibExt.LinearAlgebra.ThreeDVar

/-!
# Strong-constraint four-dimensional variational objective
-/

@[expose] public section

open Matrix
open scoped BigOperators NNReal

namespace MathlibExt.EarthScience.StrongConstraintFourDVarWanted

/-- The **strong-constraint four-dimensional variational (4D-Var) cost functional**
is the function `J : (Fin n → ℝ) → ℝ≥0` defined by
`J(x₀) = (1/2) (x₀ - xb)ᵀ B⁻¹ (x₀ - xb)
       + (1/2) ∑ k = 0, …, K, (yₖ - Hₖ(xₖ))ᵀ Rₖ⁻¹ (yₖ - Hₖ(xₖ))`,
where `x₀` generates the exact deterministic trajectory `xₖ₊₁ = Mₖ(xₖ)`.
Here `Fin.induction x₀ M` generates the `K + 1` states using exactly `K` forecast
transitions. Observation dimensions `m k` may vary with time, `B` and each `R k`
are symmetric positive definite, and `M` and `H` are arbitrary functions.

Sources: O. Talagrand and P. Courtier (1987), Section 2,
https://doi.org/10.1002/qj.49711347812;
K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3,
https://doi.org/10.1007/978-3-319-20325-6;
M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2,
https://doi.org/10.1137/1.9781611974546. -/
def_wanted strongConstraintFourDVarCost
    (n K : ℕ) (m : Fin (K + 1) → ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (R : (k : Fin (K + 1)) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (xb : Fin n → ℝ) (y : (k : Fin (K + 1)) → Fin (m k) → ℝ)
    (M : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (k : Fin (K + 1)) → (Fin n → ℝ) → (Fin (m k) → ℝ))
    (hB : B.PosDef) (hR : ∀ k : Fin (K + 1), (R k).PosDef) :
    {J : (Fin n → ℝ) → ℝ≥0 // ∀ x₀ : Fin n → ℝ,
      let x : Fin (K + 1) → (Fin n → ℝ) := Fin.induction x₀ M
      (J x₀ : ℝ) =
        (1 / 2 : ℝ) * ((x₀ - xb) ⬝ᵥ (B⁻¹ *ᵥ (x₀ - xb))) +
        (1 / 2 : ℝ) * ∑ k : Fin (K + 1),
          (y k - H k (x k)) ⬝ᵥ ((R k)⁻¹ *ᵥ (y k - H k (x k)))}

/-- **Strong-constraint 4D-Var with one observation time is 3D-Var.** With `K = 0` and a linear
observation operator, `H 0 x = Hm *ᵥ x` for a matrix `Hm`, every `J` satisfying the defining
equation of the strong-constraint 4D-Var cost (`strongConstraintFourDVarCost`) equals the
3D-Var cost: `J x₀ = MathlibExt.LinearAlgebra.ThreeDVar.Cost B (R 0) Hm xb (y 0) x₀` for every
`x₀`.

Sources: O. Talagrand and P. Courtier (1987), Section 2,
https://doi.org/10.1002/qj.49711347812;
K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3,
https://doi.org/10.1007/978-3-319-20325-6;
M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2,
https://doi.org/10.1137/1.9781611974546. -/
theorem_wanted strongConstraintFourDVarCost_zero_eq_threeDVarCost
    (n : ℕ) (m : Fin (0 + 1) → ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (R : (k : Fin (0 + 1)) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (xb : Fin n → ℝ) (y : (k : Fin (0 + 1)) → Fin (m k) → ℝ)
    (M : Fin 0 → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (k : Fin (0 + 1)) → (Fin n → ℝ) → (Fin (m k) → ℝ))
    (hB : B.PosDef) (hR : ∀ k : Fin (0 + 1), (R k).PosDef)
    (Hm : Matrix (Fin (m 0)) (Fin n) ℝ) (hH : ∀ x, H 0 x = Hm *ᵥ x)
    (J : (Fin n → ℝ) → ℝ≥0)
    (hJ : ∀ x₀ : Fin n → ℝ,
      let x : Fin (0 + 1) → (Fin n → ℝ) := Fin.induction x₀ M
      (J x₀ : ℝ) =
        (1 / 2 : ℝ) * ((x₀ - xb) ⬝ᵥ (B⁻¹ *ᵥ (x₀ - xb))) +
        (1 / 2 : ℝ) * ∑ k : Fin (0 + 1),
          (y k - H k (x k)) ⬝ᵥ ((R k)⁻¹ *ᵥ (y k - H k (x k))))
    (x₀ : Fin n → ℝ) :
    (J x₀ : ℝ) = MathlibExt.LinearAlgebra.ThreeDVar.Cost B (R 0) Hm xb (y 0) x₀

end MathlibExt.EarthScience.StrongConstraintFourDVarWanted
