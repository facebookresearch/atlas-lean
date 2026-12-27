/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Strain invariants of a fibre-reinforced solid -/

@[expose] public section

namespace WantedExt.Biology.FibreReinforcedStrainInvariantsWanted

open Matrix

/-- The right Cauchy–Green tensor `C = Fᵀ F` of a deformation gradient `F`, a real `3 × 3`
matrix.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562. -/
def rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fᵀ * F

/-- The left Cauchy–Green tensor `B = F Fᵀ` of a deformation gradient `F`, a real `3 × 3`
matrix.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 563, after equation (22). -/
def leftCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  F * Fᵀ

/-- The first invariant `I₁ = tr C` of a `3 × 3` tensor `C`, here the right Cauchy–Green
tensor.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equation (9). -/
def I₁ (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  C.trace

/-- The second invariant `I₂ = (I₁² - tr (C ^ 2)) / 2` of a `3 × 3` tensor `C`, here the right
Cauchy–Green tensor.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equation (9). -/
noncomputable def I₂ (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (I₁ C ^ 2 - (C * C).trace) / 2

/-- The fibre invariant `I₄ = M ⬝ᵥ (C *ᵥ M)` of a `3 × 3` tensor `C`, here the right
Cauchy–Green tensor, for the fibre direction `M`, a unit vector in the reference
configuration.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equation (9). -/
def I₄ (C : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) : ℝ :=
  M ⬝ᵥ (C *ᵥ M)

/-- The fibre invariant `I₅ = M ⬝ᵥ ((C * C) *ᵥ M)` of a `3 × 3` tensor `C`, here the right
Cauchy–Green tensor, for the fibre direction `M`, a unit vector in the reference
configuration.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equation (9). -/
def I₅ (C : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) : ℝ :=
  M ⬝ᵥ ((C * C) *ᵥ M)

/-- The double contraction `A : B = ∑ i, ∑ j, A i j * B i j` of two `3 × 3` tensors. -/
def doubleContraction (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- The fibre invariant `I₄ᵢ = C : (a₀ᵢ ⊗ a₀ᵢ)` of a `3 × 3` tensor `C`, here the right
Cauchy–Green tensor, for a family of fibres with reference mean direction `a₀`, where
`a₀ ⊗ a₀` is `Matrix.vecMulVec a₀ a₀`.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 563, equation (21). -/
def fibreFamilyI₄ (C : Matrix (Fin 3) (Fin 3) ℝ) (a₀ : Fin 3 → ℝ) : ℝ :=
  doubleContraction C (vecMulVec a₀ a₀)

/-- The isochoric (distortional) part `F̄ = J ^ (-1 / 3) • F` of a deformation gradient `F` with
`J = det F`, for `J > 0`.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, the split `F = J ^ (1 / 3) F̄`. -/
noncomputable def isochoricPart (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (F.det) ^ (-(1 : ℝ) / 3) • F

/-- The modified right Cauchy–Green tensor `C̄ = J ^ (-2 / 3) • C` with `J = det F`, for `J > 0`.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equations (10). -/
noncomputable def isochoricRightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (F.det) ^ (-(2 : ℝ) / 3) • rightCauchyGreen F

/-- The modified invariant `Ī₁ = J ^ (-2 / 3) * I₁` with `J = det F`, for `J > 0`.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equations (10). -/
noncomputable def isochoricI₁ (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (F.det) ^ (-(2 : ℝ) / 3) * I₁ (rightCauchyGreen F)

/-- The modified fibre invariant `Ī₄ᵢ = J ^ (-2 / 3) * I₄ᵢ` with `J = det F`, for `J > 0`,
for a family of fibres with reference mean direction `a₀`.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, equations (10). -/
noncomputable def isochoricFibreFamilyI₄ (F : Matrix (Fin 3) (Fin 3) ℝ) (a₀ : Fin 3 → ℝ) : ℝ :=
  (F.det) ^ (-(2 : ℝ) / 3) * fibreFamilyI₄ (rightCauchyGreen F) a₀

/-- The isochoric part `F̄ = J ^ (-1 / 3) • F` of a deformation gradient `F` with
`J = det F > 0` has determinant one.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 562, the split `F = J ^ (1 / 3) F̄`
with `det F̄ = 1`. -/
public theorem_wanted det_isochoricPart (F : Matrix (Fin 3) (Fin 3) ℝ) (hJ : 0 < F.det) :
    (isochoricPart F).det = 1

/-- For `m = F *ᵥ M`, the invariant `I₄ = M ⬝ᵥ (C *ᵥ M)` of the right Cauchy–Green tensor
`C = Fᵀ F` equals `m ⬝ᵥ m`, the square of the stretch in the direction `M` when `M` is a unit
vector.

Source: G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous
solids", European Journal of Mechanics A/Solids 49 (2015), 561–569,
https://doi.org/10.1016/j.euromechsol.2014.09.005, p. 563: the square of the stretch in a
direction `N` is `n ⬝ n = N ⬝ (C N)` with `n = F N`. -/
public theorem_wanted I₄_eq_dotProduct (F : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) :
    I₄ (rightCauchyGreen F) M = (F *ᵥ M) ⬝ᵥ (F *ᵥ M)

end WantedExt.Biology.FibreReinforcedStrainInvariantsWanted
