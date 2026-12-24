/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cycle maps, fixed points and passage times of Glass networks

A *Glass network* on a finite set `ι` of variables is the system `ẏᵢ = -yᵢ + Fᵢ(ỹ)`, where
`ỹᵢ ∈ {0, 1}` records whether `yᵢ > 0` (`threshold`, `field`). It is *Boolean* when every value
`Fᵢ(ỹ)` is `1` or `-1` (`IsBoolean`). Condition 1 asks `Fᵢ(ỹ) ≠ 0` (`InputsNonzero`) and
Condition 2 that `Fᵢ` does not depend on `ỹᵢ` (`NoSelfInput`).

## Passage through an orthant

In the open orthant with sign pattern `s` (`orthant`) the system reads `ẏ = -y + f` with the focal
point `f = F s`, and `t ↦ f + e^{-t} (y - f)` (`orthantFlow`) solves `ẏ = -y + f`
(`hasDerivAt_orthantFlow`). Let `F` satisfy Condition 1, let `y` lie on the closure of the orthant
of `s` with `fᵢ` of sign `sᵢ` at every coordinate where `yᵢ = 0`, let `yⱼ / fⱼ < 0`, and let
`yᵢ / fᵢ ≤ yⱼ / fⱼ` whenever `yᵢ / fᵢ < 0`. Then the motion stays in the open orthant, where it
solves the network's equation, until the time `log (1 - yⱼ / fⱼ)` (`passageTime`), at which it is
at `boundaryMap f j y = B y / (1 + ⟨ψ, y⟩)` with `B = I - f eⱼᵀ / fⱼ` and `ψ = -eⱼ / fⱼ`
(`passage`, `boundaryMatrix`, `boundaryCovector`). Under Condition 2, the `j`-th focal coordinate
of the orthant across the wall `yⱼ = 0` is positive exactly when `yⱼ > 0` on that orthant
(`enters_flip`).

## Fractional-linear maps

* `fracLinear_smul_eq_smul`, `iterate_fracLinear_smul`, `fracLinear_mem_map`: the
  fractional-linear map `y ↦ A y / (1 + ⟨φ, y⟩)` (`fracLinear`) sends points of a common ray through
  the origin to points of a common ray, also under iteration, while the denominators
  `1 + ⟨φ, ·⟩` are positive, and it sends a linear subspace `V` into its image `A(V)`;
* `hasEigenvector_of_fracLinear_eq_self`, `fracLinear_eigenFixedPoint`,
  `eq_eigenFixedPoint_of_mem_span`, `eq_zero_of_mem_span_of_eigenvalue_one`: a nonzero fixed point
  `y` is an eigenvector of `A` with eigenvalue `1 + ⟨φ, y⟩`; for an eigenvector `v` with eigenvalue
  `μ` and `⟨φ, v⟩ ≠ 0`, every nonzero fixed point on the span of `v` equals
  `((μ - 1) / ⟨φ, v⟩) • v`, that point is a fixed point when `μ ≠ 0`, and for `μ = 1` the only
  fixed point on the span of `v` is `0`.

## Cycle maps

A list `L` of steps (a focal point and the variable switching at it) gives the composite
`cycleMap L` of the boundary maps. Along an orbit that crosses every wall (`CrossesWalls`):

* `cycleMap_eq_fracLinear`: the composite is the fractional-linear map of `cycleMatrix L` and
  `cycleCovector L`;
* `one_lt_one_add_cycleCovector_dotProduct`: for nonempty `L` its denominator exceeds `1`;
* `cycleTime_eq_log`: the passage times add up to `log (1 + ⟨φ, y⟩)`;
* `CrossesWalls.smul`: positive multiples of the starting point cross every wall too, and their
  images are positive multiples of the image;
* `exitsFirst_iff_rowsNonneg`: for any sets `A` of variables attached to the steps, with `fᵢ ≠ 0`
  for every `i ∈ A`, the inequalities `xᵢ / fᵢ ≤ xⱼ / fⱼ` for `i ∈ A` at every step (`ExitsFirst`)
  hold iff the rows of the matrix `R` are nonnegative at the starting point (`RowsNonneg`);
* `wallMap_eq_fracLinear`: on the wall `yⱼ = 0`, the composite in the coordinates off `j`
  (`wallMap`) is the fractional-linear map of the matrix and covector with row and column `j`
  dropped (`reducedMatrix`, `reducedCovector`); when the last step switches `j` with `fⱼ ≠ 0`, the
  composite sends that wall into itself (`cycleMap_extendWall`).

## Fixed points of the wall map and passage times

For a nonempty list `L` of steps and points of the wall `yⱼ = 0` whose orbit crosses every wall:

* `hasEigenvector_of_wallMap_eq_self`: a nonzero fixed point of `wallMap L j` is an eigenvector of
  the reduced matrix with eigenvalue above `1`;
* `wallMap_eigenFixedPoint`: an eigenvector `v` of the reduced matrix with eigenvalue `μ > 1` gives
  the fixed point `((μ - 1) / ⟨φ, v⟩) • v` of `wallMap L j`, every nonzero fixed point on the span
  of `v` of the reduced fractional-linear map equals it, and the passage times along its orbit add
  up to `log μ`;
* `eq_zero_of_eigenvalue_one`: for an eigenvector `v` with eigenvalue `1`, the only fixed point on
  the span of `v` of the reduced fractional-linear map is `0`;
* `cycleTime_eq_log_eigenvalue`: the passage times along the orbit of a nonzero fixed point `u` of
  `wallMap L j` add up to `log (1 + ⟨φ, u⟩)`, where `1 + ⟨φ, u⟩` is its eigenvalue.

## References

* [R. Edwards, *Chaos in a continuous-time Boolean network*][edwards2019chaos]
-/

public noncomputable section

namespace Domains.Biology.Dynamics.GlassNetwork

open Matrix

variable {ι : Type*}

/-! ### Fractional-linear maps -/

section FractionalLinear

variable [Fintype ι]

/-- The fractional-linear map `y ↦ A y / (1 + ⟨φ, y⟩)` of a matrix `A` and a covector `φ`; its
value is `0` at points where `1 + ⟨φ, y⟩ = 0`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eqs. (4) and (5),
p. 3)][edwards2019chaos], where the boundary maps and the cycle maps have this form. -/
def fracLinear (A : Matrix ι ι ℝ) (φ y : ι → ℝ) : ι → ℝ :=
  (1 + φ ⬝ᵥ y)⁻¹ • (A *ᵥ y)

-- Unfolds `fracLinear`.
theorem fracLinear_apply (A : Matrix ι ι ℝ) (φ y : ι → ℝ) :
    fracLinear A φ y = (1 + φ ⬝ᵥ y)⁻¹ • (A *ᵥ y) := by
  rw [fracLinear]

/-- **Composition of fractional-linear maps.** If `1 + ⟨φ₁, y⟩ ≠ 0`, applying the fractional-linear
map of `(A₁, φ₁)` and then that of `(A₂, φ₂)` to `y` gives the value at `y` of the
fractional-linear map of `(A₂ A₁, φ₁ + φ₂ A₁)`, where `φ₂ A₁` is the row vector `φ₂` times `A₁`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3,
p. 3)][edwards2019chaos], which notes that the composite is again fractional-linear in the same
form; the matrix `A₂ A₁` and the covector `φ₁ + φ₂ A₁` are derived here. -/
theorem fracLinear_fracLinear {A₁ A₂ : Matrix ι ι ℝ} {φ₁ φ₂ y : ι → ℝ} (hy : 1 + φ₁ ⬝ᵥ y ≠ 0) :
    fracLinear A₂ φ₂ (fracLinear A₁ φ₁ y) = fracLinear (A₂ * A₁) (φ₁ + φ₂ ᵥ* A₁) y := by
  simp only [fracLinear_apply, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_smul,
    mulVec_mulVec, add_dotProduct, ← dotProduct_mulVec]
  congr 1
  rw [← mul_inv]
  congr 1
  field_simp
  ring

/-- **Denominators multiply under composition.** If `1 + ⟨φ₁, y⟩ ≠ 0`, then
`1 + ⟨φ₁ + φ₂ A₁, y⟩ = (1 + ⟨φ₁, y⟩) (1 + ⟨φ₂, z⟩)`, where `φ₂ A₁` is the row vector `φ₂` times
`A₁` and `z` is the image of `y` under the fractional-linear map of `(A₁, φ₁)`.

Source: derived here. -/
theorem one_add_dotProduct_comp {A₁ : Matrix ι ι ℝ} {φ₁ φ₂ y : ι → ℝ} (hy : 1 + φ₁ ⬝ᵥ y ≠ 0) :
    1 + (φ₁ + φ₂ ᵥ* A₁) ⬝ᵥ y = (1 + φ₁ ⬝ᵥ y) * (1 + φ₂ ⬝ᵥ fracLinear A₁ φ₁ y) := by
  simp only [fracLinear_apply, dotProduct_smul, smul_eq_mul, add_dotProduct, ← dotProduct_mulVec]
  field_simp
  ring

/-- **Multiples of a point.** The fractional-linear map of `(A, φ)` sends `c • y` to
`(c / (1 + c ⟨φ, y⟩)) • A y`, with `c / 0` read as `0`.

Source: derived here. -/
theorem fracLinear_smul (A : Matrix ι ι ℝ) (φ y : ι → ℝ) (c : ℝ) :
    fracLinear A φ (c • y) = (c / (1 + c * (φ ⬝ᵥ y))) • (A *ᵥ y) := by
  simp only [fracLinear_apply, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_smul,
    div_eq_inv_mul]

/-- **Rays go to rays.** If `0 < c` and the denominators `1 + ⟨φ, y⟩` and `1 + ⟨φ, c y⟩` are
positive, the image of `c • y` under the fractional-linear map of `(A, φ)` is a positive multiple of
the image of `y`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 1,
p. 3)][edwards2019chaos], stated there for the cycle map of Eq. (5); derived here for any
fractional-linear map at points with positive denominators. -/
theorem fracLinear_smul_eq_smul {A : Matrix ι ι ℝ} {φ y : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hy : 0 < 1 + φ ⬝ᵥ y) (hcy : 0 < 1 + φ ⬝ᵥ (c • y)) :
    ∃ d : ℝ, 0 < d ∧ fracLinear A φ (c • y) = d • fracLinear A φ y := by
  rw [dotProduct_smul, smul_eq_mul] at hcy
  refine ⟨c * (1 + φ ⬝ᵥ y) / (1 + c * (φ ⬝ᵥ y)), div_pos (mul_pos hc hy) hcy, ?_⟩
  rw [fracLinear_smul, fracLinear_apply, smul_smul]
  congr 1
  field_simp

/-- **Iterates of the points of a ray lie on one ray.** If `0 < c` and the denominators
`1 + ⟨φ, ·⟩` are positive at the first `k` iterates of `y` and of `c • y` under the
fractional-linear map of `(A, φ)`, the `k`-th iterate of `c • y` is a positive multiple of the
`k`-th iterate of `y`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 1,
p. 3)][edwards2019chaos], stated there for the cycle map of Eq. (5); derived here for any
fractional-linear map while the denominators are positive. -/
theorem iterate_fracLinear_smul {A : Matrix ι ι ℝ} {φ y : ι → ℝ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hy : ∀ m < k, 0 < 1 + φ ⬝ᵥ (fracLinear A φ)^[m] y)
    (hcy : ∀ m < k, 0 < 1 + φ ⬝ᵥ (fracLinear A φ)^[m] (c • y)) :
    ∃ d : ℝ, 0 < d ∧ (fracLinear A φ)^[k] (c • y) = d • (fracLinear A φ)^[k] y := by
  induction k with
  | zero => exact ⟨c, hc, rfl⟩
  | succ k ih =>
    obtain ⟨d, hd, hk⟩ := ih (fun m hm => hy m (by omega)) (fun m hm => hcy m (by omega))
    have hck := hcy k (by omega)
    rw [hk] at hck
    obtain ⟨d', hd', h'⟩ := fracLinear_smul_eq_smul hd (hy k (by omega)) hck
    refine ⟨d', hd', ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, h']

/-- **Linear subspaces go into linear subspaces.** The fractional-linear map of `(A, φ)` sends each
point of a linear subspace `V` into the image of `V` under `A`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 2,
p. 3)][edwards2019chaos], stated there for the cycle map of Eq. (5); derived here for any
fractional-linear map. -/
theorem fracLinear_mem_map {A : Matrix ι ι ℝ} {φ y : ι → ℝ} {V : Submodule ℝ (ι → ℝ)}
    (hy : y ∈ V) : fracLinear A φ y ∈ V.map A.mulVecLin := by
  rw [fracLinear_apply]
  refine Submodule.smul_mem _ _ ?_
  simpa using Submodule.mem_map_of_mem (f := A.mulVecLin) hy

/-- **Nonzero fixed points are eigenvectors.** A nonzero fixed point `y` of the fractional-linear
map of `(A, φ)` is an eigenvector of `A` with eigenvalue `1 + ⟨φ, y⟩`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4,
p. 4)][edwards2019chaos], stated there for the nonzero fixed points of the cycle map of Eq. (5)
in its returning cone `C`, with an eigenvalue above `1`; derived here for any fractional-linear
map. -/
theorem hasEigenvector_of_fracLinear_eq_self {A : Matrix ι ι ℝ} {φ y : ι → ℝ} (hy0 : y ≠ 0)
    (hy : fracLinear A φ y = y) : Module.End.HasEigenvector A.mulVecLin (1 + φ ⬝ᵥ y) y := by
  refine ⟨?_, hy0⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  rw [fracLinear_apply] at hy
  have hd : 1 + φ ⬝ᵥ y ≠ 0 := by
    intro hd
    rw [hd, inv_zero, zero_smul] at hy
    exact hy0 hy.symm
  calc A *ᵥ y = (1 + φ ⬝ᵥ y) • ((1 + φ ⬝ᵥ y)⁻¹ • (A *ᵥ y)) := by
        rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    _ = (1 + φ ⬝ᵥ y) • y := by rw [hy]

/-- **Eigenvectors give fixed points.** If `A v = μ v` with `μ ≠ 0` and `⟨φ, v⟩ ≠ 0`, then
`((μ - 1) / ⟨φ, v⟩) • v` is a fixed point of the fractional-linear map of `(A, φ)`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4 and
Eq. (7), p. 4)][edwards2019chaos], stated there for a real eigenvector `v` in the returning cone
`C` of the cycle map, with eigenvalue `λ > 1`; derived here for any fractional-linear map with
`μ ≠ 0` and `⟨φ, v⟩ ≠ 0`. -/
theorem fracLinear_eigenFixedPoint {A : Matrix ι ι ℝ} {φ v : ι → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v)
    (hμ : μ ≠ 0) (hφ : φ ⬝ᵥ v ≠ 0) :
    fracLinear A φ (((μ - 1) / (φ ⬝ᵥ v)) • v) = ((μ - 1) / (φ ⬝ᵥ v)) • v := by
  have h1 : 1 + (μ - 1) / (φ ⬝ᵥ v) * (φ ⬝ᵥ v) = μ := by
    rw [div_mul_cancel₀ _ hφ]
    ring
  rw [fracLinear_smul, hv, smul_smul, h1, div_mul_cancel₀ _ hμ]

/-- **Uniqueness on the span.** If `A v = μ v` and `⟨φ, v⟩ ≠ 0`, every nonzero fixed point of the
fractional-linear map of `(A, φ)` on the line spanned by `v` equals `((μ - 1) / ⟨φ, v⟩) • v`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4,
p. 4)][edwards2019chaos], stated there for a real eigenvector `v` in the returning cone `C` of the
cycle map, with eigenvalue `λ > 1`; derived here for any fractional-linear map with
`⟨φ, v⟩ ≠ 0`. -/
theorem eq_eigenFixedPoint_of_mem_span {A : Matrix ι ι ℝ} {φ v w : ι → ℝ} {μ : ℝ}
    (hv : A *ᵥ v = μ • v) (hφ : φ ⬝ᵥ v ≠ 0) (hw : w ∈ Submodule.span ℝ {v}) (hw0 : w ≠ 0)
    (hfix : fracLinear A φ w = w) : w = ((μ - 1) / (φ ⬝ᵥ v)) • v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c ≠ 0 := by rintro rfl; simp at hw0
  have hv0 : v ≠ 0 := by rintro rfl; simp at hw0
  rw [fracLinear_smul, hv, smul_smul] at hfix
  have hcoef : c / (1 + c * (φ ⬝ᵥ v)) * μ = c := smul_left_injective ℝ hv0 hfix
  have hd : 1 + c * (φ ⬝ᵥ v) ≠ 0 := by
    intro hd
    rw [hd, div_zero, zero_mul] at hcoef
    exact hc hcoef.symm
  have hμ : μ = 1 + c * (φ ⬝ᵥ v) := by
    rw [div_mul_eq_mul_div, div_eq_iff hd] at hcoef
    exact mul_left_cancel₀ hc (by linarith)
  congr 1
  rw [eq_div_iff hφ]
  linarith

/-- **Eigenvalue one.** If `A v = v` and `⟨φ, v⟩ ≠ 0`, the only fixed point of the fractional-linear
map of `(A, φ)` on the line spanned by `v` is `0`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4,
p. 4)][edwards2019chaos], stated there for an eigenvector `v` with eigenvalue `1` of the matrix of
the cycle map; derived here for any fractional-linear map with `⟨φ, v⟩ ≠ 0`. -/
theorem eq_zero_of_mem_span_of_eigenvalue_one {A : Matrix ι ι ℝ} {φ v w : ι → ℝ}
    (hv : A *ᵥ v = v) (hφ : φ ⬝ᵥ v ≠ 0) (hw : w ∈ Submodule.span ℝ {v})
    (hfix : fracLinear A φ w = w) : w = 0 := by
  by_contra hw0
  have := eq_eigenFixedPoint_of_mem_span (μ := 1) (by rw [one_smul]; exact hv) hφ hw hw0 hfix
  rw [sub_self, zero_div, zero_smul] at this
  exact hw0 this

end FractionalLinear

/-! ### Glass networks and the motion inside an orthant -/

section Network

/-- The step function `ỹ` of a Glass network: `threshold y i = true` (the value `ỹᵢ = 1`) when
`0 < yᵢ`, and `false` (the value `ỹᵢ = 0`) when `yᵢ ≤ 0`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 2, Eq. (2),
p. 2)][edwards2019chaos], which leaves `ỹᵢ` unspecified at `yᵢ = 0`. -/
def threshold (y : ι → ℝ) (i : ι) : Bool :=
  decide (0 < y i)

/-- The vector field `-y + F(ỹ)`, with `ỹ = threshold y`, of the Glass network `ẏ = -y + F(ỹ)`
for an interaction function `F` that assigns to each Boolean vector `ỹ` the vector `F(ỹ)` of
inputs.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 2, Eq. (1),
p. 2)][edwards2019chaos]. -/
def field (F : (ι → Bool) → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  -y + F (threshold y)

/-- A Glass network is Boolean when each input `Fᵢ(ỹ)` is `1` or `-1`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 2,
p. 2)][edwards2019chaos]. -/
def IsBoolean (F : (ι → Bool) → ι → ℝ) : Prop :=
  ∀ s i, F s i = 1 ∨ F s i = -1

/-- Condition 1: every input `Fᵢ(ỹ)` is nonzero.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 2, Condition 1,
p. 2)][edwards2019chaos]. -/
def InputsNonzero (F : (ι → Bool) → ι → ℝ) : Prop :=
  ∀ s i, F s i ≠ 0

/-- Condition 2 (no self-input): the input `Fᵢ(ỹ)` does not depend on `ỹᵢ`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 2, Condition 2,
p. 2)][edwards2019chaos]. -/
def NoSelfInput [DecidableEq ι] (F : (ι → Bool) → ι → ℝ) : Prop :=
  ∀ s i b, F (Function.update s i b) i = F s i

-- Unfolds `threshold`.
theorem threshold_apply (y : ι → ℝ) (i : ι) : threshold y i = decide (0 < y i) := by
  rw [threshold]

-- Unfolds `field`.
theorem field_def (F : (ι → Bool) → ι → ℝ) (y : ι → ℝ) : field F y = -y + F (threshold y) := by
  rw [field]

-- Unfolds `IsBoolean`.
theorem isBoolean_iff (F : (ι → Bool) → ι → ℝ) : IsBoolean F ↔ ∀ s i, F s i = 1 ∨ F s i = -1 := by
  rw [IsBoolean]

-- Unfolds `InputsNonzero`.
theorem inputsNonzero_iff (F : (ι → Bool) → ι → ℝ) : InputsNonzero F ↔ ∀ s i, F s i ≠ 0 := by
  rw [InputsNonzero]

-- Unfolds `NoSelfInput`.
theorem noSelfInput_iff [DecidableEq ι] (F : (ι → Bool) → ι → ℝ) :
    NoSelfInput F ↔ ∀ s i b, F (Function.update s i b) i = F s i := by
  rw [NoSelfInput]

/-- A Boolean Glass network satisfies Condition 1.

Source: derived here. -/
theorem IsBoolean.inputsNonzero {F : (ι → Bool) → ι → ℝ} (hF : IsBoolean F) :
    InputsNonzero F := by
  rw [inputsNonzero_iff]
  intro s i
  rcases (isBoolean_iff F).1 hF s i with h | h <;> rw [h] <;> norm_num

/-- The open orthant with sign pattern `s`: the points `y` with `yᵢ > 0` where `sᵢ = true` and
`yᵢ < 0` where `sᵢ = false`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3,
pp. 2–3)][edwards2019chaos]. -/
def orthant (s : ι → Bool) : Set (ι → ℝ) :=
  {y | ∀ i, y i ≠ 0 ∧ (0 < y i ↔ s i = true)}

-- Unfolds `orthant`.
theorem mem_orthant_iff (s : ι → Bool) (y : ι → ℝ) :
    y ∈ orthant s ↔ ∀ i, y i ≠ 0 ∧ (0 < y i ↔ s i = true) := by
  rw [orthant, Set.mem_ofPred_eq]

/-- On the open orthant with sign pattern `s` the step function is `s`.

Source: derived here. -/
theorem threshold_eq_of_mem_orthant {s : ι → Bool} {y : ι → ℝ} (hy : y ∈ orthant s) :
    threshold y = s := by
  funext i
  have h := ((mem_orthant_iff s y).1 hy i).2
  rw [threshold_apply]
  cases hs : s i
  · rw [hs] at h
    simpa using h
  · rw [hs] at h
    simpa using h

/-- The map `t ↦ f + e^{-t} (y - f)`, for a focal point `f` and a starting point `y`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (3),
p. 2)][edwards2019chaos]. -/
def orthantFlow (f y : ι → ℝ) (t : ℝ) : ι → ℝ :=
  f + Real.exp (-t) • (y - f)

-- Unfolds `orthantFlow` at a coordinate.
theorem orthantFlow_apply (f y : ι → ℝ) (t : ℝ) (i : ι) :
    orthantFlow f y t i = f i + Real.exp (-t) * (y i - f i) := by
  rw [orthantFlow]
  rfl

/-- At time `0` the map `orthantFlow f y` takes the value `y`.

Source: derived here. -/
theorem orthantFlow_zero (f y : ι → ℝ) : orthantFlow f y 0 = y := by
  funext i
  simp [orthantFlow_apply]

/-- The map `t ↦ f + e^{-t} (y - f)` solves `ẏ = -y + f`: at every time `t` its derivative is
`-(f + e^{-t} (y - f)) + f`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (3),
p. 2)][edwards2019chaos]. -/
theorem hasDerivAt_orthantFlow [Finite ι] (f y : ι → ℝ) (t : ℝ) :
    HasDerivAt (orthantFlow f y) (-orthantFlow f y t + f) t := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : orthantFlow f y = fun t => f + Real.exp (-t) • (y - f) := by
    funext t
    rw [orthantFlow]
  have h := (((hasDerivAt_neg t).exp).smul_const (y - f)).const_add f
  rw [hfun]
  convert h using 1
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The time `log (1 - yⱼ / fⱼ)` for a focal point `f`, a point `y` and a variable `j`, with
`yⱼ / 0` read as `0`, `log 0 = 0` and `log x = log (-x)` for `x < 0`.

Source: derived here. -/
def passageTime (f y : ι → ℝ) (j : ι) : ℝ :=
  Real.log (1 - y j / f j)

-- Unfolds `passageTime`.
theorem passageTime_def (f y : ι → ℝ) (j : ι) : passageTime f y j = Real.log (1 - y j / f j) := by
  rw [passageTime]

/-- A coordinate of the motion toward `f`, divided by the focal coordinate. -/
private theorem orthantFlow_div {f y : ι → ℝ} {i : ι} (hf : f i ≠ 0) (t : ℝ) :
    orthantFlow f y t i / f i = 1 - Real.exp (-t) * (1 - y i / f i) := by
  rw [orthantFlow_apply]
  field_simp
  ring

/-- If `yᵢ / fᵢ ≥ 0`, then for `t > 0` the ratio of the `i`-th coordinate of the motion toward `f`
to `fᵢ` is positive. -/
private theorem orthantFlow_div_pos {f y : ι → ℝ} {i : ι} (hf : f i ≠ 0)
    (hr : 0 ≤ y i / f i) {t : ℝ} (ht : 0 < t) : 0 < orthantFlow f y t i / f i := by
  rw [orthantFlow_div hf]
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  nlinarith

/-- If `eᵗ < 1 - yᵢ / fᵢ`, the ratio of the `i`-th coordinate of the motion toward `f` at time `t`
to `fᵢ` is negative. -/
private theorem orthantFlow_div_neg {f y : ι → ℝ} {i : ι} (hf : f i ≠ 0)
    {t : ℝ} (ht : Real.exp t < 1 - y i / f i) : orthantFlow f y t i / f i < 0 := by
  rw [orthantFlow_div hf]
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- A positive ratio `x / b` means `x` and `b` have the same sign. -/
private theorem pos_iff_of_div_pos {x b : ℝ} (h : 0 < x / b) : 0 < x ↔ 0 < b := by
  rcases div_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 h1.le), fun h' => absurd h' (not_lt.2 h2.le)⟩

/-- A negative ratio `x / b` means `x` and `b` have opposite signs. -/
private theorem pos_iff_of_div_neg {x b : ℝ} (h : x / b < 0) : 0 < x ↔ b < 0 := by
  rcases div_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 h1.le), fun h' => absurd h' (not_lt.2 h2.le)⟩

/-- **Crossing a wall under Condition 2.** Let `F` satisfy Condition 2, let `0 < yⱼ` hold exactly
when `sⱼ` is true, and let `yⱼ / fⱼ < 0` for the focal point `f = F s`. Let `s'` be `s` with `sⱼ`
flipped. Then the focal coordinate `(F s')ⱼ` is positive exactly when `s'ⱼ` is true.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3,
p. 3)][edwards2019chaos], which states that under Condition 2 trajectories cross orthant
boundaries in a well-defined direction. -/
theorem enters_flip [DecidableEq ι] {F : (ι → Bool) → ι → ℝ} (hF : NoSelfInput F)
    {s : ι → Bool} {y : ι → ℝ} {j : ι} (hs : 0 < y j ↔ s j = true) (hj : y j / F s j < 0) :
    0 < F (Function.update s j (!s j)) j ↔ Function.update s j (!s j) j = true := by
  rw [(noSelfInput_iff F).1 hF, Function.update_self]
  have hiff := pos_iff_of_div_neg hj
  cases h : s j
  · have hy : ¬ 0 < y j := fun h' => by simp [hs.1 h'] at h
    have hf : ¬ F s j < 0 := fun h' => hy (hiff.2 h')
    simp only [Bool.not_false, iff_true]
    rcases lt_trichotomy (F s j) 0 with h1 | h1 | h1
    · exact absurd h1 hf
    · rw [h1, div_zero] at hj
      exact absurd hj (lt_irrefl _)
    · exact h1
  · have hy : 0 < y j := hs.2 h
    simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_lt]
    exact (hiff.1 hy).le

end Network

/-! ### Boundary maps and passage through an orthant -/

section BoundaryData

variable [DecidableEq ι]

/-- The matrix `B = I - f eⱼᵀ / fⱼ` of the boundary map through the wall `yⱼ = 0` of an orthant
with focal point `f` (the identity matrix when `fⱼ = 0`).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (4),
p. 3)][edwards2019chaos]. -/
def boundaryMatrix (f : ι → ℝ) (j : ι) : Matrix ι ι ℝ :=
  1 - (f j)⁻¹ • vecMulVec f (Pi.single j 1)

/-- The covector `ψ = -eⱼ / fⱼ` of the boundary map through the wall `yⱼ = 0` of an orthant with
focal point `f` (zero when `fⱼ = 0`).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (4),
p. 3)][edwards2019chaos]. -/
def boundaryCovector (f : ι → ℝ) (j : ι) : ι → ℝ :=
  -((f j)⁻¹ • Pi.single j 1)

-- The entries of `B = I - f eⱼᵀ / fⱼ`.
theorem boundaryMatrix_apply (f : ι → ℝ) (j : ι) (i k : ι) :
    boundaryMatrix f j i k = (if i = k then 1 else 0) - (if k = j then f i / f j else 0) := by
  rw [boundaryMatrix]
  by_cases hik : i = k <;> by_cases hkj : k = j <;>
    simp [hik, hkj, vecMulVec_apply, Matrix.one_apply, div_eq_inv_mul, mul_comm]

-- The entries of `ψ = -eⱼ / fⱼ`.
theorem boundaryCovector_apply (f : ι → ℝ) (j : ι) (i : ι) :
    boundaryCovector f j i = if i = j then -(f j)⁻¹ else 0 := by
  rw [boundaryCovector]
  by_cases h : i = j <;> simp [h]

end BoundaryData

section Boundary

variable [Fintype ι] [DecidableEq ι]

/-- The boundary map `y ↦ B y / (1 + ⟨ψ, y⟩)` through the wall `yⱼ = 0` of an orthant with focal
point `f`, with `B = boundaryMatrix f j` and `ψ = boundaryCovector f j` (the identity map when
`fⱼ = 0`).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (4),
p. 3)][edwards2019chaos]. -/
def boundaryMap (f : ι → ℝ) (j : ι) (y : ι → ℝ) : ι → ℝ :=
  fracLinear (boundaryMatrix f j) (boundaryCovector f j) y

-- Unfolds `boundaryMap`.
theorem boundaryMap_def (f : ι → ℝ) (j : ι) (y : ι → ℝ) :
    boundaryMap f j y = fracLinear (boundaryMatrix f j) (boundaryCovector f j) y := by
  rw [boundaryMap]

-- `B y = y - (yⱼ / fⱼ) f`.
theorem boundaryMatrix_mulVec (f : ι → ℝ) (j : ι) (y : ι → ℝ) :
    boundaryMatrix f j *ᵥ y = y - (y j / f j) • f := by
  rw [boundaryMatrix, sub_mulVec, one_mulVec, smul_mulVec]
  funext i
  simp [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, div_eq_inv_mul]
  ring

-- `1 + ⟨ψ, y⟩ = 1 - yⱼ / fⱼ`.
theorem one_add_boundaryCovector_dotProduct (f : ι → ℝ) (j : ι) (y : ι → ℝ) :
    1 + boundaryCovector f j ⬝ᵥ y = 1 - y j / f j := by
  rw [boundaryCovector, neg_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul,
    one_mul, div_eq_inv_mul, sub_eq_add_neg]

-- Unfolds `boundaryMap` at a coordinate.
theorem boundaryMap_apply (f : ι → ℝ) (j : ι) (y : ι → ℝ) (i : ι) :
    boundaryMap f j y i = (1 - y j / f j)⁻¹ * (y i - y j / f j * f i) := by
  rw [boundaryMap_def, fracLinear_apply, boundaryMatrix_mulVec,
    one_add_boundaryCovector_dotProduct]
  rfl

/-- The boundary map through the wall `yⱼ = 0` ends on that wall: if `fⱼ ≠ 0`, the `j`-th
coordinate of `boundaryMap f j y` is `0`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (4),
p. 3)][edwards2019chaos]. -/
theorem boundaryMap_apply_self {f : ι → ℝ} {j : ι} (hf : f j ≠ 0) (y : ι → ℝ) :
    boundaryMap f j y j = 0 := by
  rw [boundaryMap_apply, div_mul_cancel₀ _ hf, sub_self, mul_zero]

/-- **Passage through an orthant.** Let `F` satisfy Condition 1, let `s` be a sign pattern with
focal point `f = F s`, and let `y` lie on the closure of the orthant of `s` (every nonzero `yᵢ` has
the sign `sᵢ`), with `fᵢ` of sign `sᵢ` at every coordinate where `yᵢ = 0`. Suppose `yⱼ / fⱼ < 0`
and that `yᵢ / fᵢ ≤ yⱼ / fⱼ` whenever `yᵢ / fᵢ < 0`. Then `τ = log (1 - yⱼ / fⱼ)` is positive; for
`0 < t < τ` the motion `orthantFlow f y t` lies in the orthant of `s` and solves the network's
equation `ẏ = -y + F(ỹ)` there; and at time `τ` it is at `boundaryMap f j y`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eqs. (3) and (4),
pp. 2–3)][edwards2019chaos]. -/
theorem passage {F : (ι → Bool) → ι → ℝ} (hF : InputsNonzero F) {s : ι → Bool} {y : ι → ℝ}
    {j : ι} (hy : ∀ i, y i ≠ 0 → (0 < y i ↔ s i = true))
    (hin : ∀ i, y i = 0 → (0 < F s i ↔ s i = true)) (hj : y j / F s j < 0)
    (hfirst : ∀ i, y i / F s i < 0 → y i / F s i ≤ y j / F s j) :
    0 < passageTime (F s) y j ∧
      (∀ t ∈ Set.Ioo 0 (passageTime (F s) y j),
        orthantFlow (F s) y t ∈ orthant s ∧
          HasDerivAt (orthantFlow (F s) y) (field F (orthantFlow (F s) y t)) t) ∧
      orthantFlow (F s) y (passageTime (F s) y j) = boundaryMap (F s) j y := by
  have hd : 1 < 1 - y j / F s j := by linarith
  have hexp : Real.exp (passageTime (F s) y j) = 1 - y j / F s j := by
    rw [passageTime_def, Real.exp_log (by linarith)]
  have hmem : ∀ t ∈ Set.Ioo 0 (passageTime (F s) y j), orthantFlow (F s) y t ∈ orthant s := by
    rintro t ⟨ht0, htτ⟩
    rw [mem_orthant_iff]
    intro i
    have hfi : F s i ≠ 0 := (inputsNonzero_iff F).1 hF s i
    have het : Real.exp t < 1 - y j / F s j := hexp ▸ Real.exp_lt_exp.2 htτ
    have hx0 : ∀ q : ℝ, q ≠ 0 → orthantFlow (F s) y t i / F s i = q →
        orthantFlow (F s) y t i ≠ 0 := by
      intro q hq hxq hx
      rw [hx, zero_div] at hxq
      exact hq hxq.symm
    rcases lt_trichotomy (y i / F s i) 0 with hr | hr | hr
    · -- an alternative exit variable, not reached before time `τ`
      have hyi : y i ≠ 0 := fun h => by rw [h, zero_div] at hr; exact lt_irrefl _ hr
      have hlt : orthantFlow (F s) y t i / F s i < 0 :=
        orthantFlow_div_neg hfi (lt_of_lt_of_le het (by linarith [hfirst i hr]))
      exact ⟨hx0 _ hlt.ne rfl, by
        rw [pos_iff_of_div_neg hlt, ← pos_iff_of_div_neg hr, hy i hyi]⟩
    · -- a coordinate on its wall moves into the orthant
      have hyi : y i = 0 := by
        rcases div_eq_zero_iff.1 hr with h | h
        · exact h
        · exact absurd h hfi
      have hpos := orthantFlow_div_pos hfi hr.ge ht0
      exact ⟨hx0 _ hpos.ne' rfl, by rw [pos_iff_of_div_pos hpos, hin i hyi]⟩
    · -- a coordinate moving toward its focal coordinate keeps its sign
      have hyi : y i ≠ 0 := fun h => by rw [h, zero_div] at hr; exact lt_irrefl _ hr
      have hpos := orthantFlow_div_pos hfi hr.le ht0
      exact ⟨hx0 _ hpos.ne' rfl, by
        rw [pos_iff_of_div_pos hpos, ← pos_iff_of_div_pos hr, hy i hyi]⟩
  refine ⟨Real.log_pos hd, fun t ht => ⟨hmem t ht, ?_⟩, ?_⟩
  · rw [field_def, threshold_eq_of_mem_orthant (hmem t ht)]
    exact hasDerivAt_orthantFlow (F s) y t
  · funext i
    have hfj : F s j ≠ 0 := (inputsNonzero_iff F).1 hF s j
    have hd0 : F s j - y j ≠ 0 := by
      intro h
      rw [show y j = F s j by linarith, div_self hfj] at hj
      linarith
    rw [boundaryMap_apply, orthantFlow_apply, Real.exp_neg, hexp]
    field_simp
    ring

end Boundary

/-! ### Points of a wall -/

section Wall

variable [DecidableEq ι]

/-- The point of the wall `yⱼ = 0` whose coordinates off `j` are given by `u`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3,
p. 3)][edwards2019chaos], which drops the coordinate that vanishes on an orthant boundary,
lowering the dimension of the maps by one. -/
def extendWall (j : ι) (u : {i // i ≠ j} → ℝ) : ι → ℝ :=
  fun i => if h : i = j then 0 else u ⟨i, h⟩

-- The `j`-th coordinate of `extendWall j u` is `0`.
theorem extendWall_apply_self (j : ι) (u : {i // i ≠ j} → ℝ) : extendWall j u j = 0 := by
  simp [extendWall]

-- The coordinates of `extendWall j u` off `j` are those of `u`.
theorem extendWall_apply_val (j : ι) (u : {i // i ≠ j} → ℝ) (i : {i // i ≠ j}) :
    extendWall j u i = u i := by
  simp [extendWall, i.2]

-- `extendWall j` commutes with scalar multiplication.
theorem extendWall_smul (j : ι) (c : ℝ) (u : {i // i ≠ j} → ℝ) :
    extendWall j (c • u) = c • extendWall j u := by
  funext i
  by_cases h : i = j <;> simp [extendWall, h]

end Wall

/-! ### Cycle maps -/

section Cycle

variable [Fintype ι] [DecidableEq ι]

/-- The composite of the boundary maps of a list of steps, each step being a pair `(f, j)` of a
focal point and the variable switching at it, applied in the order of the list.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eqs. (4) and (5),
p. 3)][edwards2019chaos]. -/
def cycleMap : List ((ι → ℝ) × ι) → (ι → ℝ) → ι → ℝ
  | [], y => y
  | p :: L, y => cycleMap L (boundaryMap p.1 p.2 y)

/-- The product `B⁽ᴷ⁻¹⁾ ⋯ B⁽⁰⁾` of the boundary matrices of the steps, the first step's on the
right (the identity matrix for no step).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eqs. (4) and (6),
pp. 3–4)][edwards2019chaos]. -/
def cycleMatrix : List ((ι → ℝ) × ι) → Matrix ι ι ℝ
  | [] => 1
  | p :: L => cycleMatrix L * boundaryMatrix p.1 p.2

/-- The covector built from the steps: `0` for no step, and `ψ + φ B` for a first step with
boundary matrix `B` and boundary covector `ψ` followed by steps with covector `φ`, where `φ B` is
the row vector `φ` times `B`.

Source: derived here, for the composite of the boundary maps of
[R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eqs. (4) and (5),
p. 3)][edwards2019chaos]. -/
def cycleCovector : List ((ι → ℝ) × ι) → ι → ℝ
  | [] => 0
  | p :: L => boundaryCovector p.1 p.2 + cycleCovector L ᵥ* boundaryMatrix p.1 p.2

/-- The condition `xⱼ / fⱼ < 0` at each step `(f, j)` along the orbit of `y`, where the current
point `x` is `y` at the first step and the image of the previous point under the previous step's
boundary map at each later step.

Source: derived here. -/
def CrossesWalls : List ((ι → ℝ) × ι) → (ι → ℝ) → Prop
  | [], _ => True
  | p :: L, y => y p.2 / p.1 p.2 < 0 ∧ CrossesWalls L (boundaryMap p.1 p.2 y)

/-- The sum of the passage times `passageTime f x j` of the steps `(f, j)` along the orbit of `y`,
where the current point `x` is `y` at the first step and the image of the previous point under the
previous step's boundary map at each later step.

Source: derived here. -/
def cycleTime : List ((ι → ℝ) × ι) → (ι → ℝ) → ℝ
  | [], _ => 0
  | p :: L, y => passageTime p.1 y p.2 + cycleTime L (boundaryMap p.1 p.2 y)

-- Equations of `cycleMap`.
theorem cycleMap_nil (y : ι → ℝ) : cycleMap [] y = y := by
  rw [cycleMap]

theorem cycleMap_cons (p : (ι → ℝ) × ι) (L : List ((ι → ℝ) × ι)) (y : ι → ℝ) :
    cycleMap (p :: L) y = cycleMap L (boundaryMap p.1 p.2 y) := by
  rw [cycleMap]

-- Equations of `cycleMatrix`.
theorem cycleMatrix_nil : cycleMatrix ([] : List ((ι → ℝ) × ι)) = 1 := by
  rw [cycleMatrix]

theorem cycleMatrix_cons (p : (ι → ℝ) × ι) (L : List ((ι → ℝ) × ι)) :
    cycleMatrix (p :: L) = cycleMatrix L * boundaryMatrix p.1 p.2 := by
  rw [cycleMatrix]

-- Equations of `cycleCovector`.
theorem cycleCovector_nil : cycleCovector ([] : List ((ι → ℝ) × ι)) = 0 := by
  rw [cycleCovector]

theorem cycleCovector_cons (p : (ι → ℝ) × ι) (L : List ((ι → ℝ) × ι)) :
    cycleCovector (p :: L) =
      boundaryCovector p.1 p.2 + cycleCovector L ᵥ* boundaryMatrix p.1 p.2 := by
  rw [cycleCovector]

-- Equations of `CrossesWalls`.
theorem crossesWalls_nil (y : ι → ℝ) : CrossesWalls [] y := by
  rw [CrossesWalls]
  trivial

theorem crossesWalls_cons (p : (ι → ℝ) × ι) (L : List ((ι → ℝ) × ι)) (y : ι → ℝ) :
    CrossesWalls (p :: L) y ↔ y p.2 / p.1 p.2 < 0 ∧ CrossesWalls L (boundaryMap p.1 p.2 y) := by
  rw [CrossesWalls]

-- Equations of `cycleTime`.
theorem cycleTime_nil (y : ι → ℝ) : cycleTime [] y = 0 := by
  rw [cycleTime]

theorem cycleTime_cons (p : (ι → ℝ) × ι) (L : List ((ι → ℝ) × ι)) (y : ι → ℝ) :
    cycleTime (p :: L) y = passageTime p.1 y p.2 + cycleTime L (boundaryMap p.1 p.2 y) := by
  rw [cycleTime]

/-- The denominator of a boundary map at a point crossing its wall exceeds `1`. -/
private theorem one_lt_one_add_boundaryCovector {f y : ι → ℝ} {j : ι} (h : y j / f j < 0) :
    1 < 1 + boundaryCovector f j ⬝ᵥ y := by
  rw [one_add_boundaryCovector_dotProduct]
  linarith

/-- **The composite of the boundary maps is fractional-linear.** Along an orbit that crosses every
wall (`CrossesWalls`), the composite of the boundary maps of the steps is the fractional-linear map
of `cycleMatrix L` and `cycleCovector L`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (5),
p. 3)][edwards2019chaos], which notes that the composite is again fractional-linear; the matrix
and the covector are derived here, for orbits that cross every wall. -/
theorem cycleMap_eq_fracLinear :
    ∀ {L : List ((ι → ℝ) × ι)} {y : ι → ℝ}, CrossesWalls L y →
      cycleMap L y = fracLinear (cycleMatrix L) (cycleCovector L) y
  | [], y, _ => by
    rw [cycleMap_nil, cycleMatrix_nil, cycleCovector_nil, fracLinear_apply, zero_dotProduct,
      add_zero, inv_one, one_smul, one_mulVec]
  | p :: L, y, h => by
    obtain ⟨hp, hL⟩ := (crossesWalls_cons p L y).1 h
    have h1 := one_lt_one_add_boundaryCovector hp
    rw [cycleMap_cons, cycleMap_eq_fracLinear hL, boundaryMap_def,
      fracLinear_fracLinear (by linarith), cycleMatrix_cons, cycleCovector_cons]

/-- The denominator `1 + ⟨cycleCovector L, y⟩` is at least `1` along an orbit that crosses every
wall. -/
private theorem one_le_one_add_cycleCovector_dotProduct :
    ∀ {L : List ((ι → ℝ) × ι)} {y : ι → ℝ}, CrossesWalls L y →
      1 ≤ 1 + cycleCovector L ⬝ᵥ y
  | [], y, _ => by rw [cycleCovector_nil, zero_dotProduct, add_zero]
  | p :: L, y, h => by
    obtain ⟨hp, hL⟩ := (crossesWalls_cons p L y).1 h
    have h1 := one_lt_one_add_boundaryCovector hp
    have h2 := one_le_one_add_cycleCovector_dotProduct hL
    rw [cycleCovector_cons, one_add_dotProduct_comp (by linarith), ← boundaryMap_def]
    nlinarith

/-- **The denominator of the composite exceeds one.** For a nonempty list of steps and an orbit
that crosses every wall (`CrossesWalls`), `1 < 1 + ⟨cycleCovector L, y⟩`.

Source: derived here. -/
theorem one_lt_one_add_cycleCovector_dotProduct {L : List ((ι → ℝ) × ι)} {y : ι → ℝ}
    (hL : L ≠ []) (h : CrossesWalls L y) : 1 < 1 + cycleCovector L ⬝ᵥ y := by
  obtain ⟨p, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨hp, hL'⟩ := (crossesWalls_cons p L y).1 h
  have h1 := one_lt_one_add_boundaryCovector hp
  have h2 := one_le_one_add_cycleCovector_dotProduct hL'
  rw [cycleCovector_cons, one_add_dotProduct_comp (by linarith), ← boundaryMap_def]
  nlinarith

/-- **Total passage time.** Along an orbit that crosses every wall (`CrossesWalls`), the passage
times of the steps add up to `log (1 + ⟨cycleCovector L, y⟩)`.

Source: derived here. -/
theorem cycleTime_eq_log :
    ∀ {L : List ((ι → ℝ) × ι)} {y : ι → ℝ}, CrossesWalls L y →
      cycleTime L y = Real.log (1 + cycleCovector L ⬝ᵥ y)
  | [], y, _ => by rw [cycleTime_nil, cycleCovector_nil, zero_dotProduct, add_zero, Real.log_one]
  | p :: L, y, h => by
    obtain ⟨hp, hL⟩ := (crossesWalls_cons p L y).1 h
    have h1 := one_lt_one_add_boundaryCovector hp
    have h2 := one_le_one_add_cycleCovector_dotProduct hL
    rw [cycleTime_cons, cycleTime_eq_log hL, cycleCovector_cons,
      one_add_dotProduct_comp (by linarith), ← boundaryMap_def,
      Real.log_mul (by linarith) (by linarith), passageTime_def,
      one_add_boundaryCovector_dotProduct]

/-- **Crossing orbits form a cone, and rays go to rays.** If the orbit of `y` crosses every wall
(`CrossesWalls`) and `0 < c`, the orbit of `c • y` crosses every wall too, and `cycleMap L (c • y)`
is a positive multiple of `cycleMap L y`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Propositions 1 and 3,
pp. 3–4)][edwards2019chaos], stated there for the cycle map on its returning cone `C`; derived here
for orbits that cross every wall. -/
theorem CrossesWalls.smul :
    ∀ {L : List ((ι → ℝ) × ι)} {y : ι → ℝ} {c : ℝ}, CrossesWalls L y → 0 < c →
      CrossesWalls L (c • y) ∧ ∃ d : ℝ, 0 < d ∧ cycleMap L (c • y) = d • cycleMap L y
  | [], y, c, _, hc => ⟨crossesWalls_nil _, c, hc, by rw [cycleMap_nil, cycleMap_nil]⟩
  | p :: L, y, c, h, hc => by
    obtain ⟨hp, hL⟩ := (crossesWalls_cons p L y).1 h
    have h1 := one_lt_one_add_boundaryCovector hp
    have hcp : (c • y) p.2 / p.1 p.2 < 0 := by
      rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      exact mul_neg_of_pos_of_neg hc hp
    have h2 := one_lt_one_add_boundaryCovector hcp
    obtain ⟨d, hd, hdy⟩ := fracLinear_smul_eq_smul (A := boundaryMatrix p.1 p.2)
      (φ := boundaryCovector p.1 p.2) (y := y) hc (by linarith) (by linarith)
    rw [← boundaryMap_def, ← boundaryMap_def] at hdy
    obtain ⟨hL', d', hd', hd'y⟩ := CrossesWalls.smul hL hd
    refine ⟨(crossesWalls_cons p L _).2 ⟨hcp, hdy ▸ hL'⟩, d', hd', ?_⟩
    rw [cycleMap_cons, cycleMap_cons, hdy, hd'y]

/-! ### The returning cone -/

/-- At each entry `((f, j), A)` of the list, the current point `x` satisfies `xᵢ / fᵢ ≤ xⱼ / fⱼ`
for every `i ∈ A`, with division by `0` read as `0`; the current point is `y` at the first entry
and the image of the previous point under the previous entry's boundary map `boundaryMap f j` at
each later entry.

Source: introduced here, for the condition of
[R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 3,
p. 4)][edwards2019chaos] that the switching variable of each orthant along a cycle reaches zero no
later than its alternate exit variables (the sets `A` there). -/
def ExitsFirst : List (((ι → ℝ) × ι) × Finset ι) → (ι → ℝ) → Prop
  | [], _ => True
  | q :: L, y =>
    (∀ i ∈ q.2, y i / q.1.1 i ≤ y q.1.2 / q.1.1 q.1.2) ∧ ExitsFirst L (boundaryMap q.1.1 q.1.2 y)

/-- For the `k`-th entry `((f, j), A)` of the list and each `i ∈ A`,
`-(B⁽ᵏ⁾ ⋯ B⁽⁰⁾ P y)ᵢ / fᵢ ≥ 0`, with division by `0` read as `0`, where `B⁽ᵏ⁾ ⋯ B⁽⁰⁾` is the
product of the boundary matrices of the steps of the first `k + 1` entries, the first step's on the
right, and `P` is a matrix.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 3 and
Eq. (6), p. 4)][edwards2019chaos], whose matrix `R` has, for `P = 1`, the row
`-eᵢᵀ B⁽ᵏ⁾ ⋯ B⁽⁰⁾ / fᵢ` for each alternate exit variable `i` of each orthant along a cycle. -/
def RowsNonneg : List (((ι → ℝ) × ι) × Finset ι) → Matrix ι ι ℝ → (ι → ℝ) → Prop
  | [], _, _ => True
  | q :: L, P, y =>
    (∀ i ∈ q.2, 0 ≤ -((boundaryMatrix q.1.1 q.1.2 * P) *ᵥ y) i / q.1.1 i) ∧
      RowsNonneg L (boundaryMatrix q.1.1 q.1.2 * P) y

-- Equations of `ExitsFirst`.
theorem exitsFirst_nil (y : ι → ℝ) : ExitsFirst [] y := by
  rw [ExitsFirst]
  trivial

theorem exitsFirst_cons (q : ((ι → ℝ) × ι) × Finset ι) (L : List (((ι → ℝ) × ι) × Finset ι))
    (y : ι → ℝ) :
    ExitsFirst (q :: L) y ↔ (∀ i ∈ q.2, y i / q.1.1 i ≤ y q.1.2 / q.1.1 q.1.2) ∧
      ExitsFirst L (boundaryMap q.1.1 q.1.2 y) := by
  rw [ExitsFirst]

-- Equations of `RowsNonneg`.
theorem rowsNonneg_nil (P : Matrix ι ι ℝ) (y : ι → ℝ) : RowsNonneg [] P y := by
  rw [RowsNonneg]
  trivial

theorem rowsNonneg_cons (q : ((ι → ℝ) × ι) × Finset ι) (L : List (((ι → ℝ) × ι) × Finset ι))
    (P : Matrix ι ι ℝ) (y : ι → ℝ) :
    RowsNonneg (q :: L) P y ↔
      (∀ i ∈ q.2, 0 ≤ -((boundaryMatrix q.1.1 q.1.2 * P) *ᵥ y) i / q.1.1 i) ∧
        RowsNonneg L (boundaryMatrix q.1.1 q.1.2 * P) y := by
  rw [RowsNonneg]

/-- The induction behind `exitsFirst_iff_rowsNonneg`: if `P y₀` is a positive multiple of `x`, then
`ExitsFirst L x` holds iff `RowsNonneg L P y₀` holds. -/
private theorem exitsFirst_iff_rowsNonneg_aux :
    ∀ {L : List (((ι → ℝ) × ι) × Finset ι)} {x y₀ : ι → ℝ} {P : Matrix ι ι ℝ} {D : ℝ},
      (∀ q ∈ L, ∀ i ∈ q.2, q.1.1 i ≠ 0) → CrossesWalls (L.map Prod.fst) x → 0 < D →
        P *ᵥ y₀ = D • x → (ExitsFirst L x ↔ RowsNonneg L P y₀)
  | [], _, _, _, _, _, _, _, _ => iff_of_true (exitsFirst_nil _) (rowsNonneg_nil _ _)
  | q :: L, x, y₀, P, D, hA, h, hD, hP => by
    rw [List.map_cons, crossesWalls_cons] at h
    obtain ⟨hq, hL⟩ := h
    have hd := one_lt_one_add_boundaryCovector hq
    rw [one_add_boundaryCovector_dotProduct] at hd
    have hBP :
        (boundaryMatrix q.1.1 q.1.2 * P) *ᵥ y₀ = D • (boundaryMatrix q.1.1 q.1.2 *ᵥ x) := by
      rw [← mulVec_mulVec, hP, mulVec_smul]
    have hnext : (boundaryMatrix q.1.1 q.1.2 * P) *ᵥ y₀ =
        (D * (1 - x q.1.2 / q.1.1 q.1.2)) • boundaryMap q.1.1 q.1.2 x := by
      rw [hBP, boundaryMap_def, fracLinear_apply, one_add_boundaryCovector_dotProduct, smul_smul,
        mul_assoc, mul_inv_cancel₀ (by linarith), mul_one]
    rw [exitsFirst_cons, rowsNonneg_cons,
      exitsFirst_iff_rowsNonneg_aux (fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')) hL
        (mul_pos hD (by linarith)) hnext]
    refine and_congr_left' (forall₂_congr fun i hi => ?_)
    have hfi : q.1.1 i ≠ 0 := hA q List.mem_cons_self i hi
    rw [hBP, Pi.smul_apply, boundaryMatrix_mulVec, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [show -(D * (x i - x q.1.2 / q.1.1 q.1.2 * q.1.1 i)) / q.1.1 i =
        D * (x q.1.2 / q.1.1 q.1.2 - x i / q.1.1 i) by field_simp; ring]
    constructor
    · intro h'
      exact mul_nonneg hD.le (by linarith)
    · intro h'
      have := (mul_nonneg_iff_of_pos_left hD).1 h'
      linarith

/-- **The returning cone.** For any sets `A` of variables attached to the steps, let every focal
coordinate `fᵢ` with `i` in a step's set `A` be nonzero, and let the orbit of `y` cross every wall
of the steps (`CrossesWalls`). Then the inequalities `xᵢ / fᵢ ≤ xⱼ / fⱼ` for every `i ∈ A` at the
current point `x` of each entry `((f, j), A)` (`ExitsFirst`) hold iff, for the `k`-th entry and
each `i ∈ A`, `-(B⁽ᵏ⁾ ⋯ B⁽⁰⁾ y)ᵢ / fᵢ ≥ 0`, where `B⁽ᵏ⁾ ⋯ B⁽⁰⁾` is the product of the boundary
matrices of the first `k + 1` steps (`RowsNonneg` with `P = 1`).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 3 and
Eq. (6), p. 4)][edwards2019chaos], stated there with `A` the alternate exit variables of the
orthants along a cycle, where the inequalities describe the returning cone `C = {y ∈ O | Ry ≥ 0}`;
derived here for any sets `A` and for orbits that cross every wall, a hypothesis that leaves out
only orbits in which two variables reach zero at once, which the source admits as limiting cases. -/
theorem exitsFirst_iff_rowsNonneg {L : List (((ι → ℝ) × ι) × Finset ι)} {y : ι → ℝ}
    (hA : ∀ q ∈ L, ∀ i ∈ q.2, q.1.1 i ≠ 0) (h : CrossesWalls (L.map Prod.fst) y) :
    ExitsFirst L y ↔ RowsNonneg L 1 y :=
  exitsFirst_iff_rowsNonneg_aux hA h one_pos (by rw [one_mulVec, one_smul])

/-- Composing along `L ++ L'` is composing along `L` and then along `L'`.

Source: derived here. -/
theorem cycleMap_append :
    ∀ (L L' : List ((ι → ℝ) × ι)) (y : ι → ℝ), cycleMap (L ++ L') y = cycleMap L' (cycleMap L y)
  | [], _, _ => by rw [List.nil_append, cycleMap_nil]
  | p :: L, L', y => by
    rw [List.cons_append, cycleMap_cons, cycleMap_cons,
      cycleMap_append L L' (boundaryMap p.1 p.2 y)]

/-- **The composite returns to its wall.** If the last step `(f, j)` has `fⱼ ≠ 0`, the composite of
the boundary maps ends on the wall `yⱼ = 0`.

Source: derived here. -/
theorem cycleMap_append_apply_self (L : List ((ι → ℝ) × ι)) {f : ι → ℝ} {j : ι} (hf : f j ≠ 0)
    (y : ι → ℝ) : cycleMap (L ++ [(f, j)]) y j = 0 := by
  rw [cycleMap_append, cycleMap_cons, cycleMap_nil]
  exact boundaryMap_apply_self hf _

/-! ### The cycle map on a wall -/

-- `⟨x, extendWall j u⟩` is the pairing of `x` and `u` off `j`.
theorem dotProduct_extendWall (j : ι) (x : ι → ℝ) (u : {i // i ≠ j} → ℝ) :
    x ⬝ᵥ extendWall j u = (fun i : {i // i ≠ j} => x i) ⬝ᵥ u := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ j, extendWall_apply_self, mul_zero, zero_add,
    dotProduct]
  simp only [extendWall_apply_val]

-- Off `j`, `M (extendWall j u)` is `M` with row and column `j` dropped, applied to `u`.
theorem mulVec_extendWall (j : ι) (M : Matrix ι ι ℝ) (u : {i // i ≠ j} → ℝ) (i : {i // i ≠ j}) :
    (M *ᵥ extendWall j u) i = (M.submatrix Subtype.val Subtype.val *ᵥ u) i := by
  rw [mulVec, dotProduct_extendWall, mulVec]
  rfl

/-- The wall map of the steps `L` on the wall `yⱼ = 0`: `wallMap L j u` is the vector of
coordinates off `j` of `cycleMap L (extendWall j u)`, the image under the composite of the
boundary maps of the steps of the point of that wall with coordinates `u` off `j`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (5),
p. 3)][edwards2019chaos], whose cycle map `M` is this map for steps along a cycle that returns to
the wall `yⱼ = 0`. -/
def wallMap (L : List ((ι → ℝ) × ι)) (j : ι) (u : {i // i ≠ j} → ℝ) : {i // i ≠ j} → ℝ :=
  fun i => cycleMap L (extendWall j u) i

/-- The matrix `cycleMatrix L` (the product of the boundary matrices of the steps) with row and
column `j` dropped.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (5),
p. 3)][edwards2019chaos], where it is the matrix `A` of the cycle map for steps along a cycle that
returns to the wall `yⱼ = 0`. -/
def reducedMatrix (L : List ((ι → ℝ) × ι)) (j : ι) : Matrix {i // i ≠ j} {i // i ≠ j} ℝ :=
  (cycleMatrix L).submatrix Subtype.val Subtype.val

/-- The covector `cycleCovector L` with entry `j` dropped.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (5),
p. 3)][edwards2019chaos], where it is the covector `φ` of the cycle map for steps along a cycle
that returns to the wall `yⱼ = 0`. -/
def reducedCovector (L : List ((ι → ℝ) × ι)) (j : ι) : {i // i ≠ j} → ℝ :=
  fun i => cycleCovector L i

-- Unfolds `wallMap`.
theorem wallMap_apply (L : List ((ι → ℝ) × ι)) (j : ι) (u : {i // i ≠ j} → ℝ) (i : {i // i ≠ j}) :
    wallMap L j u i = cycleMap L (extendWall j u) i := by
  rw [wallMap]

-- Unfolds `reducedMatrix`.
theorem reducedMatrix_def (L : List ((ι → ℝ) × ι)) (j : ι) :
    reducedMatrix L j = (cycleMatrix L).submatrix Subtype.val Subtype.val := by
  rw [reducedMatrix]

-- Unfolds `reducedCovector`.
theorem reducedCovector_apply (L : List ((ι → ℝ) × ι)) (j : ι) (i : {i // i ≠ j}) :
    reducedCovector L j i = cycleCovector L i := by
  rw [reducedCovector]

-- `⟨φ, u⟩` for the reduced covector is `⟨cycleCovector L, extendWall j u⟩`.
theorem reducedCovector_dotProduct (L : List ((ι → ℝ) × ι)) (j : ι) (u : {i // i ≠ j} → ℝ) :
    reducedCovector L j ⬝ᵥ u = cycleCovector L ⬝ᵥ extendWall j u := by
  rw [dotProduct_extendWall]
  congr 1

/-- **The wall map is fractional-linear.** For `u` with the orbit of `extendWall j u` (the point of
the wall `yⱼ = 0` with coordinates `u` off `j`) crossing every wall (`CrossesWalls`),
`wallMap L j u` (the coordinates off `j` of the image of that point under the composite of the
boundary maps of the steps) is the image of `u` under the fractional-linear map of
`reducedMatrix L j` (the product of the boundary matrices of the steps with row and column `j`
dropped) and `reducedCovector L j` (`cycleCovector L` with entry `j` dropped).

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Eq. (5),
p. 3)][edwards2019chaos], stated there for the cycle map; derived here for orbits that cross every
wall. -/
theorem wallMap_eq_fracLinear {L : List ((ι → ℝ) × ι)} {j : ι} {u : {i // i ≠ j} → ℝ}
    (h : CrossesWalls L (extendWall j u)) :
    wallMap L j u = fracLinear (reducedMatrix L j) (reducedCovector L j) u := by
  funext i
  rw [wallMap_apply, cycleMap_eq_fracLinear h, fracLinear_apply, fracLinear_apply, Pi.smul_apply,
    Pi.smul_apply, mulVec_extendWall, reducedCovector_dotProduct, reducedMatrix_def]

/-- **Dropping the zero coordinate loses nothing.** If the last step `(f, j)` of the list
`L ++ [(f, j)]` has `fⱼ ≠ 0`, the composite `cycleMap (L ++ [(f, j)])` of the boundary maps sends
each point `extendWall j u` of the wall `yⱼ = 0` (the point with coordinates `u` off `j`) to the
point of that wall with coordinates `wallMap (L ++ [(f, j)]) j u` off `j`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3,
p. 3)][edwards2019chaos]. -/
theorem cycleMap_extendWall (L : List ((ι → ℝ) × ι)) {f : ι → ℝ} {j : ι} (hf : f j ≠ 0)
    (u : {i // i ≠ j} → ℝ) :
    cycleMap (L ++ [(f, j)]) (extendWall j u) = extendWall j (wallMap (L ++ [(f, j)]) j u) := by
  funext i
  by_cases h : i = j
  · subst h
    rw [extendWall_apply_self, cycleMap_append_apply_self L hf]
  · rw [show i = ((⟨i, h⟩ : {i // i ≠ j}) : ι) from rfl, extendWall_apply_val, wallMap_apply]

/-- For a nonempty list of steps, `⟨reducedCovector L j, u⟩ > 0` when the orbit of
`extendWall j u` crosses every wall (`CrossesWalls`).

Source: derived here. -/
theorem reducedCovector_dotProduct_pos {L : List ((ι → ℝ) × ι)} {j : ι} {u : {i // i ≠ j} → ℝ}
    (hL : L ≠ []) (h : CrossesWalls L (extendWall j u)) : 0 < reducedCovector L j ⬝ᵥ u := by
  rw [reducedCovector_dotProduct]
  linarith [one_lt_one_add_cycleCovector_dotProduct hL h]

/-! ### Fixed points of the cycle map and periods -/

/-- **Nonzero fixed points of the wall map are eigenvectors with eigenvalue above one.** For a
nonempty list `L` of steps, let `u ≠ 0` be a fixed point of the wall map `wallMap L j` (the
composite of the boundary maps of the steps on the wall `yⱼ = 0`, in the coordinates off `j`),
with the orbit of `extendWall j u` (the point of that wall with coordinates `u` off `j`) crossing
every wall (`CrossesWalls`). Then `u` is an eigenvector of `A = reducedMatrix L j` (the product of
the boundary matrices of the steps with row and column `j` dropped) with eigenvalue `1 + ⟨φ, u⟩`,
where `φ = reducedCovector L j` (`cycleCovector L` with entry `j` dropped), and
`1 < 1 + ⟨φ, u⟩`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4,
p. 4)][edwards2019chaos], stated there for the cycle map and points of its returning cone `C`;
derived here for points whose orbit crosses every wall, a hypothesis that leaves out only orbits
in which two variables reach zero at once, which the source admits as limiting cases. -/
theorem hasEigenvector_of_wallMap_eq_self {L : List ((ι → ℝ) × ι)} {j : ι}
    {u : {i // i ≠ j} → ℝ} (hL : L ≠ []) (h : CrossesWalls L (extendWall j u)) (hu : u ≠ 0)
    (hfix : wallMap L j u = u) :
    Module.End.HasEigenvector (reducedMatrix L j).mulVecLin (1 + reducedCovector L j ⬝ᵥ u) u ∧
      1 < 1 + reducedCovector L j ⬝ᵥ u :=
  ⟨hasEigenvector_of_fracLinear_eq_self hu (wallMap_eq_fracLinear h ▸ hfix),
    by linarith [reducedCovector_dotProduct_pos hL h]⟩

/-- **Eigenvectors with eigenvalue above one give fixed points of the wall map.** For a nonempty
list `L` of steps, let `v` be an eigenvector of `A = reducedMatrix L j` (the product of the
boundary matrices of the steps with row and column `j` dropped) with eigenvalue `μ > 1`, with the
orbit of `extendWall j v` (the point of the wall `yⱼ = 0` with coordinates `v` off `j`) crossing
every wall (`CrossesWalls`), and let `φ = reducedCovector L j` (`cycleCovector L` with entry `j`
dropped). Then `c = (μ - 1) / ⟨φ, v⟩` is positive, the orbit of `extendWall j (c • v)` crosses
every wall, `c • v` is a fixed point of the wall map `wallMap L j` (the composite of the boundary
maps of the steps on that wall, in the coordinates off `j`), every nonzero fixed point on the span
of `v` of the fractional-linear map of `(A, φ)` equals `c • v`, and the passage times along the
orbit of `extendWall j (c • v)` add up to `log μ`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Propositions 4 and 6,
Eq. (7), p. 4)][edwards2019chaos], stated there for the cycle map, an eigenvector `v` in its
returning cone `C`, and the period `log λ` of a periodic orbit; derived here for points whose orbit
crosses every wall, a hypothesis that leaves out only orbits in which two variables reach zero at
once, which the source admits as limiting cases, and with the sum of the passage times in place of
the period. -/
theorem wallMap_eigenFixedPoint {L : List ((ι → ℝ) × ι)} {j : ι} {v : {i // i ≠ j} → ℝ}
    {μ : ℝ} (hL : L ≠ []) (h : CrossesWalls L (extendWall j v))
    (hv : Module.End.HasEigenvector (reducedMatrix L j).mulVecLin μ v) (hμ : 1 < μ) :
    0 < (μ - 1) / (reducedCovector L j ⬝ᵥ v) ∧
      CrossesWalls L (extendWall j (((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v)) ∧
      wallMap L j (((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v) =
        ((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v ∧
      (∀ w ∈ Submodule.span ℝ {v}, w ≠ 0 →
        fracLinear (reducedMatrix L j) (reducedCovector L j) w = w →
          w = ((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v) ∧
      cycleTime L (extendWall j (((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v)) = Real.log μ := by
  have hφ := reducedCovector_dotProduct_pos hL h
  have hAv : reducedMatrix L j *ᵥ v = μ • v := by
    rw [← Matrix.mulVecLin_apply]
    exact Module.End.mem_eigenspace_iff.1 hv.1
  have hc : 0 < (μ - 1) / (reducedCovector L j ⬝ᵥ v) := div_pos (by linarith) hφ
  have hcross : CrossesWalls L (extendWall j (((μ - 1) / (reducedCovector L j ⬝ᵥ v)) • v)) := by
    rw [extendWall_smul]
    exact (h.smul hc).1
  refine ⟨hc, hcross, ?_,
    fun w hw hw0 hfix => eq_eigenFixedPoint_of_mem_span hAv hφ.ne' hw hw0 hfix, ?_⟩
  · rw [wallMap_eq_fracLinear hcross]
    exact fracLinear_eigenFixedPoint hAv (by linarith) hφ.ne'
  · rw [cycleTime_eq_log hcross, ← reducedCovector_dotProduct, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ hφ.ne', add_sub_cancel]

/-- **Eigenvalue one gives no nonzero fixed point.** For a nonempty list `L` of steps, let `v` be an
eigenvector of `A = reducedMatrix L j` (the product of the boundary matrices of the steps with row
and column `j` dropped) with eigenvalue `1`, with the orbit of `extendWall j v` (the point of the
wall `yⱼ = 0` with coordinates `v` off `j`) crossing every wall (`CrossesWalls`). Then the only
fixed point on the span of `v` of the fractional-linear map of `A` and `reducedCovector L j`
(`cycleCovector L` with entry `j` dropped) is `0`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 4,
p. 4)][edwards2019chaos], stated there for the cycle map; derived here for points whose orbit
crosses every wall, a hypothesis that leaves out only orbits in which two variables reach zero at
once, which the source admits as limiting cases. -/
theorem eq_zero_of_eigenvalue_one {L : List ((ι → ℝ) × ι)} {j : ι}
    {v w : {i // i ≠ j} → ℝ} (hL : L ≠ []) (h : CrossesWalls L (extendWall j v))
    (hv : Module.End.HasEigenvector (reducedMatrix L j).mulVecLin 1 v)
    (hw : w ∈ Submodule.span ℝ {v})
    (hfix : fracLinear (reducedMatrix L j) (reducedCovector L j) w = w) : w = 0 := by
  have hAv : reducedMatrix L j *ᵥ v = v := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    rwa [Matrix.mulVecLin_apply, one_smul] at this
  exact eq_zero_of_mem_span_of_eigenvalue_one hAv (reducedCovector_dotProduct_pos hL h).ne' hw hfix

/-- **Total passage time at a fixed point of the wall map.** Let `u ≠ 0` be a fixed point of the
wall map `wallMap L j` (the composite of the boundary maps of the steps on the wall `yⱼ = 0`, in
the coordinates off `j`), with the orbit of `extendWall j u` (the point of that wall with
coordinates `u` off `j`) crossing every wall (`CrossesWalls`), and let `A = reducedMatrix L j`
(the product of the boundary matrices of the steps with row and column `j` dropped) and
`φ = reducedCovector L j` (`cycleCovector L` with entry `j` dropped). Then `u` is an eigenvector
of `A` with eigenvalue `λ = 1 + ⟨φ, u⟩`, and the passage times along the orbit of
`extendWall j u` add up to `log λ`.

Source: [R. Edwards, *Chaos in a continuous-time Boolean network* (Sec. 3, Proposition 6,
p. 4)][edwards2019chaos], which gives the period `log λ` of the periodic orbit through a fixed
point of the cycle map `M`, `λ` being the corresponding eigenvalue; derived here for points whose
orbit crosses every wall, a hypothesis that leaves out only orbits in which two variables reach
zero at once, which the source admits as limiting cases, and with the sum of the passage times
along the orbit of a fixed point of the wall map in place of the period. -/
theorem cycleTime_eq_log_eigenvalue {L : List ((ι → ℝ) × ι)} {j : ι} {u : {i // i ≠ j} → ℝ}
    (h : CrossesWalls L (extendWall j u)) (hu : u ≠ 0) (hfix : wallMap L j u = u) :
    Module.End.HasEigenvector (reducedMatrix L j).mulVecLin (1 + reducedCovector L j ⬝ᵥ u) u ∧
      cycleTime L (extendWall j u) = Real.log (1 + reducedCovector L j ⬝ᵥ u) :=
  ⟨hasEigenvector_of_fracLinear_eq_self hu (wallMap_eq_fracLinear h ▸ hfix), by
    rw [cycleTime_eq_log h, reducedCovector_dotProduct]⟩

end Cycle

end Domains.Biology.Dynamics.GlassNetwork
