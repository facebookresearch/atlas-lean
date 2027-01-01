/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Sign averaging preserves the spherical outer-product mean

For the normalized surface measure $\mu$ on the unit sphere $S^{d-1} \subset \mathbb R^d$, averaging
the outer product $(Dx)(Dx)^T$ over the $2^d$ diagonal sign matrices $D$ does not change its
integral: entry by entry,
$\int 2^{-d} \sum_D (Dx)(Dx)^T\,d\mu = \int x x^T\,d\mu$.

## Main results

* `sign_averaging_outer_product_mean`: the identity above.

## References

* J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, *Open and closed random walks with
  fixed edgelengths in $\mathbb R^d$*, author version dated 4 June 2018, *Journal of Physics A*
  **51** (2018), 434002, §4.4, proof of Proposition 15, p. 15, the justification for averaging
  over the diagonal sign matrices (not read; unverified)
-/

public section

open MeasureTheory
open scoped Matrix

namespace MathlibExt.Analysis.InnerProductSpace.SignAveragingOuterProduct

/-- Over all sign vectors, $\sum_\varepsilon \varepsilon_i \varepsilon_j$ is $2^d$ when $i = j$
and $0$ otherwise. -/
private theorem sum_signs_mul_signs (d : ℕ) (i j : Fin d) :
    ∑ ε : Fin d → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) = if i = j then (2 : ℝ) ^ d else 0 := by
  split_ifs with hij
  · subst hij
    have h1 : ∀ ε : Fin d → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · let φ : (Fin d → ℤˣ) ≃ (Fin d → ℤˣ) :=
      { toFun := fun ε => Function.update ε i (-ε i)
        invFun := fun ε => Function.update ε i (-ε i)
        left_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk] }
    have hS := Equiv.sum_comp φ (fun ε : Fin d → ℤˣ => ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ))
    have hφ : ∀ ε : Fin d → ℤˣ, ((φ ε i : ℤ) : ℝ) * ((φ ε j : ℤ) : ℝ) =
        -(((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := fun ε => by
      simp [φ, Function.update_of_ne (Ne.symm hij)]
    simp only [hφ, Finset.sum_neg_distrib] at hS
    linarith

/-- The reflection of $\mathbb R^d$ in the $i$-th coordinate hyperplane. -/
private noncomputable def coordReflection {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem coordReflection_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : coordReflection i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [coordReflection, h]

/-- **Sign averaging preserves the spherical outer-product mean.** Let $d \ge 2$ be an integer and
let $\mu$ be the surface measure on the Euclidean unit sphere $S^{d-1}$, normalized to total mass
one. Let $\mathcal D_d$ consist of all diagonal $d \times d$ matrices with each diagonal entry equal
to $1$ or $-1$. With $T$ denoting transpose and the integrals taken entry by entry,

$$
\int_{S^{d-1}} 2^{-d} \sum_{D \in \mathcal D_d} (Dx)(Dx)^T\,d\mu(x)
= \int_{S^{d-1}} x x^T\,d\mu(x).
$$

Here $S^{d-1}$ is `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin d)`, and $\mu$ is
`(μH[d - 1] S)⁻¹ • μH[d - 1].restrict S`: the $(d - 1)$-dimensional Hausdorff measure restricted
to the sphere and divided by its total mass. $\mathcal D_d$ is the image of the sign vectors
`ε : Fin d → ℤˣ` under `Matrix.diagonal`, and the $(i, j)$ entry of $(Dx)(Dx)^T$ is
`Matrix.vecMulVec (D *ᵥ x) (D *ᵥ x) i j`. The hypothesis $d \ge 2$ is kept because the page states
the result for $d \ge 2$; the identity does not need it.

Source: as stated on the repository page `graph/roadmap/Analysis/potential-theory/`
`spherical-means-of-coordinate-products/`
`sign-averaging-preserves-the-spherical-outer-product-mean.md`, which credits J. Cantarella,
K. Chapman, P. Reiter and C. Shonkwiler, *Open and closed random walks with fixed edgelengths in
$\mathbb R^d$*, author version dated 4 June 2018, *Journal of Physics A* **51** (2018), 434002,
§4.4, proof of Proposition 15, p. 15, the justification for averaging over the diagonal sign
matrices (not read; unverified). -/
theorem sign_averaging_outer_product_mean (d : ℕ) (_hd : 2 ≤ d) (i j : Fin d) :
    ∫ x, ((((2 : ℝ) ^ d)⁻¹ • ∑ D ∈ Finset.univ.image
        (fun ε : Fin d → ℤˣ => Matrix.diagonal fun k => ((ε k : ℤ) : ℝ)),
          Matrix.vecMulVec (D *ᵥ ⇑x) (D *ᵥ ⇑x)) i j)
        ∂((μH[(d : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
          (μH[(d : ℝ) - 1]).restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ∫ x, Matrix.vecMulVec ⇑x ⇑x i j
        ∂((μH[(d : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
          (μH[(d : ℝ) - 1]).restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  set μ := (μH[(d : ℝ) - 1] S)⁻¹ • (μH[(d : ℝ) - 1]).restrict S
  -- Pointwise, the average is the diagonal part of the outer product.
  have hinj : Function.Injective (fun ε : Fin d → ℤˣ =>
      (Matrix.diagonal fun k => ((ε k : ℤ) : ℝ) : Matrix (Fin d) (Fin d) ℝ)) := by
    intro ε ε' h
    funext k
    have := congrFun (congrFun h k) k
    simp only [Matrix.diagonal_apply_eq, Int.cast_inj, Units.val_inj] at this
    exact this
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ((((2 : ℝ) ^ d)⁻¹ • ∑ D ∈ Finset.univ.image
        (fun ε : Fin d → ℤˣ => Matrix.diagonal fun k => ((ε k : ℤ) : ℝ)),
          Matrix.vecMulVec (D *ᵥ ⇑x) (D *ᵥ ⇑x)) i j) = if i = j then x i * x j else 0 := by
    intro x
    rw [Finset.sum_image (fun ε _ ε' _ h => hinj h)]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal,
      smul_eq_mul]
    have : ∀ ε : Fin d → ℤˣ, ((ε i : ℤ) : ℝ) * x i * (((ε j : ℤ) : ℝ) * x j) =
        (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * (x i * x j) := fun ε => by ring
    simp only [this, ← Finset.sum_mul, sum_signs_mul_signs]
    split_ifs
    · field_simp
    · simp
  simp only [hpt]
  split_ifs with hij
  · rfl
  -- Off the diagonal, the reflection in the `i`-th coordinate hyperplane changes the sign.
  rw [integral_zero]
  set R := coordReflection i
  have hRS : R ⁻¹' S = S := by
    ext x
    simp [S, R]
  have hmp : MeasurePreserving R μ μ := by
    have h1 :=
      (R.toIsometryEquiv.measurePreserving_hausdorffMeasure ((d : ℝ) - 1)).restrict_preimage
        (s := S) Metric.isClosed_sphere.measurableSet
    rw [show (R.toIsometryEquiv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = R from rfl,
      hRS] at h1
    refine ⟨R.continuous.measurable, ?_⟩
    rw [Measure.map_smul, h1.map_eq]
    exact R.continuous.measurable.aemeasurable
  have hcomp := hmp.integral_comp R.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin d) => Matrix.vecMulVec ⇑x ⇑x i j)
  simp only [Matrix.vecMulVec_apply] at hcomp ⊢
  have hR : ∀ x : EuclideanSpace ℝ (Fin d), R x i * R x j = -(x i * x j) := fun x => by
    simp [R, coordReflection_apply, Ne.symm hij]
  simp only [hR, integral_neg] at hcomp
  linarith

end MathlibExt.Analysis.InnerProductSpace.SignAveragingOuterProduct
