/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.LinearAlgebra.Matrix.Orthogonalizes
import Mathlib.Tactic

/-!
# Penalized least squares with a matrix penalty

For a real matrix `M : Matrix ν ι ℝ`, data `y : ν → ℝ`, a positive definite matrix
`Λ : Matrix ι ι ℝ` and `β > 0`, the penalized least-squares objective
`‖y - M w‖² + β wᵀ Λ w` has the unique minimizer `(Mᵀ M + β Λ)⁻¹ Mᵀ y`
(`penalizedEstimate`, `penalizedObjective_penalizedEstimate_lt`). With `Λ = 1` and rows indexed by
`Fin m`, the objective and the estimate are `ridge` and `ridgeEstimate`
(`penalizedObjective_one`, `penalizedEstimate_one`).

Let `Φ : Matrix σ ι ℝ` have null space `G`, and let `Θ` be a complement of `G`. For indices
`X : ν → σ`, the rows of `Φ` at `X` form the matrix `Φ.submatrix X id`. A `Λ` that orthogonalizes
`Θ` and `G` (`Matrix.Orthogonalizes`) puts every penalized estimate for these rows in `Θ`
(`penalizedEstimate_mem_of_orthogonalizes`). If moreover `Φ` is onto, `Δ` is positive definite and
`Λ = Φᵀ Δ Φ + Bᵀ B` with `B` of null space `Θ`, then `Φ` maps the penalized estimate for the rows of
`Φ` at `X` with penalty `Λ` to the penalized estimate for the rows of the identity matrix at `X`
with penalty `Δ` (`mulVec_penalizedEstimate_of_eq_add`). With `Δ = K⁻¹` for a positive definite `K`,
that estimate is `K_{*X} (K_{XX} + β I)⁻¹ y`, where `K_{*X}` and `K_{XX}` are the columns of `K` at
`X` and its rows and columns at `X` (`penalizedEstimate_submatrix_one_inv`).

## Main definitions

* `penalizedObjective M y Λ β w`: the objective `‖y - M w‖² + β wᵀ Λ w`.
* `penalizedEstimate M y Λ β`: the vector `(Mᵀ M + β Λ)⁻¹ Mᵀ y`.

## Main results

* `penalizedObjective_penalizedEstimate_lt`, `isMinOn_penalizedObjective` and
  `eq_penalizedEstimate_of_le`: the penalized estimate is the unique minimizer of the objective.
* `penalizedObjective_one`, `penalizedEstimate_one`: the identity penalty gives ridge regression.
* `penalizedEstimate_mem_of_orthogonalizes`: an orthogonalizing penalty keeps the estimate in the
  complement.
* `mulVec_penalizedEstimate_of_eq_add`: the estimates in weight space and in function space
  correspond.
* `penalizedEstimate_submatrix_one_inv`: the estimate in function space with penalty `K⁻¹` is the
  kernel formula `K_{*X} (K_{XX} + β I)⁻¹ y`.

## Implementation notes

The statements follow Petti, Martí-Gómez, Kinney, Zhou and McCandlish, who state them for the
design matrix of sequence space, whose null space is the space of gauge freedoms, and for training
sequences; here `Φ` is any real matrix and `X` any family of indices, repetitions allowed. Their
Definition 3 defines the penalized estimate as the minimizer of the objective; here it is the
closed form, and `penalizedObjective_penalizedEstimate_lt` shows that it is the unique minimizer.
The orthogonalization criterion for the penalties is `Matrix.orthogonalizes_iff`
(`MathlibExt/LinearAlgebra/Matrix/Orthogonalizes`).

## References

* S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
  biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
  J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692):
  Definition 3 (Sect. 2.2), Lemmas 1, 3 and 5 and Eq. (4) (Sects. 3.1 and 3.2), and Definition 4
  with Eq. (3) (Sect. 2.3).
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Cslib.MachineLearning.LeastSquares

variable {ι ν σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]

omit [DecidableEq ι] in
/-- **Penalized least-squares objective.** For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ`, a real number `β` and a vector `w : ι → ℝ`, the value
$\|y - M w\|^2 + \beta\, w^{\mathsf T} \Lambda w$, where $\|\cdot\|$ is the Euclidean norm.

Source: introduced here, for the objective of Definition 3 of S. Petti, C. Martí-Gómez, J. B.
Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space:
relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026),
article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is stated there for the rows of
the sequence design matrix at the training sequences and a positive definite `Λ`. -/
def penalizedObjective (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ)
    (w : ι → ℝ) : ℝ :=
  (y - M *ᵥ w) ⬝ᵥ (y - M *ᵥ w) + β * (w ⬝ᵥ Λ *ᵥ w)

/-- **Penalized least-squares estimate.** For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ` and a real number `β`, the vector
$(M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$, with Mathlib's inverse, which is $0$ for a
singular matrix.

Source: introduced here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S.
Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J.
Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is defined
there as the minimizer of the objective, for a positive definite `Λ`. -/
noncomputable def penalizedEstimate (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ) :
    ι → ℝ :=
  (Mᵀ * M + β • Λ)⁻¹ *ᵥ (Mᵀ *ᵥ y)

omit [Fintype ι] [DecidableEq ι] in
private theorem posDef_normal {M : Matrix ν ι ℝ} {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) {β : ℝ}
    (hβ : 0 < β) : (Mᵀ * M + β • Λ).PosDef := by
  have h1 : (Mᵀ * M).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  rw [add_comm]
  exact (hΛ.smul hβ).add_posSemidef h1

omit [DecidableEq ι] in
private theorem penalizedObjective_eq (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ)
    (w : ι → ℝ) : penalizedObjective M y Λ β w =
      y ⬝ᵥ y - 2 * (w ⬝ᵥ Mᵀ *ᵥ y) + w ⬝ᵥ (Mᵀ * M + β • Λ) *ᵥ w := by
  have h1 : w ⬝ᵥ Mᵀ *ᵥ y = (M *ᵥ w) ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h2 : (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (Mᵀ * M) *ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec w Mᵀ, vecMul_transpose]
  unfold penalizedObjective
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, ← h2, h1]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y (M *ᵥ w)]
  ring

private theorem penalizedObjective_eq_add {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) (w : ι → ℝ) :
    penalizedObjective M y Λ β w = penalizedObjective M y Λ β (penalizedEstimate M y Λ β) +
      (w - penalizedEstimate M y Λ β) ⬝ᵥ (Mᵀ * M + β • Λ) *ᵥ (w - penalizedEstimate M y Λ β) := by
  set H := Mᵀ * M + β • Λ with hHdef
  set w₀ := penalizedEstimate M y Λ β with hw₀
  have hHpd : H.PosDef := posDef_normal hΛ hβ
  have hHs : H.IsSymm := hHpd.isHermitian.isSymm
  have hHw : H *ᵥ w₀ = Mᵀ *ᵥ y := by
    rw [hw₀, penalizedEstimate, mulVec_mulVec, ← hHdef,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hHpd.isUnit), one_mulVec]
  rw [penalizedObjective_eq, penalizedObjective_eq, ← hHw]
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub]
  rw [hHs.dotProduct_mulVec_comm (x := w₀) (y := w)]
  ring

/-- **The penalized estimate is the unique minimizer.** For a real matrix `M : Matrix ν ι ℝ`, a
vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and $\beta > 0$, the penalized
estimate $w^* = (M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$ gives the objective
$\|y - M w\|^2 + \beta\, w^{\mathsf T} \Lambda w$ a strictly smaller value than every other vector
`w`: it is the unique minimizer of the objective.

Source: derived here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S.
Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J.
Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2; its Eq. (4) and
Lemma 3 (Sect. 3.2) give this closed form for $\Lambda = W^{-1}$ and $\beta = \sigma_n^2$. -/
theorem penalizedObjective_penalizedEstimate_lt {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) {w : ι → ℝ} (hw : w ≠ penalizedEstimate M y Λ β) :
    penalizedObjective M y Λ β (penalizedEstimate M y Λ β) < penalizedObjective M y Λ β w := by
  rw [penalizedObjective_eq_add hΛ hβ w]
  have h := (posDef_normal (M := M) hΛ hβ).dotProduct_mulVec_pos (sub_ne_zero.2 hw)
  simp only [star_trivial] at h
  linarith

/-- **The penalized estimate minimizes the objective.** For a real matrix `M : Matrix ν ι ℝ`, a
vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and $\beta > 0$, the objective
$w \mapsto \|y - M w\|^2 + \beta\, w^{\mathsf T} \Lambda w$ attains its minimum over all vectors `w`
at the penalized estimate $(M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$.

Source: derived here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S.
Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J.
Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2. -/
theorem isMinOn_penalizedObjective {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) :
    IsMinOn (penalizedObjective M y Λ β) Set.univ (penalizedEstimate M y Λ β) := by
  intro w _
  by_cases hw : w = penalizedEstimate M y Λ β
  · rw [hw]
    exact le_rfl
  · exact (penalizedObjective_penalizedEstimate_lt hΛ hβ hw).le

/-- **Minimizers of the objective are the penalized estimate.** For a real matrix
`M : Matrix ν ι ℝ`, a vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and
$\beta > 0$, a vector `w` at which the objective $\|y - M v\|^2 + \beta\, v^{\mathsf T} \Lambda v$
is at most its value at every vector `v` is the penalized estimate
$(M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$.

Source: derived here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S.
Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J.
Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2. -/
theorem eq_penalizedEstimate_of_le {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) {w : ι → ℝ}
    (hw : ∀ v, penalizedObjective M y Λ β w ≤ penalizedObjective M y Λ β v) :
    w = penalizedEstimate M y Λ β := by
  by_contra hne
  exact absurd (hw (penalizedEstimate M y Λ β))
    (not_le.2 (penalizedObjective_penalizedEstimate_lt hΛ hβ hne))

omit [Fintype ν] in
private theorem submatrix_id_mulVec {κ : Type*} [Fintype κ] (Φ : Matrix σ κ ℝ) (X : ν → σ)
    (w : κ → ℝ) :
    Φ.submatrix X id *ᵥ w = (Φ *ᵥ w) ∘ X := by
  ext i
  simp [mulVec, dotProduct]

omit [Fintype ν] in
private theorem submatrix_one_mulVec [Fintype σ] [DecidableEq σ] (X : ν → σ) (f : σ → ℝ) :
    ((1 : Matrix σ σ ℝ).submatrix X id) *ᵥ f = f ∘ X := by
  rw [submatrix_id_mulVec, one_mulVec]

omit [DecidableEq ι] [Fintype ν] in
private theorem dotProduct_add_mulVec_add {Λ : Matrix ι ι ℝ} (hΛs : Λ.IsSymm) (θ g : ι → ℝ) :
    (θ + g) ⬝ᵥ Λ *ᵥ (θ + g) = θ ⬝ᵥ Λ *ᵥ θ + 2 * (θ ⬝ᵥ Λ *ᵥ g) + g ⬝ᵥ Λ *ᵥ g := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hΛs.dotProduct_mulVec_comm (x := g) (y := θ)]
  ring

/-- **Orthogonalizing matrices keep the estimate in the complement.** For a real matrix
`Φ : Matrix σ ι ℝ` with null space `G`, a complement `Θ` of `G` in `ι → ℝ` and a matrix
`Λ : Matrix ι ι ℝ` that orthogonalizes `Θ` and `G`, for all indices `X : ν → σ`, data `y : ν → ℝ`
and $\beta > 0$ the penalized estimate for the rows of `Φ` at `X`, with penalty `Λ`, lies in `Θ`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 1 (Sect. 3.1),
which is stated there for the design matrix of sequence space and training sequences. -/
theorem penalizedEstimate_mem_of_orthogonalizes {Φ : Matrix σ ι ℝ} {Θ : Submodule ℝ (ι → ℝ)}
    (hΘ : IsCompl Θ (LinearMap.ker (toLin' Φ))) {Λ : Matrix ι ι ℝ}
    (hΛ : Orthogonalizes Λ Θ (LinearMap.ker (toLin' Φ))) (X : ν → σ) (y : ν → ℝ) {β : ℝ}
    (hβ : 0 < β) : penalizedEstimate (Φ.submatrix X id) y Λ β ∈ Θ := by
  classical
  set w₀ := penalizedEstimate (Φ.submatrix X id) y Λ β with hw₀
  obtain ⟨θ, hθ, g, hg, hθg⟩ := Submodule.mem_sup.1 (hΘ.sup_eq_top ▸ Submodule.mem_top (x := w₀))
  have hΦg : Φ *ᵥ g = 0 := by rwa [LinearMap.mem_ker, toLin'_apply] at hg
  have hXg : Φ.submatrix X id *ᵥ g = 0 := by
    ext i
    have := congrFun hΦg (X i)
    simpa [mulVec, dotProduct] using this
  have hΛs : Λ.IsSymm := hΛ.1.isHermitian.isSymm
  have hgg : 0 ≤ g ⬝ᵥ Λ *ᵥ g := by
    simpa using hΛ.1.posSemidef.dotProduct_mulVec_nonneg g
  have hle : penalizedObjective (Φ.submatrix X id) y Λ β θ ≤
      penalizedObjective (Φ.submatrix X id) y Λ β w₀ := by
    rw [← hθg]
    unfold penalizedObjective
    rw [mulVec_add, hXg, add_zero, dotProduct_add_mulVec_add hΛs, hΛ.2 θ hθ g hg]
    nlinarith
  by_contra hmem
  have hne : θ ≠ w₀ := fun h => hmem (h ▸ hθ)
  exact absurd hle (not_le.2 (penalizedObjective_penalizedEstimate_lt hΛ.1 hβ hne))

/-- **Estimates in weight space and in function space.** Let `Φ : Matrix σ ι ℝ` be a real matrix
that maps `ι → ℝ` onto `σ → ℝ`, with null space `G`; let `Θ` be a complement of `G`, `Δ` a positive
definite matrix on `σ` and `B` a real matrix with `ι` columns and null space `Θ`. Then for all
indices `X : ν → σ`, data `y : ν → ℝ` and $\beta > 0$, `Φ` maps the penalized estimate for the rows
of `Φ` at `X`, with penalty $\Phi^{\mathsf T} \Delta \Phi + B^{\mathsf T} B$, to the penalized
estimate for the rows of the identity matrix at `X`, with penalty `Δ`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 5 (Sect. 3.2),
with Claim 2 (Sect. A.1), which are stated there for the design matrix of sequence space and
training sequences. -/
theorem mulVec_penalizedEstimate_of_eq_add [Fintype σ] [DecidableEq σ] {Φ : Matrix σ ι ℝ}
    (hΦ : Function.Surjective (toLin' Φ)) {Θ : Submodule ℝ (ι → ℝ)}
    (hΘ : IsCompl Θ (LinearMap.ker (toLin' Φ))) {Δ : Matrix σ σ ℝ} (hΔ : Δ.PosDef)
    {m : Type*} [Fintype m] (B : Matrix m ι ℝ) (hB : LinearMap.ker (toLin' B) = Θ)
    (X : ν → σ) (y : ν → ℝ) {β : ℝ} (hβ : 0 < β) :
    Φ *ᵥ penalizedEstimate (Φ.submatrix X id) y (Φᵀ * Δ * Φ + Bᵀ * B) β =
      penalizedEstimate ((1 : Matrix σ σ ℝ).submatrix X id) y Δ β := by
  classical
  have horth := orthogonalizes_transpose_mul_mul_add hΘ hΔ B hB
  set Λ := Φᵀ * Δ * Φ + Bᵀ * B with hΛ
  set w₀ := penalizedEstimate (Φ.submatrix X id) y Λ β with hw₀
  have hw₀mem : w₀ ∈ Θ := penalizedEstimate_mem_of_orthogonalizes hΘ horth X y hβ
  -- On `Θ`, the penalty is the function-space penalty of the image.
  have hpen : ∀ θ ∈ Θ, θ ⬝ᵥ Λ *ᵥ θ = (Φ *ᵥ θ) ⬝ᵥ Δ *ᵥ (Φ *ᵥ θ) := by
    intro θ hθ
    have hBθ : B *ᵥ θ = 0 := by
      rw [← hB, LinearMap.mem_ker, toLin'_apply] at hθ; exact hθ
    rw [hΛ, add_mulVec, dotProduct_add, ← mulVec_mulVec θ Bᵀ B, hBθ, mulVec_zero, dotProduct_zero,
      add_zero, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec θ Φᵀ, vecMul_transpose]
  have hobj : ∀ θ ∈ Θ, penalizedObjective (Φ.submatrix X id) y Λ β θ =
      penalizedObjective ((1 : Matrix σ σ ℝ).submatrix X id) y Δ β (Φ *ᵥ θ) := by
    intro θ hθ
    unfold penalizedObjective
    rw [hpen θ hθ, submatrix_id_mulVec, submatrix_one_mulVec]
  apply eq_penalizedEstimate_of_le hΔ hβ
  intro f
  obtain ⟨w, hw⟩ := hΦ f
  rw [toLin'_apply] at hw
  obtain ⟨θ, hθ, g, hg, hθg⟩ := Submodule.mem_sup.1 (hΘ.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hΦg : Φ *ᵥ g = 0 := by rwa [LinearMap.mem_ker, toLin'_apply] at hg
  have hΦθ : Φ *ᵥ θ = f := by rw [← hw, ← hθg, mulVec_add, hΦg, add_zero]
  rw [← hobj w₀ hw₀mem, ← hΦθ, ← hobj θ hθ]
  exact isMinOn_penalizedObjective horth.1 hβ (Set.mem_univ θ)

omit [Fintype ν] in
private theorem submatrix_one_mul [Fintype σ] [DecidableEq σ] {κ : Type*} (X : ν → σ)
    (K : Matrix σ κ ℝ) : ((1 : Matrix σ σ ℝ).submatrix X id) * K = K.submatrix X id := by
  calc ((1 : Matrix σ σ ℝ).submatrix X id) * K =
        (1 : Matrix σ σ ℝ).submatrix X id * K.submatrix id id := by
        rw [submatrix_id_id]
    _ = ((1 : Matrix σ σ ℝ) * K).submatrix X id :=
        (submatrix_mul _ _ _ _ _ Function.bijective_id).symm
    _ = K.submatrix X id := by rw [Matrix.one_mul]

omit [Fintype ν] in
private theorem mul_submatrix_one_transpose [Fintype σ] [DecidableEq σ] (X : ν → σ)
    (K : Matrix σ σ ℝ) : K * ((1 : Matrix σ σ ℝ).submatrix X id)ᵀ = K.submatrix id X := by
  calc K * ((1 : Matrix σ σ ℝ).submatrix X id)ᵀ =
        K.submatrix id id * (1 : Matrix σ σ ℝ).submatrix id X := by
        rw [submatrix_id_id, transpose_submatrix, transpose_one]
    _ = (K * 1).submatrix id X := (submatrix_mul _ _ _ _ _ Function.bijective_id).symm
    _ = K.submatrix id X := by rw [Matrix.mul_one]

/-- **The estimate in function space with an inverse kernel.** For a positive definite matrix
`K : Matrix σ σ ℝ`, indices `X : ν → σ`, data `y : ν → ℝ` and $\beta > 0$, the penalized estimate
for the rows of the identity matrix at `X`, with penalty $K^{-1}$, is
$K_{*X} (K_{XX} + \beta I)^{-1} y$, where $K_{*X}$ is the matrix of the columns of `K` at `X` and
$K_{XX}$ that of its rows and columns at `X`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Definition 4 with Eq.
(3), and Lemma 3 (Sects. 2.3 and 3.2), which state it for $\beta = \sigma_n^2$, the noise variance
of Gaussian-process regression: the mean of the posterior (3) is the maximum a posteriori estimate,
and Lemma 3, for the identity matrix as design, makes that estimate the minimizer of the penalized
objective with penalty $K^{-1}$. -/
theorem penalizedEstimate_submatrix_one_inv [Fintype σ] [DecidableEq σ] [DecidableEq ν]
    {K : Matrix σ σ ℝ} (hK : K.PosDef) (X : ν → σ) (y : ν → ℝ) {β : ℝ} (hβ : 0 < β) :
    penalizedEstimate ((1 : Matrix σ σ ℝ).submatrix X id) y K⁻¹ β =
      (K.submatrix id X * (K.submatrix X X + β • 1)⁻¹) *ᵥ y := by
  set S := ((1 : Matrix σ σ ℝ).submatrix X id) with hS
  set H := Sᵀ * S + β • K⁻¹ with hH
  set N := K.submatrix X X + β • (1 : Matrix ν ν ℝ) with hN
  have hKdet : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK.isUnit
  have hHpd : H.PosDef := posDef_normal hK.inv hβ
  have hHdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hHpd.isUnit
  have hSKS : S * K * Sᵀ = K.submatrix X X := by
    rw [Matrix.mul_assoc, hS, mul_submatrix_one_transpose, submatrix_one_mul]
    rfl
  have hNpd : N.PosDef := by
    have h1 : (S * K * Sᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hK.posSemidef.mul_mul_conjTranspose_same S
    rw [hN, ← hSKS, add_comm]
    exact (PosDef.one.smul hβ).add_posSemidef h1
  have hNdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hNpd.isUnit
  have hKS : K * Sᵀ = K.submatrix id X := mul_submatrix_one_transpose X K
  have key : H * (K * Sᵀ) = Sᵀ * N := by
    rw [hH, hN, ← hSKS, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, ← Matrix.mul_assoc K⁻¹, nonsing_inv_mul K hKdet, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have key2 : H⁻¹ * Sᵀ = K * Sᵀ * N⁻¹ := by
    calc H⁻¹ * Sᵀ = H⁻¹ * (Sᵀ * N) * N⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv N hNdet, Matrix.mul_one]
      _ = H⁻¹ * (H * (K * Sᵀ)) * N⁻¹ := by rw [key]
      _ = K * Sᵀ * N⁻¹ := by
          rw [← Matrix.mul_assoc H⁻¹, nonsing_inv_mul H hHdet, Matrix.one_mul]
  rw [penalizedEstimate, ← hH, mulVec_mulVec, key2, hKS]

omit [Fintype ν] in
/-- **The ridge objective is a penalized objective.** For a real matrix `X` with `m` rows and
columns indexed by a finite type `ι`, responses `y : Fin m → ℝ`, a real number $\lambda$ and a
vector `θ : ι → ℝ`, the penalized objective with the identity matrix as penalty is the ridge
objective $\|y - X \theta\|^2 + \lambda \|\theta\|^2$.

Source: derived here. -/
theorem penalizedObjective_one {m : ℕ} (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (θ : ι → ℝ) : penalizedObjective X y 1 lam θ = ridge X y lam θ := by
  rw [penalizedObjective, ridge, rss, one_mulVec]

omit [Fintype ν] in
/-- **The ridge estimate is a penalized estimate.** For a real matrix `X` with `m` rows and columns
indexed by a finite type `ι`, responses `y : Fin m → ℝ` and a real number $\lambda$, the penalized
estimate with the identity matrix as penalty is the ridge estimate
$(X^{\mathsf T} X + \lambda I)^{-1} X^{\mathsf T} y$.

Source: derived here. -/
theorem penalizedEstimate_one {m : ℕ} (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (lam : ℝ) :
    penalizedEstimate X y 1 lam = ridgeEstimate X y lam :=
  rfl

end Cslib.MachineLearning.LeastSquares
