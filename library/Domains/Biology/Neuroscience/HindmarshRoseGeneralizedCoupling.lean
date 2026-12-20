/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.HindmarshRoseModes
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-!
# Generalized coupling and the quadratic mode criterion for Hindmarsh–Rose networks

Zheng et al. couple Hindmarsh–Rose neurons through the generalized network operator
`L = A - q · diag(deg)`, where `A` is the symmetric weight matrix and `deg` its row sums; `q = 1`
is ordinary difference coupling, the case `HindmarshRoseModes` treats. This file states two
further parts of their analysis:

* `generalizedLaplacian_spectrum`: `L` is symmetric, has an orthonormal basis of real
  eigenvectors, and sends the constant vector to `(1 - q) · deg` (so for `q ≠ 1` the coupling does
  not vanish on a constant vector at a vertex of nonzero degree).
* `coefficients_quadratic`: as functions of a real parameter `Λ`, the linear and constant
  coefficients of the zero-delay modal cubic (`coefficients`) are quadratics with leading
  coefficients `d₁ d₂` and `r d₁ d₂`, and when `d₁ d₂ > 0` the set where each is negative is an
  open interval, possibly empty, that is nonempty exactly when the quadratic is negative at its
  vertex.

Neither statement asserts that a network eigenvalue lies in such an interval, and nothing is said
about the delayed system.

## References

* Q. Zheng, J. Shen, R. Zhang, L. Guan and Y. Xu, "Spatiotemporal Patterns in a General
  Networked Hindmarsh-Rose Model", Frontiers in Physiology 13 (2022), 936982, system (3) and the
  operator `L` defined after it, and the polynomials `p₁`, `p₂` with coefficients `b₁, b₂, b₃` and
  `c₁, c₂, c₃` under conditions H1 and H2, <https://doi.org/10.3389/fphys.2022.936982>.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.HindmarshRoseModes

open Matrix

variable {n : ℕ}

/-- **Generalized network Laplacian.** For a network with symmetric weights `Aᵢⱼ` and a real
parameter `q`, the generalized Laplacian is `L = A - q · diag(deg)` with `degᵢ = ∑ₖ Aᵢₖ`:
its entries are `Lᵢⱼ = Aᵢⱼ - q δᵢⱼ ∑ₖ Aᵢₖ`.

Source: Q. Zheng, J. Shen, R. Zhang, L. Guan and Y. Xu, "Spatiotemporal Patterns in a General
Networked Hindmarsh-Rose Model", Frontiers in Physiology 13 (2022), 936982, the operator `L`
defined after system (3), printed there as `Lᵢⱼ = Aᵢⱼ - q ∑ⱼ Aᵢⱼ`; the factor `δᵢⱼ` is read from
the coupling `∑ⱼ Aᵢⱼ (xⱼ - q xᵢ)` of system (3), <https://doi.org/10.3389/fphys.2022.936982>. -/
noncomputable def generalizedLaplacian (G : Network n) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  G.weight - q • diagonal fun i => ∑ k, G.weight i k

/-- **Spectrum of the generalized network Laplacian.** For a network with symmetric weights `Aᵢⱼ`,
row sums `degᵢ = ∑ₖ Aᵢₖ` and any real `q`, the generalized Laplacian `L = A - q · diag(deg)` is
symmetric; there are real numbers `Λₖ` and an orthonormal basis `vₖ` of the Euclidean space `ℝⁿ`
with `L vₖ = Λₖ vₖ` for every `k`; and `L` sends the constant vector `1` to `(1 - q) · deg`.

Source: Q. Zheng, J. Shen, R. Zhang, L. Guan and Y. Xu, "Spatiotemporal Patterns in a General
Networked Hindmarsh-Rose Model", Frontiers in Physiology 13 (2022), 936982, the operator `L` and
its eigenpairs `(Λₖ, vᵏ)` defined after system (3), <https://doi.org/10.3389/fphys.2022.936982>.
The symmetry, the orthonormality of the eigenbasis and the image of the constant vector are
derived here. -/
theorem generalizedLaplacian_spectrum (G : Network n) (q : ℝ) :
    (generalizedLaplacian G q).IsSymm ∧
    (∃ (Λ : Fin n → ℝ) (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
      ∀ k, generalizedLaplacian G q *ᵥ ⇑(v k) = Λ k • ⇑(v k)) ∧
    generalizedLaplacian G q *ᵥ (fun _ => 1) = (fun i => (1 - q) * ∑ k, G.weight i k) := by
  have hsymm : (generalizedLaplacian G q).IsSymm := by
    unfold generalizedLaplacian
    exact G.symmetric.sub (isSymm_diagonal _ |>.smul q)
  refine ⟨hsymm, ?_, ?_⟩
  · have hH : (generalizedLaplacian G q).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hsymm
    exact ⟨hH.eigenvalues, hH.eigenvectorBasis, hH.mulVec_eigenvectorBasis⟩
  · funext i
    simp [generalizedLaplacian, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      diagonal_apply]

-- The set where a quadratic with positive leading coefficient is negative is an open interval,
-- possibly empty, and it is nonempty exactly when the quadratic is negative at its vertex.
private theorem quadratic_negSet (α β γ : ℝ) (hα : 0 < α) :
    (∃ l u : ℝ, {x : ℝ | α * x ^ 2 + β * x + γ < 0} = Set.Ioo l u) ∧
    ({x : ℝ | α * x ^ 2 + β * x + γ < 0}.Nonempty ↔
      α * (-β / (2 * α)) ^ 2 + β * (-β / (2 * α)) + γ < 0) := by
  set v := -β / (2 * α) with hv
  set m := α * v ^ 2 + β * v + γ with hm
  have hid : ∀ x, α * x ^ 2 + β * x + γ = α * (x - v) ^ 2 + m := by
    intro x
    rw [hm, hv]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · by_cases h : m < 0
    · have hpos : 0 < -m / α := div_pos (neg_pos.mpr h) hα
      set s := Real.sqrt (-m / α) with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hss : s ^ 2 = -m / α := Real.sq_sqrt hpos.le
      refine ⟨v - s, v + s, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hid]
      constructor
      · intro hx
        have h1 : (x - v) ^ 2 < s ^ 2 := by
          rw [hss, lt_div_iff₀ hα]
          nlinarith
        have h2 := abs_lt_of_sq_lt_sq h1 hs0
        constructor <;> linarith [abs_lt.mp h2]
      · rintro ⟨h1, h2⟩
        have h3 : (x - v) ^ 2 < s ^ 2 := sq_lt_sq' (by linarith) (by linarith)
        rw [hss, lt_div_iff₀ hα] at h3
        nlinarith
    · refine ⟨v, v, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hid]
      constructor
      · intro hx
        nlinarith [sq_nonneg (x - v)]
      · rintro ⟨h1, h2⟩
        linarith
  · constructor
    · rintro ⟨x, hx⟩
      simp only [Set.mem_ofPred_eq, hid] at hx
      nlinarith [sq_nonneg (x - v)]
    · intro h
      exact ⟨v, h⟩

/-- **Quadratic dependence of the zero-delay modal coefficients on the spectral parameter.** For
Hindmarsh–Rose parameters `a, b, c, d, I, r, s, x_r` with `r, s > 0`, diffusion strengths
`d₁, d₂ ≥ 0` and a scalar resting state `(x₀, y₀, z₀)`, regard the linear and constant coefficients
of the zero-delay modal cubic (`coefficients`) as functions of a real parameter `Λ`. They are
`b₁ Λ² + b₂ Λ + b₃` and `c₁ Λ² + c₂ Λ + c₃` with
`b₁ = d₁ d₂`, `b₂ = -3 a d₂ x₀² + 2 b d₂ x₀ - r d₁ - r d₂ - d₁`,
`b₃ = 3 a r x₀² + 3 a x₀² - 2 b r x₀ - 2 b x₀ + 2 d x₀ + r s + r`,
`c₁ = r d₁ d₂`, `c₂ = -3 a r d₂ x₀² + 2 b r d₂ x₀ - r s d₂ - r d₁` and
`c₃ = 3 a r x₀² - 2 b r x₀ + 2 d r x₀ + r s`. If `d₁ d₂ > 0`, then for each of the two
coefficients the set of `Λ` at which it is negative is an open interval, possibly empty, and it is
nonempty exactly when the coefficient is negative at the vertex `-b₂ / (2 b₁)`, respectively
`-c₂ / (2 c₁)`. These are sets of real parameters: whether an eigenvalue of a given network lies
in them is a separate question.

Source: Q. Zheng, J. Shen, R. Zhang, L. Guan and Y. Xu, "Spatiotemporal Patterns in a General
Networked Hindmarsh-Rose Model", Frontiers in Physiology 13 (2022), 936982, the polynomials
`p₁(Λₖ) = a₂ + a₃` and `p₂(Λₖ) = a₄ + a₅` under conditions H1 and H2, with the coefficients
`b₁, b₂, b₃` and `c₁, c₂, c₃` stated there, <https://doi.org/10.3389/fphys.2022.936982>. The
interval form and the vertex criterion are derived here. -/
theorem coefficients_quadratic (p : Parameters) (e : Rest p) :
    let b₁ := p.d₁ * p.d₂
    let b₂ := -3 * p.a * p.d₂ * e.x ^ 2 + 2 * p.b * p.d₂ * e.x - p.r * p.d₁ - p.r * p.d₂ - p.d₁
    let b₃ := 3 * p.a * p.r * e.x ^ 2 + 3 * p.a * e.x ^ 2 - 2 * p.b * p.r * e.x - 2 * p.b * e.x +
      2 * p.d * e.x + p.r * p.s + p.r
    let c₁ := p.r * p.d₁ * p.d₂
    let c₂ := -3 * p.a * p.r * p.d₂ * e.x ^ 2 + 2 * p.b * p.r * p.d₂ * e.x - p.r * p.s * p.d₂ -
      p.r * p.d₁
    let c₃ := 3 * p.a * p.r * e.x ^ 2 - 2 * p.b * p.r * e.x + 2 * p.d * p.r * e.x + p.r * p.s
    (∀ Λ : ℝ, (coefficients p e Λ).2.1 = b₁ * Λ ^ 2 + b₂ * Λ + b₃) ∧
    (∀ Λ : ℝ, (coefficients p e Λ).2.2 = c₁ * Λ ^ 2 + c₂ * Λ + c₃) ∧
    (0 < p.d₁ * p.d₂ →
      (∃ l u : ℝ, {Λ : ℝ | (coefficients p e Λ).2.1 < 0} = Set.Ioo l u) ∧
      ({Λ : ℝ | (coefficients p e Λ).2.1 < 0}.Nonempty ↔
        (coefficients p e (-b₂ / (2 * b₁))).2.1 < 0) ∧
      (∃ l u : ℝ, {Λ : ℝ | (coefficients p e Λ).2.2 < 0} = Set.Ioo l u) ∧
      ({Λ : ℝ | (coefficients p e Λ).2.2 < 0}.Nonempty ↔
        (coefficients p e (-c₂ / (2 * c₁))).2.2 < 0)) := by
  intro b₁ b₂ b₃ c₁ c₂ c₃
  have hB : ∀ Λ : ℝ, (coefficients p e Λ).2.1 = b₁ * Λ ^ 2 + b₂ * Λ + b₃ := by
    intro Λ
    simp only [coefficients, voltageShift, recoveryShift, b₁, b₂, b₃]
    ring
  have hC : ∀ Λ : ℝ, (coefficients p e Λ).2.2 = c₁ * Λ ^ 2 + c₂ * Λ + c₃ := by
    intro Λ
    simp only [coefficients, voltageShift, recoveryShift, c₁, c₂, c₃]
    ring
  refine ⟨hB, hC, fun hd => ?_⟩
  have hb₁ : 0 < b₁ := hd
  have hc₁ : 0 < c₁ := by
    have := mul_pos p.rate_pos hd
    simpa [c₁, mul_assoc] using this
  have eB : {Λ : ℝ | (coefficients p e Λ).2.1 < 0} = {Λ : ℝ | b₁ * Λ ^ 2 + b₂ * Λ + b₃ < 0} := by
    ext Λ
    simp only [Set.mem_ofPred_eq, hB]
  have eC : {Λ : ℝ | (coefficients p e Λ).2.2 < 0} = {Λ : ℝ | c₁ * Λ ^ 2 + c₂ * Λ + c₃ < 0} := by
    ext Λ
    simp only [Set.mem_ofPred_eq, hC]
  obtain ⟨hBi, hBn⟩ := quadratic_negSet b₁ b₂ b₃ hb₁
  obtain ⟨hCi, hCn⟩ := quadratic_negSet c₁ c₂ c₃ hc₁
  rw [eB, eC, hB, hC]
  exact ⟨hBi, hBn, hCi, hCn⟩

end Domains.Biology.Neuroscience.HindmarshRoseModes
