/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.KatoTemple
public import MathlibExt.Analysis.Matrix.RayleighResidualGap

/-!
# Rayleigh quotient error and the spectral gap

For a Hermitian matrix, the distance from the Rayleigh quotient of a unit vector to a nearest
eigenvalue is at most the squared norm of the residual divided by the gap that separates the
Rayleigh quotient from the other eigenvalues.

The proof takes the interval of half-width `δ` around the Rayleigh quotient. When the nearest
eigenvalue lies strictly inside, it is the only eigenvalue there, and the Kato–Temple
inequality `WantedExt.Analysis.KatoTempleWanted.kato_temple` gives the bound. When it lies on
the boundary, no eigenvalue lies inside, and `Matrix.IsHermitian.rayleigh_residual_gap` gives
`δ ^ 2 ≤ ‖r‖ ^ 2`, which is the bound.

The statement takes the conventions of these two results: the action `A.toEuclideanLin` on
Euclidean space, the Rayleigh form `rayleighForm`, and eigenvalues as real numbers `μ` with
`HasEigenvalue (μ : ℂ)`; the gap `δ` is fixed by `IsLeast`. The same gap appears in
`Matrix.IsHermitian.residual_bound_eigenspace`, which bounds by `‖r‖ / δ` the distance from `u` to
the eigenspace of a nearest eigenvalue and writes the gap as the least distance over the finite set
of values of `hA.eigenvalues`, and `Matrix.IsHermitian.exists_eigenvalue_norm_sub_le_residual`
gives, for any complex number `μ`, an eigenvalue within `‖A u - μ • u‖` of `μ`.
-/

@[expose] public section

open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)

namespace Matrix.IsHermitian

/-- **Rayleigh quotient error and the spectral gap.** Take a Hermitian complex matrix $A$ indexed
by a finite type, a unit vector $\tilde u$, its Rayleigh quotient
$\tilde\lambda = \tilde u^* A \tilde u$ and its residual $r = A\tilde u - \tilde\lambda \tilde u$,
with the Euclidean norm. All eigenvalues of $A$ are real. Suppose that an eigenvalue $\lambda$ of
$A$ lies at the least possible distance from $\tilde\lambda$, that $A$ has an eigenvalue other than
$\lambda$, and that $\delta$ is the smallest of the distances $|\mu - \tilde\lambda|$ over the
eigenvalues $\mu \ne \lambda$ of $A$. Then

$$|\tilde\lambda - \lambda| \le \frac{\|r\|^2}{\delta}.$$

Source: [Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition (§3.2.2,
Lemma 3.2 and Theorem 3.8, p. 62, and Corollary 3.4, p. 63)][saad2011numerical]. -/
theorem abs_rayleighForm_sub_le_sq_norm_residual_div_gap {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n)
    (hu : ‖u‖ = 1) (lam δ : ℝ) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    T.HasEigenvalue (lam : ℂ) →
    (∀ μ : ℝ, T.HasEigenvalue (μ : ℂ) → |ρ - lam| ≤ |ρ - μ|) →
    IsLeast {d : ℝ | ∃ μ : ℝ, T.HasEigenvalue (μ : ℂ) ∧ μ ≠ lam ∧ d = |μ - ρ|} δ →
    |ρ - lam| ≤ ‖r‖ ^ 2 / δ := by
  intro T ρ r hlam hclose hδ
  obtain ⟨⟨μ₀, hμ₀, hμ₀ne, hδμ₀⟩, hδmin⟩ := hδ
  -- The other eigenvalues lie at distance at least `δ` from `ρ`.
  have hfar : ∀ μ : ℝ, T.HasEigenvalue (μ : ℂ) → μ ≠ lam → δ ≤ |μ - ρ| :=
    fun μ hμ hne => hδmin ⟨μ, hμ, hne, rfl⟩
  -- The nearest eigenvalue lies within `δ`.
  have hle : |ρ - lam| ≤ δ := by
    rw [hδμ₀, abs_sub_comm μ₀ ρ]
    exact hclose μ₀ hμ₀
  -- The gap is positive: otherwise `lam = ρ = μ₀`.
  have hpos : 0 < δ := by
    rcases (abs_nonneg (μ₀ - ρ)).lt_or_eq with h | h
    · rw [hδμ₀]
      exact h
    · exfalso
      have h1 : μ₀ = ρ := sub_eq_zero.mp (abs_eq_zero.mp h.symm)
      have h2 : |ρ - lam| ≤ 0 := by
        have := hclose μ₀ hμ₀
        rwa [h1, sub_self, abs_zero] at this
      have h3 : ρ - lam = 0 := abs_nonpos_iff.mp h2
      exact hμ₀ne (by linarith)
  have hρ : ρ ∈ Set.Ioo (ρ - δ) (ρ + δ) := ⟨by linarith, by linarith⟩
  rcases hle.lt_or_eq with hlt | heq
  · -- Strictly inside: the Kato–Temple inequality on `(ρ - δ, ρ + δ)`.
    have hin : lam ∈ Set.Ioo (ρ - δ) (ρ + δ) := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    have huniq : ∀ μ ∈ Set.Ioo (ρ - δ) (ρ + δ), T.HasEigenvalue (μ : ℂ) → μ = lam := by
      intro μ hμ hμe
      by_contra hne
      have hd : |μ - ρ| < δ := abs_lt.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      linarith [hfar μ hμe hne]
    obtain ⟨h1, h2⟩ :=
      WantedExt.Analysis.KatoTempleWanted.kato_temple hA u hu (ρ - δ) (ρ + δ) lam hρ hin hlam
        huniq
    have e1 : ρ - (ρ - δ) = δ := by ring
    have e2 : ρ + δ - ρ = δ := by ring
    rw [e1] at h1
    rw [e2] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  · -- On the boundary: no eigenvalue inside, and the residual bound gives `δ ^ 2 ≤ ‖r‖ ^ 2`.
    have hgap : ∀ t ∈ Set.Ioo (ρ - δ) (ρ + δ), ¬ T.HasEigenvalue (t : ℂ) := by
      intro t ht hte
      have hd : |t - ρ| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      by_cases htl : t = lam
      · rw [htl, abs_sub_comm] at hd
        linarith
      · linarith [hfar t hte htl]
    have h := rayleigh_residual_gap hA u hu (ρ - δ) (ρ + δ) hρ hgap
    have e : (ρ + δ - ρ) * (ρ - (ρ - δ)) = δ * δ := by ring
    rw [e] at h
    rw [heq, le_div_iff₀ hpos]
    exact h

end Matrix.IsHermitian
