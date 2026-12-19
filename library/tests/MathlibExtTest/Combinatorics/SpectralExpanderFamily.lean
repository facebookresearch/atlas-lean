/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SpectralExpanderFamily

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.SpectralExpanderFamily

/-- On one vertex every rotation map is a `(1, |L|, λ)`-spectral expander, for every `λ`: the
graph is connected and there is no second eigenvalue. -/
example {L : Type} [Fintype L] (G : RotationMap (Fin 1) L) (lam : ℝ) :
    G.IsNDLambdaSpectralExpander 1 (Fintype.card L) lam := by
  refine ⟨Fintype.card_fin 1, rfl, ?_, fun h => absurd h (by simp)⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  rw [Subsingleton.elim u v]

/-- No rotation map on the empty vertex set is a spectral expander: it is not connected. -/
example {L : Type} [Fintype L] (G : RotationMap (Fin 0) L) (d : ℕ) (lam : ℝ) :
    ¬ G.IsNDLambdaSpectralExpander 0 d lam := by
  rintro ⟨-, -, hc, -⟩
  exact (hc.nonempty.elim fun v => v.elim0)

/-- The degree is the number of labels: a rotation map with labels `L` is an
`(n, d, λ)`-spectral expander only for `d = |L|`. -/
example {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L) (n d : ℕ)
    (lam : ℝ) (h : G.IsNDLambdaSpectralExpander n d lam) : d = Fintype.card L :=
  h.2.1.symm

/-- The condition is antitone in `λ`: an `(n, d, λ)`-spectral expander is an
`(n, d, μ)`-spectral expander for every `μ ≤ λ`. -/
example {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L) (n d : ℕ)
    {lam mu : ℝ} (hmu : mu ≤ lam) (h : G.IsNDLambdaSpectralExpander n d lam) :
    G.IsNDLambdaSpectralExpander n d mu := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hV => (h.2.2.2 hV).trans ?_⟩
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- An expander family requires the spectral condition at every positive size. -/
example {d : ℕ} {lam : ℝ} {G : (n : ℕ) → RotationMap (Fin n) (Fin d)}
    (h : IsExpanderFamily d lam G) (n : ℕ) (hn : 1 ≤ n) :
    (G n).IsNDLambdaSpectralExpander n d lam :=
  h.1 n hn

/-- The single edge on two vertices, as a rotation map with one label: each vertex is joined to
the other. -/
def edge2 : RotationMap (Fin 2) (Fin 1) where
  rot p := (p.1.rev, p.2)
  rot_rot p := by simp

/-- The adjacency matrix of the single edge on two vertices. -/
theorem adjMatrix_edge2 : edge2.adjMatrix = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjMatrix, edge2]

/-- The second-largest adjacency eigenvalue of the single edge on two vertices is `-1`: the two
eigenvalues have sum the trace `0` and product the determinant `-1`. -/
theorem secondEigenvalue_edge2 :
    (Matrix.isHermitian_iff_isSymm.mpr edge2.adjMatrix_transpose).eigenvalues₀ ⟨1, by simp⟩ =
      -1 := by
  set hA := Matrix.isHermitian_iff_isSymm.mpr edge2.adjMatrix_transpose
  have hsum : hA.eigenvalues₀ ⟨0, by simp⟩ + hA.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    have ht : edge2.adjMatrix.trace = 0 := by
      rw [adjMatrix_edge2]; simp [Matrix.trace_fin_two]
    have h := hA.trace_eq_sum_eigenvalues
    rw [ht] at h
    simp only [RCLike.ofReal_real_eq_id, id] at h
    have h2 : ∑ x, hA.eigenvalues x = ∑ j, hA.eigenvalues₀ j := Equiv.sum_comp _ _
    exact (Fin.sum_univ_two hA.eigenvalues₀).symm.trans (h2.symm.trans h.symm)
  have hprod : hA.eigenvalues₀ ⟨0, by simp⟩ * hA.eigenvalues₀ ⟨1, by simp⟩ = -1 := by
    have hd : edge2.adjMatrix.det = -1 := by
      rw [adjMatrix_edge2]; simp [Matrix.det_fin_two_of]
    have h := hA.det_eq_prod_eigenvalues
    rw [hd] at h
    simp only [RCLike.ofReal_real_eq_id, id] at h
    have h2 : ∏ x, hA.eigenvalues x = ∏ j, hA.eigenvalues₀ j := Equiv.prod_comp _ _
    exact (Fin.prod_univ_two hA.eigenvalues₀).symm.trans (h2.symm.trans h.symm)
  have hle : hA.eigenvalues₀ ⟨1, by simp⟩ ≤ hA.eigenvalues₀ ⟨0, by simp⟩ :=
    hA.eigenvalues₀_antitone (by simp)
  nlinarith

/-- The single edge on two vertices is connected. -/
theorem connected_edge2 :
    (SimpleGraph.fromRel fun v w => ∃ i : Fin 1, (edge2.rot (v, i)).1 = w).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases huv : u = v
  · rw [huv]
  · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl ⟨0, ?_⟩⟩)
    fin_cases u <;> fin_cases v <;> simp_all [edge2]

/-- The condition is on the signed second eigenvalue: the single edge on two vertices, whose
adjacency eigenvalues are `1` and `-1`, is a `(2, 1, 1)`-spectral expander, since
`-1 ≤ 1 · (1 - 1)`. -/
example : edge2.IsNDLambdaSpectralExpander 2 1 1 := by
  refine ⟨Fintype.card_fin 2, Fintype.card_fin 1, connected_edge2, fun h => ?_⟩
  rw [secondEigenvalue_edge2]
  norm_num

/-- A bound on the absolute value of the second eigenvalue would fail for the same graph at
`λ = 1`: `|-1| = 1 > 1 · (1 - 1)`. -/
example :
    ¬ |(Matrix.isHermitian_iff_isSymm.mpr edge2.adjMatrix_transpose).eigenvalues₀
        ⟨1, by simp⟩| ≤ (1 : ℝ) * (1 - 1) := by
  rw [secondEigenvalue_edge2]
  norm_num

/-- The bound is sharp for the single edge: it is not a `(2, 1, λ)`-spectral expander for any
`λ > 2`, since then `-1 > 1 · (1 - λ)`. -/
example (lam : ℝ) (hlam : 2 < lam) : ¬ edge2.IsNDLambdaSpectralExpander 2 1 lam := by
  rintro ⟨-, -, -, h⟩
  have := h (by simp)
  rw [secondEigenvalue_edge2] at this
  push_cast at this
  linarith

end MathlibExtTest.Combinatorics.SpectralExpanderFamily
