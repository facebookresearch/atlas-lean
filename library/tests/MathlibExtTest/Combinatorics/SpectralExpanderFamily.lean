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

end MathlibExtTest.Combinatorics.SpectralExpanderFamily
