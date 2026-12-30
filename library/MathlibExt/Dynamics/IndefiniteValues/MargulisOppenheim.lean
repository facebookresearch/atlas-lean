/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.StandardRestriction
public import MathlibExt.Dynamics.IndefiniteValues.ThirdColumn

/-!
# Margulis's theorem on values of quadratic forms

For an indefinite nondegenerate real form in at least three variables
that is not a multiple of an integral form, choose two integer arguments
of opposite signs with rationally independent values. Complete them to
a nonsingular ternary restriction and apply ternary density. Integer
combinations of its columns are integer arguments of the original form.
-/

@[expose] public section

namespace MathlibExt.Dynamics.UnipotentFlowsWanted

/-- **Margulis's theorem on values of quadratic forms (Oppenheim conjecture).** Let `Q` be a real
quadratic form in `n ≥ 3` variables that is indefinite (it takes a positive and a negative value)
and nondegenerate (no nonzero `x` satisfies `Q(v + x) = Q(v - x)` for all `v`). If `Q` is not a
scalar multiple of a form with integer coefficients, that is, not of the form
`x ↦ c ∑ᵢ ∑ⱼ aᵢⱼ xᵢ xⱼ` with `c ∈ ℝ` and integers `aᵢⱼ`, then `Q(ℤⁿ)` is dense in `ℝ`
(G. A. Margulis, 1987; stated as D. W. Morris, *Ratner's theorems on unipotent flows*,
arXiv:math/0310402, Theorem 1.2.2, with the definitions of Definition 1.2.1).

The test module `MathlibExtTest.Dynamics.UnipotentFlowsHypotheses` restates the three hypotheses
verbatim and checks them on `x₀² + x₁² - √2 x₂²`; keep the two in sync. -/
theorem margulis_oppenheim {n : ℕ} (hn : 3 ≤ n) (Q : QuadraticForm ℝ (Fin n → ℝ))
    (hindef : (∃ v, 0 < Q v) ∧ ∃ v, Q v < 0)
    (hnondeg : ∀ x, (∀ v, Q (v + x) = Q (v - x)) → x = 0)
    (hirr : ¬ ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℤ),
      ∀ x, Q x = c * ∑ i, ∑ j, (A i j : ℝ) * x i * x j) :
    Dense (Set.range fun z : Fin n → ℤ => Q fun i => (z i : ℝ)) := by
  obtain ⟨a, b, L, ha, hb, hL, hL'⟩ := IndefiniteValues.integer_signs Q hindef hirr
  let u (i : Fin n) := (a i : ℝ)
  let v (i : Fin n) := (b i : ℝ)
  obtain ⟨c, B, C, p, q, r, hB, hC, he⟩ :=
    IndefiniteValues.third_column Q hn hnondeg ha hb
  let w (i : Fin n) := (c i : ℝ)
  obtain ⟨g, s, hd, hs, hg⟩ := IndefiniteValues.standard_frame ha hB hC p q r
  have hv (x : IndefiniteValues.V3) :
      s * IndefiniteValues.quadForm (IndefiniteValues.gram g) x =
        Q (x 0 • u + x 1 • v + x 2 • w) :=
    (hg x).trans (he _ _ _).symm
  have hu : s * IndefiniteValues.gram g 0 0 = Q u := by
    simpa [IndefiniteValues.quadForm] using hv (Pi.single 0 1)
  have hv' : s * IndefiniteValues.gram g 1 1 = Q v := by
    simpa [IndefiniteValues.quadForm] using hv (Pi.single 1 1)
  apply Dense.mono _ (IndefiniteValues.dense_scaled hd hs L
    (hu ▸ ha.ne' : s * IndefiniteValues.gram g 0 0 ≠ 0)
    (by rw [hu]; exact hL) (by rw [hv']; exact hL'))
  rintro _ ⟨z, rfl⟩
  refine ⟨fun i => z 0 * a i + z 1 * b i + z 2 * c i, ?_⟩
  dsimp only
  rw [hv]
  congr 1
  funext i
  simp [u, v, w, IndefiniteValues.realCol]

end MathlibExt.Dynamics.UnipotentFlowsWanted
