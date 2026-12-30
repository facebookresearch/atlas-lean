/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Partite

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

private def oneEdge : Pattern Bool Bool where
  edge a b c := a ≠ b ∧ c = true
  symm h := ⟨h.1.symm, h.2⟩
  unique h g := h.2.trans g.2.symm
  avoid := by
    intro x y z d h g f
    cases x <;> cases y <;> cases z <;> simp_all

-- Take the original labeling on the larger graph. The forced permutation
-- must fix the label of the unique edge of the two-vertex pattern.
example : ∃ (W : Type) (_ : Finite W) (Q : Pattern W Bool) (x y : W) (σ : Bool ≃ Bool),
    Q.edge x y true ∧ σ true = true ∧ x ≠ y := by
  classical
  obtain ⟨W, hw, Q, hQ⟩ := oneEdge.rigid
  let χ (a b : W) : Bool := decide (Q.edge a b true)
  have hs (a b) : χ a b = χ b a := by
    have h : Q.edge a b true ↔ Q.edge b a true := ⟨Q.symm, Q.symm⟩
    simp [χ, h]
  have hχ (a b c) (h : Q.edge a b c) : χ a b = c := by
    cases c
    · have hn : ¬ Q.edge a b true := fun e ↦ Bool.noConfusion (Q.unique h e)
      simp [χ, hn]
    · simp [χ, h]
  obtain ⟨f, σ, hf, hσ⟩ := hQ χ hs (by
    intro x y z a b c e g h h1 h2
    rw [hχ _ _ _ e, hχ _ _ _ g] at h1
    rw [hχ _ _ _ g, hχ _ _ _ h] at h2
    subst a b
    exact Q.avoid e g h)
  have he : oneEdge.edge false true true := ⟨by decide, rfl⟩
  have h := (hf _ _ _).mpr he
  have fix : σ true = true := (hσ _ _ _ he).symm.trans (hχ _ _ _ h)
  exact ⟨W, hw, Q, f false, f true, σ, h, fix, Q.ne h⟩

end MathlibExt.Combinatorics.TriangleRamseyMinimal
