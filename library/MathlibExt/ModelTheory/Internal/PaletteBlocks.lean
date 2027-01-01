/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.PaletteBoolAE
public import MathlibExt.ModelTheory.Internal.TupleProbe

/-! # Blocks of universal quantifiers over existential formulas

For `r ≥ 2`, formulas with at most `K` universal quantifiers in front of an existential formula
have finite traces (`trace_aeBlock`) if minimal tuples of at most `K` elements have bounded width,
with a bound for each number of products and each finite alphabet of names (`RigidBound`).
-/

@[expose] public section

namespace Palette.Internal
open FirstOrder Language Merz
attribute [local instance] groupLanguageStructure
variable {r : ℕ} {β : Type}

private lemma isExistential_castLE {k : ℕ} {θ : groupLanguage.BoundedFormula β k}
    (h : θ.IsExistential) : ∀ {l : ℕ} (hkl : k ≤ l), (θ.castLE hkl).IsExistential := by
  induction h with
  | of_isQF h => intro l hkl; exact .of_isQF h.castLE
  | ex _ ih => intro l hkl; exact .ex (ih _)

-- A bounded block is the closure of an existential formula over at most that many variables.
private lemma block_closeBlock {K n : ℕ} {φ : groupLanguage.BoundedFormula β n}
    (h : IsAEBlock K φ) : ∃ (m : ℕ) (_ : m ≤ K) (θ : groupLanguage.BoundedFormula β (n + m)),
      θ.IsExistential ∧ ∀ (p : β → F r) (v : Fin n → F r),
        (closeBlock m θ).Realize p v ↔ φ.Realize p v := by
  induction h with
  | ex h => exact ⟨0, Nat.zero_le _, _, h, fun _ _ => Iff.rfl⟩
  | @all K n φ _ ih =>
    obtain ⟨m, hm, θ, hθ, he⟩ := ih
    have hk : n + 1 + m = n + (m + 1) := by omega
    refine ⟨m + 1, by omega, θ.castLE hk.le, isExistential_castLE hθ hk.le, fun p v => ?_⟩
    have key : ∀ (y : F r) (z : Fin m → F r),
        Fin.append v (Fin.cons y z) ∘ Fin.cast hk = Fin.append (Fin.snoc v y) z := by
      intro y z; funext i; simp [Fin.append_right_cons]
    rw [realize_closeBlock, BoundedFormula.realize_all]
    simp only [BoundedFormula.realize_castLE_of_eq hk]
    constructor
    · intro H y
      refine (he p _).1 ((realize_closeBlock _ _ _).2 fun z => ?_)
      rw [← key]; exact H _
    · intro G z
      rw [← Fin.cons_self_tail z, key]
      exact (realize_closeBlock _ _ _).1 ((he p _).2 (G (z 0))) _

/-- If minimal tuples of at most `K + 1` elements have bounded width, then blocks of at most `K`
universal quantifiers over existential formulas have short counterexamples. -/
private lemma short_aeBlock {K n : ℕ} (hb : ∀ j ≤ K, RigidBound r (j + 1))
    {φ : groupLanguage.BoundedFormula β (n + 1)} (h : IsAEBlock K φ) : Short r φ := by
  obtain ⟨m, hm, θ, hθ, he⟩ := block_closeBlock (r := r) h
  exact short_congr he (short_block_of_bound (existential_certificate hθ)
    (hb m hm))

/-- For `r ≥ 2`, if minimal tuples of at most `K` elements have bounded width, then blocks of at
most `K` universal quantifiers over existential formulas have finite traces. -/
lemma trace_aeBlock (hr : 2 ≤ r) {K : ℕ} (hb : ∀ j < K, RigidBound r (j + 1))
    {n : ℕ} {φ : groupLanguage.BoundedFormula β n} (h : IsAEBlock K φ) : Trace r φ := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  induction h with
  | ex h => exact trace_ex h
  | @all K n φ hφ ih =>
    exact trace_all (ih fun j hj => hb j (by omega))
      (short_aeBlock (fun j hj => hb j (by omega)) hφ)

end Palette.Internal
