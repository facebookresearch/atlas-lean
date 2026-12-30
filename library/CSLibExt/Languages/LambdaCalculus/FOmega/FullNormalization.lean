/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.FullNormalization.Candidates
public import CSLibExt.Languages.LambdaCalculus.FOmega.FullNormalization.FullStep

/-! # Strong normalization for pure Fω

`Typing` covers term judgments and `Ty Δ κ` represents a constructor of kind `κ`.
Kinds and sorts themselves contain no β-redexes.
-/

namespace Cslib.Languages.LambdaCalculus.FOmega.FullNormalization

/-- In every Fω term judgment both the term and its type strongly normalize under full
β-reduction. At every kind, each constructor strongly normalizes and has a unique normal form.
Another constructor of that kind in the same context is convertible to it exactly when it
reduces to that form. For any such conversion the Church–Rosser join reduces to the common
normal form as well. Equality of normal forms uses de Bruijn indices. -/
public theorem full_beta_strong_normalization :
    (∀ {Δ m} (Γ : Ctx Δ m) (t : Tm Δ m) (A : Ty Δ .star),
      Typing Γ t A → Relation.SN Beta t ∧ Relation.SN Ty.Step A) ∧
    ∀ {Δ κ} (a : Ty Δ κ), Relation.SN Ty.Step a ∧
      (∃! n, Ty.Steps a n ∧ Relation.Normal Ty.Step n) ∧
      (∀ b n, Ty.Steps a n → Relation.Normal Ty.Step n → (Ty.Conv a b ↔ Ty.Steps b n)) ∧
      ∀ b, ∀ h : Ty.Conv a b, ∃ n, Ty.Steps a n ∧ Ty.Steps b n ∧
        Ty.Steps (Ty.Conv.join h).choose n ∧ Relation.Normal Ty.Step n := by
  constructor
  · intro Δ m Γ t A ht
    exact ⟨sn_of_eraseSyntax (eraseSyntax_sn ht), Ty.stronglyNormalizing A⟩
  · intro Δ κ a
    refine ⟨Ty.stronglyNormalizing a, Ty.existsUnique_normalForm a,
      fun _ _ => Ty.conv_iff_normalForm, ?_⟩
    intro b h
    obtain ⟨ha, hb⟩ := (Ty.Conv.join h).choose_spec
    obtain ⟨n, ⟨hn, hf⟩, _⟩ := Ty.existsUnique_normalForm (Ty.Conv.join h).choose
    exact ⟨n, (Ty.red_iff_steps.mp ha).trans hn, (Ty.red_iff_steps.mp hb).trans hn, hn, hf⟩

end Cslib.Languages.LambdaCalculus.FOmega.FullNormalization
