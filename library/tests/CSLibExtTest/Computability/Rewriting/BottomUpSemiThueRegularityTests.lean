/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Rewriting.BottomUpSemiThueRegularity

import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Tests for bottom-up semi-Thue inverse and regularity theorems
-/

set_option autoImplicit false

open Cslib Cslib.Decidability.Rewriting

namespace CSLibExtTest.Computability.Rewriting.BottomUpSemiThueRegularity

/-! ### Inverse of a left-basic system (`LeftBasic.isBUMinus_one_map_swap`) -/

/-- The cancelling system `01 → ε, 10 → ε` is left-basic,
so its inverse `ε → 01, ε → 10` is `BU⁻(1)`. -/
example : IsBUMinus 1 [([], ([0, 1] : List ℕ)), ([], [1, 0])] := by
  have hR : LeftBasic [(([0, 1] : List ℕ), []), ([1, 0], [])] := {
    embed := fun r hr r' hr' x y h ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
      rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp at h
    overlap := fun r hr _ _ x y _ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp }
  simpa using LeftBasic.isBUMinus_one_map_swap hR

/-- The single-rule system `0 → 1` over `Fin 2` is left-basic, so its inverse `1 → 0` is
`BU⁻(1)`. -/
theorem leftBasic_zero_to_one : LeftBasic [(([0] : List (Fin 2)), [1])] where
  embed r hr r' hr' x y h := by
    simp only [List.mem_singleton] at hr hr'
    rcases hr, hr' with ⟨rfl, rfl⟩
    rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩ <;> simp at h
  overlap r hr r' hr' x y _ := by
    simp only [List.mem_singleton] at hr
    rcases hr with rfl
    rcases y with _ | _
    · exact Or.inl rfl
    · exact Or.inr (by simp)

/-- Consequently `1 → 0` is `BU⁻(1)` and hence bottom-up. -/
example : IsBUMinus 1 [(([1] : List (Fin 2)), [0])] ∧
    IsBottomUp [(([1] : List (Fin 2)), [0])] := by
  have hbuMinus : IsBUMinus 1 [(([1] : List (Fin 2)), [0])] := by
    simpa using LeftBasic.isBUMinus_one_map_swap leftBasic_zero_to_one
  exact ⟨hbuMinus, ⟨1, (isBU_iff_isBUMinus 1 _).mpr hbuMinus⟩⟩

/-! ### Preservation of regularity under ancestors (`IsBottomUp.isRegular_ancestors`) -/

private def allFalseDFA : DFA Bool Bool where
  step q a := q && !a
  start := true
  accept := {true}

/-- The empty semi-Thue system over `Bool` is bottom-up and preserves regularity of
`allFalseDFA.accepts`. -/
example : Language.IsRegular
    {s : List Bool | ∃ t ∈ allFalseDFA.accepts, Derives [] s t} := by
  have hbu : IsBottomUp ([] : List (Rule Bool)) := by
    refine ⟨1, (isBU_iff_isBUMinus 1 ([] : List (Rule Bool))).mpr fun s t h ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := derives_iff_exists_mTr.mp h
    rcases hτ with _ | ⟨htr, -⟩
    · exact ⟨[], LTS.MTr.refl, fun m hm ↦ by simp at hm, fun m hm ↦ by simp at hm⟩
    · exact absurd (rewriteLTS_tr_iff.mp htr).1 (by simp)
  have hL : allFalseDFA.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Bool, inferInstance, allFalseDFA, rfl⟩
  exact IsBottomUp.isRegular_ancestors hbu hL

private def allZeroDFA : DFA (Fin 2) Bool where
  step q a := q && decide (a = 0)
  start := true
  accept := {true}

/-- Under the bottom-up system `1 → 0` on `Fin 2`,
the set of ancestors of words over `{0}` is regular and contains `[0, 1, 0]`. -/
example : Language.IsRegular
    {s | ∃ t ∈ allZeroDFA.accepts, Derives [(([1] : List (Fin 2)), [0])] s t} ∧
    ([0, 1, 0] : List (Fin 2)) ∈
      {s | ∃ t ∈ allZeroDFA.accepts, Derives [(([1] : List (Fin 2)), [0])] s t} := by
  have hbuMinus : IsBUMinus 1 [(([1] : List (Fin 2)), [0])] := by
    simpa using LeftBasic.isBUMinus_one_map_swap leftBasic_zero_to_one
  have hbu : IsBottomUp [(([1] : List (Fin 2)), [0])] :=
    ⟨1, (isBU_iff_isBUMinus 1 _).mpr hbuMinus⟩
  have hL : allZeroDFA.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Bool, inferInstance, allZeroDFA, rfl⟩
  refine ⟨IsBottomUp.isRegular_ancestors hbu hL, [0, 0, 0], ?_, ?_⟩
  · simp [DFA.mem_accepts, DFA.eval, allZeroDFA]
  · refine derives_iff_exists_mTr.mpr ⟨[(1, ([1], [0]))], LTS.MTr.stepL ?_ LTS.MTr.refl⟩
    exact rewriteLTS_tr_iff.mpr ⟨by simp, by simp, by simp, rfl⟩

private def word01DFA : DFA (Fin 2) (Fin 4) where
  step q a :=
    match q, a with
    | 0, 0 => 1
    | 1, 1 => 2
    | _, _ => 3
  start := 0
  accept := {2}

private lemma word01DFA_evalFrom_three (w : List (Fin 2)) :
    word01DFA.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, word01DFA] using ih

private lemma word01DFA_accepts_eq :
    word01DFA.accepts = ({([0, 1] : List (Fin 2))} : Language (Fin 2)) := by
  ext w
  change word01DFA.eval w ∈ ({2} : Set (Fin 4)) ↔ w ∈ ({[0, 1]} : Set (List (Fin 2)))
  rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · simp [word01DFA, DFA.eval]
  · fin_cases a <;> simp [word01DFA, DFA.eval, DFA.evalFrom_cons]
  · fin_cases a <;> fin_cases b <;> simp [word01DFA, DFA.eval, DFA.evalFrom_cons]
  · have h3 :
        word01DFA.step (word01DFA.step (word01DFA.step word01DFA.start a) b) c = 3 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
    rw [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons,
      h3, word01DFA_evalFrom_three]
    simp

/-- Directionality check: under `1 → 0` and non-reversal-invariant target `{[0, 1]}`,
`[1, 1]` is an ancestor of `[0, 1]`, `[1, 0]` is not, and the ancestor language is regular. -/
example :
    Language.IsRegular
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([1] : List (Fin 2)), [0])] s t} ∧
    ([1, 1] : List (Fin 2)) ∈
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([1] : List (Fin 2)), [0])] s t} ∧
    ([1, 0] : List (Fin 2)) ∉
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([1] : List (Fin 2)), [0])] s t} := by
  have hbuMinus : IsBUMinus 1 [(([1] : List (Fin 2)), [0])] := by
    simpa using LeftBasic.isBUMinus_one_map_swap leftBasic_zero_to_one
  have hbu : IsBottomUp [(([1] : List (Fin 2)), [0])] :=
    ⟨1, (isBU_iff_isBUMinus 1 _).mpr hbuMinus⟩
  have hL : ({([0, 1] : List (Fin 2))} : Language (Fin 2)).IsRegular := by
    rw [← word01DFA_accepts_eq]
    exact Language.isRegular_iff.mpr ⟨Fin 4, inferInstance, word01DFA, rfl⟩
  refine ⟨IsBottomUp.isRegular_ancestors hbu hL, ⟨[0, 1], rfl, ?_⟩, ?_⟩
  · refine derives_iff_exists_mTr.mpr ⟨[(0, ([1], [0]))], LTS.MTr.stepL ?_ LTS.MTr.refl⟩
    exact rewriteLTS_tr_iff.mpr ⟨by simp, by simp, by simp, rfl⟩
  · rintro ⟨t, ht, hder⟩
    rcases ht with rfl
    obtain ⟨τ, hτ⟩ := derives_iff_exists_mTr.mp hder
    cases hτ
    case stepL μ mid μs htr hrest =>
      rcases μ with ⟨p, u, v⟩
      obtain ⟨hmem, hle, hfac, hmid⟩ := rewriteLTS_tr_iff.mp htr
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rcases p with _ | _ | p
      · have h00 : mid = [0, 0] := by simpa using hmid
        rw [h00] at hrest
        cases hrest
        case stepL μ' mid' μs' htr' _ =>
          rcases μ' with ⟨p', u', v'⟩
          obtain ⟨hmem', hle', hfac', -⟩ := rewriteLTS_tr_iff.mp htr'
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨rfl, rfl⟩
          rcases p' with _ | _ | p' <;> simp at hle' hfac'
      · simp at hfac
      · simp at hle

/-- Empty-input insertion check: under `ε → 01` on `Fin 2` and target `{[0, 1]}`,
the ancestor language is regular, `[]` is an ancestor via initial rewrite closure, and
`[1]` is not an ancestor. -/
example :
    Language.IsRegular
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([] : List (Fin 2)), [0, 1])] s t} ∧
    ([] : List (Fin 2)) ∈
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([] : List (Fin 2)), [0, 1])] s t} ∧
    ([1] : List (Fin 2)) ∉
      {s | ∃ t ∈ ({([0, 1] : List (Fin 2))} : Language (Fin 2)),
        Derives [(([] : List (Fin 2)), [0, 1])] s t} := by
  have hR : LeftBasic [(([0, 1] : List (Fin 2)), [])] := {
    embed := fun r hr r' hr' x y h ↦ by
      simp only [List.mem_singleton] at hr hr'
      rw [hr, hr'] at h
      simp at h
    overlap := fun r hr _ _ x y _ ↦ by
      simp only [List.mem_singleton] at hr
      rw [hr]
      exact Or.inr (Nat.zero_le _) }
  have hbuMinus : IsBUMinus 1 [(([] : List (Fin 2)), [0, 1])] := by
    simpa using LeftBasic.isBUMinus_one_map_swap hR
  have hbu : IsBottomUp [(([] : List (Fin 2)), [0, 1])] :=
    ⟨1, (isBU_iff_isBUMinus 1 _).mpr hbuMinus⟩
  have hL : ({([0, 1] : List (Fin 2))} : Language (Fin 2)).IsRegular := by
    rw [← word01DFA_accepts_eq]
    exact Language.isRegular_iff.mpr ⟨Fin 4, inferInstance, word01DFA, rfl⟩
  refine ⟨IsBottomUp.isRegular_ancestors hbu hL, ⟨[0, 1], rfl, ?_⟩, ?_⟩
  · refine derives_iff_exists_mTr.mpr ⟨[(0, ([], [0, 1]))], LTS.MTr.stepL ?_ LTS.MTr.refl⟩
    exact rewriteLTS_tr_iff.mpr ⟨by simp, by simp, by simp, rfl⟩
  · have hlen_step : ∀ {s t : List (Fin 2)} {μ},
        (rewriteLTS [(([] : List (Fin 2)), [0, 1])]).Tr s μ t → t.length = s.length + 2 := by
      intro s t ⟨p, u, v⟩ htr
      obtain ⟨hmem, hle, -, rfl⟩ := rewriteLTS_tr_iff.mp htr
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp only [List.length_append, List.length_take, List.length_drop, List.length_nil] at hle ⊢
      have hv : ([0, 1] : List (Fin 2)).length = 2 := rfl
      omega
    have hlen_mtr : ∀ {s t : List (Fin 2)} {τ},
        (rewriteLTS [(([] : List (Fin 2)), [0, 1])]).MTr s τ t → s.length ≤ t.length := by
      intro s t τ hτ
      induction hτ with
      | refl => exact le_rfl
      | stepL htr _ ih => exact le_trans (by have := hlen_step htr; omega) ih
    rintro ⟨t, ht, hder⟩
    rcases ht with rfl
    obtain ⟨τ, hτ⟩ := derives_iff_exists_mTr.mp hder
    cases hτ with
    | stepL htr hrest =>
      have h1 := hlen_step htr
      have h2 := hlen_mtr hrest
      have hlen01 : ([0, 1] : List (Fin 2)).length = 2 := rfl
      have hlen1 : ([1] : List (Fin 2)).length = 1 := rfl
      omega

end CSLibExtTest.Computability.Rewriting.BottomUpSemiThueRegularity
