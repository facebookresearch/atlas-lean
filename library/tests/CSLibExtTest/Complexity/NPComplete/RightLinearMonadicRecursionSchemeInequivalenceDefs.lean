/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RightLinearMonadicRecursionSchemeInequivalenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.RightLinearMonadicRecursionSchemeInequivalence

open StrongInequivalenceForMonadicRecursionSchemes
  (StrongInequivalenceForMonadicRecursionSchemesInstance
    StrongInequivalenceForMonadicRecursionSchemesFeasible RecursionScheme Computes DefinesValue
    IsScheme IsLinearWord)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RightLinearMonadicRecursionSchemeInequivalenceInstance) :
    rightLinearMonadicRecursionSchemeInequivalenceDec (bitEncode i) = true ↔
      WellFormed i ∧ RightLinearMonadicRecursionSchemeInequivalenceFeasible i := by
  simp [rightLinearMonadicRecursionSchemeInequivalenceDec, bitDecode_bitEncode]

/-- The scheme `G₀(x) = if P₀(x) then x else x`. -/
private abbrev idS : RecursionScheme := [(0, [], [])]

/-- The scheme `G₀(x) = if P₀(x) then f₀(x) else f₀(x)`. -/
private abbrev fS : RecursionScheme := [(0, [(false, 0)], [(false, 0)])]

/-- `idS` defines the identity. -/
private theorem idS_defines {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x v : D) :
    DefinesValue idS F P 0 x v ↔ v = x := by
  constructor
  · intro h
    cases h with
    | defined _ j α β _ _ y _ hS hw hb =>
      cases hw
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hS
      obtain ⟨-, rfl, rfl⟩ := hS
      rw [ite_self] at hb
      cases hb
      rfl
  · intro hv
    rw [hv]
    exact .defined 0 0 [] [] [] x x x rfl (.nil x) (by rw [ite_self]; exact .nil x)

/-- `fS` defines `f₀`. -/
private theorem fS_defines {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x : D) :
    DefinesValue fS F P 0 x (F 0 x) :=
  .defined 0 0 _ _ [] x x _ rfl (.nil x) (by rw [ite_self]; exact .base 0 [] x x (.nil x))

/-- With `f₀ = succ`, `idS` defines `0` and `fS` defines `1` on input `0`. -/
private theorem id_f_feasible :
    StrongInequivalenceForMonadicRecursionSchemesFeasible (1, 1, 1, 0, idS, fS) :=
  ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0,
    Or.inl ⟨0, 1, (idS_defines _ _ _ _).2 rfl, fS_defines _ _ 0, by decide⟩⟩

/-- Two copies of `idS` define the same value on every interpretation. -/
private theorem id_id_infeasible :
    ¬ StrongInequivalenceForMonadicRecursionSchemesFeasible (1, 1, 1, 0, idS, idS) := by
  rintro ⟨D, F, P, x, ⟨v, w, hv, hw, hne⟩ | ⟨-, hn⟩ | ⟨hn, -⟩⟩
  · exact hne (((idS_defines F P x v).1 hv).trans ((idS_defines F P x w).1 hw).symm)
  · exact hn ⟨x, (idS_defines F P x x).2 rfl⟩
  · exact hn ⟨x, (idS_defines F P x x).2 rfl⟩

/-- A right-linear word calls a defined symbol only in its last position. -/
example : RightLinear [(false, 0), (true, 0)] ∧ ¬ RightLinear [(true, 0), (false, 0)] := by
  unfold RightLinear; decide

/-- The parent's well-formedness, checked by evaluation. -/
private theorem parentWF {S₁ S₂ : RecursionScheme}
    (h : (0 < 1 ∧ (S₁.length = 1 ∧ ∀ d ∈ S₁, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧
      IsLinearWord 1 1 d.2.2) ∧ S₂.length = 1 ∧ ∀ d ∈ S₂, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧
      IsLinearWord 1 1 d.2.2)) :
    StrongInequivalenceForMonadicRecursionSchemes.WellFormed (1, 1, 1, 0, S₁, S₂) := h

/-- `(1, 1, 1, 0, idS, S)` is well formed when `S` is a well-formed right-linear scheme. -/
private theorem wf_idS {S : RecursionScheme}
    (hS : S.length = 1 ∧ ∀ d ∈ S, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧ IsLinearWord 1 1 d.2.2)
    (hR : ∀ d ∈ S, RightLinear d.2.1 ∧ RightLinear d.2.2) :
    WellFormed ((1, 1, 1, 0, idS, S) : RightLinearMonadicRecursionSchemeInequivalenceInstance) :=
  ⟨parentWF ⟨by decide, by unfold IsLinearWord; decide, hS⟩, ⟨0, rfl⟩, hR⟩

/-- `idS` and `fS` are well-formed right-linear schemes. -/
private theorem idS_fS_ok :
    (idS.length = 1 ∧ ∀ d ∈ idS, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧ IsLinearWord 1 1 d.2.2) ∧
    (∀ d ∈ idS, RightLinear d.2.1 ∧ RightLinear d.2.2) ∧
    (fS.length = 1 ∧ ∀ d ∈ fS, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧ IsLinearWord 1 1 d.2.2) ∧
    ∀ d ∈ fS, RightLinear d.2.1 ∧ RightLinear d.2.2 := by
  unfold IsLinearWord RightLinear; decide

/-- The identity against `f₀` is accepted. -/
example : rightLinearMonadicRecursionSchemeInequivalenceDec (bitEncode ((1, 1, 1, 0, idS, fS) :
    RightLinearMonadicRecursionSchemeInequivalenceInstance)) = true :=
  (dec_bitEncode _).2 ⟨wf_idS idS_fS_ok.2.2.1 idS_fS_ok.2.2.2, id_f_feasible⟩

/-- The identity against itself is rejected. -/
example : WellFormed ((1, 1, 1, 0, idS, idS) :
      RightLinearMonadicRecursionSchemeInequivalenceInstance) ∧
    rightLinearMonadicRecursionSchemeInequivalenceDec (bitEncode ((1, 1, 1, 0, idS, idS) :
      RightLinearMonadicRecursionSchemeInequivalenceInstance)) = false :=
  ⟨wf_idS idS_fS_ok.1 idS_fS_ok.2.1,
    by simp [rightLinearMonadicRecursionSchemeInequivalenceDec, bitDecode_bitEncode,
      RightLinearMonadicRecursionSchemeInequivalenceFeasible, id_id_infeasible]⟩

/-- The first scheme must start with the identity: with the pair swapped the parent accepts,
but the restriction rejects. -/
example : StrongInequivalenceForMonadicRecursionSchemes.WellFormed (1, 1, 1, 0, fS, idS) ∧
    ¬ WellFormed ((1, 1, 1, 0, fS, idS) :
      RightLinearMonadicRecursionSchemeInequivalenceInstance) :=
  ⟨parentWF ⟨by decide, idS_fS_ok.2.2.1, idS_fS_ok.1⟩,
    fun h => by obtain ⟨j, hj⟩ := h.2.1; simp at hj⟩

/-- The body `G₀ f₀`, calling `G₀` before `f₀`. -/
private abbrev gfS : RecursionScheme := [(0, [(false, 0)], [(true, 0), (false, 0)])]

/-- `gfS` is linear but not right-linear. -/
private theorem gfS_ok :
    (gfS.length = 1 ∧ ∀ d ∈ gfS, d.1 < 1 ∧ IsLinearWord 1 1 d.2.1 ∧ IsLinearWord 1 1 d.2.2) ∧
    ¬ RightLinear [(true, 0), (false, 0)] := by
  unfold IsLinearWord RightLinear; decide

/-- Under `P₀ = true`, `gfS` defines `f₀`, so the parent accepts it against the identity, but the
restriction to right-linear schemes rejects it. -/
example : StrongInequivalenceForMonadicRecursionSchemes.WellFormed (1, 1, 1, 0, idS, gfS) ∧
    StrongInequivalenceForMonadicRecursionSchemesFeasible (1, 1, 1, 0, idS, gfS) ∧
    ¬ WellFormed ((1, 1, 1, 0, idS, gfS) :
      RightLinearMonadicRecursionSchemeInequivalenceInstance) :=
  ⟨parentWF ⟨by decide, idS_fS_ok.1, gfS_ok.1⟩,
    ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0, Or.inl ⟨0, 1, (idS_defines _ _ _ _).2 rfl,
      .defined 0 0 _ _ [] 0 0 1 rfl (.nil 0) (.base 0 [] 0 0 (.nil 0)), by decide⟩⟩,
    fun h => gfS_ok.2 (h.2.2 _ (List.mem_singleton_self _)).2⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rightLinearMonadicRecursionSchemeInequivalenceDec [true] = false := by
  have h : bitDecode (α := RightLinearMonadicRecursionSchemeInequivalenceInstance) [true] =
    none := rfl
  simp [rightLinearMonadicRecursionSchemeInequivalenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.RightLinearMonadicRecursionSchemeInequivalence
