/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Complete

/-!
# Immerman-Vardi: the body of the run relation is a positive FO + LFP body

`isDefR_bodyW`: the derivation step `bodyW` of the run relation, read on tuples of length
`2 d + 1`, is a positive FO + LFP body. Each clause is built from the atoms of the relation at a
constant label (`isDefR_atomC`), comparisons of tuple values (`Arith.lean`), finite disjunctions
and conjunctions over situations, stacks, depths and bits, and blocks of existential quantifiers
over tuples (`isDefR_exists_block`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

open Cslib.Complexity.CookLevin.Situation Turing

variable {M : FinTM2} {d k : ℕ}

private theorem isDefR_holdsAt (σ τ : Fin d → Fin k) (l : Lab M) :
    IsDefR (d + d + 1) k fun _ X v => HoldsAt (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) l :=
  (isDefR_atomC σ τ (code M l)).congr fun _ _ _ _ => Iff.rfl

private theorem isDefR_namesSit (σ : Fin d → Fin k) (S : Sit M) :
    IsDefR (d + d + 1) k fun _ X v => NamesSit (fun t x e => X (pack t x e)) (v ∘ σ) S := by
  have := M.kFin
  exact ((isDefR_holdsAt σ σ (.inl S.1)).and (isDefR_fintype_and
    (B := fun k' _ X v => HoldsAt (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ σ)
      (.inr (.inr (.inr ⟨k', S.2 k'⟩)) : Lab M))
    fun k' => isDefR_holdsAt σ σ _)).congr fun _ _ _ _ => Iff.rfl

private theorem isDefR_winOK (σ ρ : Fin d → Fin k) (k' : M.K) (j : ℕ)
    (o : Option (symSet M k')) :
    IsDefR (d + d + 1) k fun _ X v =>
      WinOK (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ ρ) k' j o := by
  rcases o with _ | a
  · exact (IsDefR.lift (isDef_tv_le_const ρ j)).congr fun _ _ _ _ => Iff.rfl
  · refine (isDefR_exists_block (d := d)
      ((IsDefR.lift (isDef_tupleVal_add_const newPos (oldPos ∘ ρ) (j + 1))).and
        (isDefR_holdsAt (oldPos ∘ σ) newPos (.inr (.inr (.inl ⟨k', a⟩)) : Lab M)))).congr
      fun G _ X v => ?_
    simp only [extend_comp_oldPos, extend_comp_newPos, WinOK]

private theorem isDefR_bodyLab_win (inp : Bool → M.Γ M.k₀) (σ τ : Fin d → Fin k) (k' : M.K)
    (w : Fin (depth M) → Option (symSet M k')) :
    IsDefR (d + d + 1) k fun G X v =>
      bodyLab inp G (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) (.inr (.inr (.inr ⟨k', w⟩))) := by
  refine (isDefR_exists_block (d := d)
    ((isDefR_holdsAt (oldPos ∘ σ) newPos (.inr (.inl k') : Lab M)).and
    (isDefR_fintype_and (B := fun (j : Fin (depth M)) _ X u =>
      WinOK (fun t x e => X (pack t x e)) (u ∘ (oldPos ∘ σ)) (u ∘ newPos) k' (j : ℕ) (w j))
      fun j => isDefR_winOK (oldPos ∘ σ) newPos k' j (w j)))).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos, bodyLab]

-- The common shape of a step clause: a previous time `t'` with `t' + 1 = t`, a situation named
-- at `t'`, and a remaining condition read in the context extended by `t'`.
private theorem isDefR_step (σ : Fin d → Fin k) (R : Sit M → RQuery (d + d + 1) (k + d))
    (hR : ∀ S, IsDefR (d + d + 1) (k + d) (R S)) :
    IsDefR (d + d + 1) k fun G X v => ∃ t' : Fin d → Fin G.1, tupleVal t' + 1 = tupleVal (v ∘ σ) ∧
      ∃ S : Sit M, NamesSit (fun t x e => X (pack t x e)) t' S ∧ R S G X (extend v t') := by
  refine (isDefR_exists_block (d := d)
    ((IsDefR.lift (isDef_tupleVal_add_const newPos (oldPos ∘ σ) 1)).and
    (isDefR_fintype_or (B := fun S G X u =>
      NamesSit (fun t x e => X (pack t x e)) (u ∘ newPos) S ∧ R S G X u)
      fun S => (isDefR_namesSit newPos S).and (hR S)))).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos]

private theorem isDefR_len_tail (ρ τ : Fin d → Fin k) (k' : M.K) (c p : ℕ) :
    IsDefR (d + d + 1) k fun G X v => ∃ h : Fin d → Fin G.1,
      HoldsAt (fun t x e => X (pack t x e)) (v ∘ ρ) h (.inr (.inl k')) ∧
        tupleVal h - c + p = tupleVal (v ∘ τ) := by
  refine (isDefR_exists_block (d := d)
    ((isDefR_holdsAt (oldPos ∘ ρ) newPos (.inr (.inl k') : Lab M)).and
    (IsDefR.lift (isDef_tv_sub_add newPos (oldPos ∘ τ) c p)))).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos]

private theorem isDefR_cell_tail (ρ τ : Fin d → Fin k) (k' : M.K) (a : symSet M k') (c : ℕ)
    (P : List (M.Γ k')) :
    IsDefR (d + d + 1) k fun G X v => ∃ h : Fin d → Fin G.1,
      HoldsAt (fun t x e => X (pack t x e)) (v ∘ ρ) h (.inr (.inl k')) ∧
        ((tupleVal (v ∘ τ) + c < tupleVal h ∧
            HoldsAt (fun t x e => X (pack t x e)) (v ∘ ρ) (v ∘ τ) (.inr (.inr (.inl ⟨k', a⟩)))) ∨
          ∃ j ∈ List.range P.length, P.reverse[j]? = some a.1 ∧
            tupleVal h - c + j = tupleVal (v ∘ τ)) := by
  have hpush := isDefR_list_or (m := d + d + 1) (List.range P.length)
    (B := fun j _ _ u => P.reverse[j]? = some a.1 ∧ tupleVal (u ∘ newPos) - c + j =
      tupleVal (u ∘ (oldPos ∘ τ)))
    fun j _ => IsDefR.lift ((isDef_const _ _).and (isDef_tv_sub_add newPos (oldPos ∘ τ) c j))
  have hcopy := (IsDefR.lift (m := d + d + 1) (isDef_tv_add_lt (oldPos ∘ τ) newPos c)).and
    (isDefR_holdsAt (oldPos ∘ ρ) (oldPos ∘ τ) (.inr (.inr (.inl ⟨k', a⟩)) : Lab M))
  refine (isDefR_exists_block (d := d)
    ((isDefR_holdsAt (oldPos ∘ ρ) newPos (.inr (.inl k') : Lab M)).and
    (hcopy.or hpush))).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos]

private theorem isDefR_bodyLab_state (inp : Bool → M.Γ M.k₀) (σ τ : Fin d → Fin k)
    (q : Option M.Λ × M.σ) :
    IsDefR (d + d + 1) k fun G X v =>
      bodyLab inp G (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) (.inl q) := by
  refine ((IsDefR.lift ((isDef_tupleVal_eq_const σ 0).and
    (isDef_const k (q = (some M.main, M.initialState))))).or
    (isDefR_step σ (fun S _ _ _ => ((effS M S).1, (effS M S).2.1) = q)
      fun S => IsDefR.lift (isDef_const _ _))).congr fun G _ X v => ?_
  simp only [bodyLab]
  constructor
  · rintro (h | ⟨t', ht, S, hS, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t', ht, S, hq, hS⟩
  · rintro (h | ⟨t', ht, S, hq, hS⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t', ht, S, hS, hq⟩

private theorem isDefR_bodyLab_len (inp : Bool → M.Γ M.k₀) (σ τ : Fin d → Fin k) (k' : M.K) :
    IsDefR (d + d + 1) k fun G X v =>
      bodyLab inp G (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) (.inr (.inl k')) := by
  refine ((IsDefR.lift ((isDef_tupleVal_eq_const σ 0).and
    (((isDef_const k (k' = M.k₀)).and (isDef_tupleVal_eq_length_inputWord τ)).or
      ((isDef_const k (k' ≠ M.k₀)).and (isDef_tupleVal_eq_const τ 0))))).or
    (isDefR_step σ _ fun S => isDefR_len_tail newPos (oldPos ∘ τ) k' ((effS M S).2.2.2 k')
      ((effS M S).2.2.1 k').length)).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos, bodyLab]

private theorem isDefR_bodyLab_cell (inp : Bool → M.Γ M.k₀) (σ τ : Fin d → Fin k) (k' : M.K)
    (a : symSet M k') :
    IsDefR (d + d + 1) k fun G X v =>
      bodyLab inp G (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) (.inr (.inr (.inl ⟨k', a⟩))) := by
  refine ((IsDefR.lift ((isDef_tupleVal_eq_const σ 0).and
    (isDef_fintype_or (P := fun b G v => (inputWord G).reverse[tupleVal (v ∘ τ)]? = some b ∧
        (initList M [inp b]).stk k' = [a.1])
      fun b => (isDef_inputWord_reverse_getElem? τ b).and (isDef_const _ _)))).or
    (isDefR_step σ _ fun S => isDefR_cell_tail newPos (oldPos ∘ τ) k' a ((effS M S).2.2.2 k')
      ((effS M S).2.2.1 k'))).congr fun G _ X v => ?_
  simp only [extend_comp_oldPos, extend_comp_newPos, bodyLab]

private theorem isDefR_bodyLab (inp : Bool → M.Γ M.k₀) (σ τ : Fin d → Fin k) (l : Lab M) :
    IsDefR (d + d + 1) k fun G X v =>
      bodyLab inp G (fun t x e => X (pack t x e)) (v ∘ σ) (v ∘ τ) l := by
  rcases l with q | k' | ⟨k', a⟩ | ⟨k', w⟩
  · exact isDefR_bodyLab_state inp σ τ q
  · exact isDefR_bodyLab_len inp σ τ k'
  · exact isDefR_bodyLab_cell inp σ τ k' a
  · exact isDefR_bodyLab_win inp σ τ k' w

theorem isDefR_bodyW (inp : Bool → M.Γ M.k₀) (d : ℕ) :
    IsDefR (d + d + 1) (d + d + 1) fun G X w => bodyW inp d G X w :=
  (isDefR_fintype_or (B := fun l G X w => (w posE : ℕ) = code M l ∧
      bodyLab inp G (fun t x e => X (pack t x e)) (w ∘ posT) (w ∘ posX) l)
    fun l => (IsDefR.lift (isDef_val_eq_const posE (code M l))).and
      (isDefR_bodyLab inp posT posX l)).congr fun _ _ _ _ => Iff.rfl

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau
