/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Circuit
import Mathlib.Data.Fintype.EquivFin

/-!
# Tilings as local clause systems

A tiling assigns one of finitely many tiles to every cell of the cyclic grid of `2 ^ m` rows and
`2 ^ M` columns. Constraints relate the tiles of the four pairs of neighbouring cells listed by
`pairs`, and may depend on the seven tests (`flag`) of the row and column.
`exists_localSat_iff_tiling`: some local clause system is satisfiable exactly when there is a
tiling that obeys the constraints.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

-- The four pairs of cells that constraints relate, as offsets of row and column: a cell and the
-- next in its row, the next in its column, and the next in its diagonal, and the two cells of the
-- other diagonal.
@[expose] def pairs : ℕ → (Bool × Bool) × (Bool × Bool)
  | 0 => ((false, false), (false, true))
  | 1 => ((false, false), (true, false))
  | 2 => ((false, false), (true, true))
  | _ => ((false, true), (true, false))

-- The tile at offset `o` from the cell `(t, u)` of the cyclic grid.
@[expose] def shifted {R : Type*} (τ : ℕ → ℕ → R) (m M t u : ℕ) (o : Bool × Bool) : R :=
  τ ((t + o.1.toNat) % 2 ^ m) ((u + o.2.toNat) % 2 ^ M)

-- The literals of the clause system of `ρ` tiles. Variable `r < ρ` of a cell says that the cell may
-- carry tile `r`, and variable `ρ + i` says that it carries one of the tiles from `i` on. The
-- first `ρ + 1` kinds of clauses relate these, and the others forbid pairs of tiles.
open Classical in
private noncomputable def tileLit (ρ : ℕ) (Q : (Fin 7 → Bool) → ℕ → ℕ → ℕ → Prop) (κ j : ℕ)
    (φ : Fin 7 → Bool) : Lit :=
  if κ < ρ then
    (if j = 0 then (ρ + κ, false, false, false) else if j = 1 then (κ, false, false, true)
      else (ρ + κ + 1, false, false, true))
  else if κ = ρ then (ρ + ρ, false, false, false)
  else if (κ - ρ - 1) / 4 / ρ < ρ ∧
      ¬ Q φ ((κ - ρ - 1) % 4) ((κ - ρ - 1) / 4 % ρ) ((κ - ρ - 1) / 4 / ρ) then
    (if j = 0 then ((κ - ρ - 1) / 4 % ρ, (pairs ((κ - ρ - 1) % 4)).1.1,
        (pairs ((κ - ρ - 1) % 4)).1.2, false)
      else ((κ - ρ - 1) / 4 / ρ, (pairs ((κ - ρ - 1) % 4)).2.1,
        (pairs ((κ - ρ - 1) % 4)).2.2, false))
  else (ρ, false, false, true)

private theorem width_lt {ρ : ℕ} (hρ : 0 < ρ) :
    ρ + 1 + 4 * (ρ * ρ) < 2 ^ (ρ + 1 + 4 * (ρ * ρ)) ∧ ρ + ρ < 2 ^ (ρ + 1 + 4 * (ρ * ρ)) := by
  have h : ρ + 1 + 4 * (ρ * ρ) < 2 ^ (ρ + 1 + 4 * (ρ * ρ)) := Nat.lt_two_pow_self
  have : ρ ≤ ρ * ρ := Nat.le_mul_of_pos_left ρ hρ
  exact ⟨h, by omega⟩

private theorem tileLit_lt {ρ : ℕ} (hρ : 0 < ρ) (Q : (Fin 7 → Bool) → ℕ → ℕ → ℕ → Prop) (κ j : ℕ)
    (φ : Fin 7 → Bool) : (tileLit ρ Q κ j φ).1 < 2 ^ (ρ + 1 + 4 * (ρ * ρ)) := by
  have h := (width_lt hρ).2
  have := Nat.mod_lt ((κ - ρ - 1) / 4) hρ
  unfold tileLit
  split_ifs <;> dsimp only <;> omega

private theorem localSat_iff_tiling_nat {ρ : ℕ} (hρ : 0 < ρ)
    (Q : (Fin 7 → Bool) → ℕ → ℕ → ℕ → Prop) (x : List Bool) (m M : ℕ) :
    LocalSat (tileLit ρ Q) x (ρ + 1 + 4 * (ρ * ρ)) m M ↔
      ∃ τ : ℕ → ℕ → ℕ, (∀ t u, τ t u < ρ) ∧ ∀ t < 2 ^ m, ∀ u < 2 ^ M, ∀ o < 4,
        Q (fun i => flag x m M t u i) o (shifted τ m M t u (pairs o).1)
          (shifted τ m M t u (pairs o).2) := by
  classical
  have hw := (width_lt hρ).1
  constructor
  · rintro ⟨σ, h⟩
    -- Every cell may carry some tile.
    have hex : ∀ t < 2 ^ m, ∀ u < 2 ^ M, ∃ r < ρ, σ r t u = true := by
      intro t ht u hu
      by_contra hno
      push Not at hno
      have hg : ∀ i ≤ ρ, σ (ρ + i) t u = true := by
        intro i
        induction i with
        | zero =>
          intro _
          obtain ⟨j, -, hj⟩ := h (ρ + 1 + 4 * (ρ * ρ)) hw t ht u hu
          have hq : ¬ (ρ + 1 + 4 * (ρ * ρ) - ρ - 1) / 4 / ρ < ρ := by
            rw [show ρ + 1 + 4 * (ρ * ρ) - ρ - 1 = 4 * (ρ * ρ) by omega,
              Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel _ hρ]
            exact lt_irrefl ρ
          rw [tileLit, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (fun hc => hq hc.1)] at hj
          simpa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] using hj
        | succ i ih =>
          intro hi
          obtain ⟨j, hj3, hj⟩ := h i (by omega) t ht u hu
          rw [tileLit, ite_eq_left (by omega)] at hj
          have h₀ := ih (by omega)
          have h₁ := hno i (by omega)
          split_ifs at hj <;>
            simp only [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt ht,
              Nat.mod_eq_of_lt hu] at hj
          · exact absurd (h₀.symm.trans hj) (by simp)
          · exact absurd hj h₁
          · exact hj
      obtain ⟨j, -, hj⟩ := h ρ (by omega) t ht u hu
      rw [tileLit, ite_eq_right (lt_irrefl ρ), ite_eq_left rfl] at hj
      simp only [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at hj
      exact absurd ((hg ρ le_rfl).symm.trans hj) (by simp)
    let τ (t u : ℕ) : ℕ := if h : ∃ r < ρ, σ r t u = true then h.choose else 0
    have hτ {t u : ℕ} (ht : t < 2 ^ m) (hu : u < 2 ^ M) : σ (τ t u) t u = true := by
      simp only [τ, dite_eq_left (hex t ht u hu)]
      exact (hex t ht u hu).choose_spec.2
    have hτρ (t u : ℕ) : τ t u < ρ := by
      simp only [τ]
      split
      · exact (‹∃ r < ρ, σ r t u = true›).choose_spec.1
      · exact hρ
    refine ⟨τ, hτρ, fun t ht u hu o ho => ?_⟩
    by_contra hQ
    set r := shifted τ m M t u (pairs o).1 with hr
    set r' := shifted τ m M t u (pairs o).2 with hr'
    have hrρ : r < ρ := hτρ _ _
    have hrρ' : r' < ρ := hτρ _ _
    have hmul : ρ * r' + ρ ≤ ρ * ρ := by
      have := Nat.mul_le_mul_left ρ (Nat.succ_le_of_lt hrρ')
      rwa [Nat.mul_succ] at this
    obtain ⟨j, -, hj⟩ := h (ρ + 1 + (o + 4 * (r + ρ * r'))) (by omega) t ht u hu
    have e₀ : ρ + 1 + (o + 4 * (r + ρ * r')) - ρ - 1 = o + 4 * (r + ρ * r') := by omega
    have e₁ : (o + 4 * (r + ρ * r')) % 4 = o := by omega
    have e₂ : (o + 4 * (r + ρ * r')) / 4 = r + ρ * r' := by omega
    have e₃ : (r + ρ * r') % ρ = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrρ]
    have e₄ : (r + ρ * r') / ρ = r' := by
      rw [Nat.add_mul_div_left _ _ hρ, Nat.div_eq_of_lt hrρ, Nat.zero_add]
    rw [tileLit, ite_eq_right (by omega), ite_eq_right (by omega), e₀, e₁, e₂, e₃, e₄,
      ite_eq_left ⟨hrρ', hQ⟩] at hj
    split_ifs at hj <;>
      exact absurd ((hτ (Nat.mod_lt _ (Nat.two_pow_pos m))
        (Nat.mod_lt _ (Nat.two_pow_pos M))).symm.trans hj) (by simp)
  · rintro ⟨τ, hτ, h⟩
    refine ⟨fun κ t u => if κ < ρ then decide (κ = τ t u) else decide (κ - ρ ≤ τ t u),
      fun κ _ t ht u hu => ?_⟩
    have hmt := Nat.mod_eq_of_lt ht
    have hmu := Nat.mod_eq_of_lt hu
    have hl := hτ t u
    by_cases h₁ : κ < ρ
    · by_cases h₂ : κ ≤ τ t u
      · by_cases h₃ : κ = τ t u
        · refine ⟨1, by norm_num, ?_⟩
          simp [tileLit, hmt, hmu, h₃, hl]
        · refine ⟨2, by norm_num, ?_⟩
          simp only [tileLit, h₁, ite_true, Bool.toNat_false, Nat.add_zero, hmt, hmu,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
            show ¬ ρ + κ + 1 < ρ by omega, decide_eq_true_eq]
          omega
      · refine ⟨0, by norm_num, ?_⟩
        simp only [tileLit, h₁, ite_true, Bool.toNat_false, Nat.add_zero, hmt, hmu,
          show ¬ ρ + κ < ρ by omega, ite_false, decide_eq_false_iff_not]
        omega
    · by_cases h₂ : κ = ρ
      · refine ⟨0, by norm_num, ?_⟩
        simp only [tileLit, h₂, ite_true, Bool.toNat_false, Nat.add_zero, hmt, hmu, lt_irrefl,
          show ¬ ρ + ρ < ρ by omega, ite_false, decide_eq_false_iff_not]
        omega
      · by_cases h₃ : (κ - ρ - 1) / 4 / ρ < ρ ∧
          ¬ Q (fun i => flag x m M t u i) ((κ - ρ - 1) % 4) ((κ - ρ - 1) / 4 % ρ)
            ((κ - ρ - 1) / 4 / ρ)
        · have ho : (κ - ρ - 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
          have hr := Nat.mod_lt ((κ - ρ - 1) / 4) hρ
          by_cases h₄ : (κ - ρ - 1) / 4 % ρ = shifted τ m M t u (pairs ((κ - ρ - 1) % 4)).1
          · refine ⟨1, by norm_num, ?_⟩
            rw [tileLit, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃,
              ite_eq_right one_ne_zero]
            simp only [h₃.1, ite_true, decide_eq_false_iff_not]
            intro h₅
            refine h₃.2 ?_
            have h₆ := h t ht u hu _ ho
            rw [← h₄] at h₆
            exact (show _ = shifted τ m M t u (pairs ((κ - ρ - 1) % 4)).2 from h₅) ▸ h₆
          · refine ⟨0, by norm_num, ?_⟩
            rw [tileLit, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, ite_eq_left rfl]
            simp only [hr, ite_true, decide_eq_false_iff_not]
            exact h₄
        · refine ⟨0, by norm_num, ?_⟩
          rw [tileLit, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
          simp

-- For a finite set of tiles and constraints `Q` on the four pairs of neighbouring cells, some local
-- clause system is satisfiable exactly when the grid has a tiling obeying the constraints.
theorem exists_localSat_iff_tiling {R : Type*} [Finite R] [Nonempty R]
    (Q : (Fin 7 → Bool) → ℕ → R → R → Prop) :
    ∃ (c : ℕ) (cl : ℕ → ℕ → (Fin 7 → Bool) → Lit), (∀ κ j φ, (cl κ j φ).1 < 2 ^ c) ∧
      ∀ (x : List Bool) (m M : ℕ), LocalSat cl x c m M ↔
        ∃ τ : ℕ → ℕ → R, ∀ t < 2 ^ m, ∀ u < 2 ^ M, ∀ o < 4,
          Q (fun i => flag x m M t u i) o (shifted τ m M t u (pairs o).1)
            (shifted τ m M t u (pairs o).2) := by
  let e := Finite.equivFin R
  have hρ : 0 < Nat.card R := Nat.card_pos
  let Q' (φ : Fin 7 → Bool) (o r r' : ℕ) : Prop := ∀ a b : R, e a = r → e b = r' → Q φ o a b
  refine ⟨_, tileLit (Nat.card R) Q', tileLit_lt hρ Q', fun x m M => ?_⟩
  rw [localSat_iff_tiling_nat hρ]
  constructor
  · rintro ⟨τ, hτ, h⟩
    refine ⟨fun t u => e.symm ⟨τ t u, hτ t u⟩, fun t ht u hu o ho => h t ht u hu o ho _ _ ?_ ?_⟩ <;>
      simp [shifted]
  · rintro ⟨τ, h⟩
    refine ⟨fun t u => e (τ t u), fun t u => (e (τ t u)).isLt, fun t ht u hu o ho a b ha hb => ?_⟩
    obtain rfl := e.injective (Fin.ext ha)
    obtain rfl := e.injective (Fin.ext hb)
    exact h t ht u hu o ho

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
