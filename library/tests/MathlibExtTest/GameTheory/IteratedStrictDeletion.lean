/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IteratedStrictDeletion
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Tests for iterated deletion of strictly dominated strategies

The properties of `iteratedDeletion` for any game. On the game of the finite-rationalizability
tests, restated here, a row player with actions `T, M, B` and a column player with actions `L, R`
(row utilities `T = (4, 0)`, `M = (0, 4)`, `B = (1, 1)` against `(L, R)`; column utilities
`L = (1, 1, 3)` and `R = (2, 2, 0)` against `(T, M, B)`), the rounds of strict deletion are:
round `1` deletes `B`, which the half-half mixture of `T` and `M` dominates; round `2` deletes
`L`; round `3` deletes `T`. The last deletion happens in round `3 = (3 - 1) + (2 - 1)`, so the
round bound is attained, and the limit is `{M} × {R}`.
-/

open MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame Convexity

namespace MathlibExtTest.GameTheory.IteratedStrictDeletion

/-! ### The definition for any game -/

section General

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
  (G : StrategicGame ι S)

-- The three components are the rounds of strict deletion, their limit and the rounds of weak
-- deletion.
example : G.iteratedDeletion.1 =
    (G.strictDeletionRound, G.strictDeletionLimit, G.weakDeletionRound) :=
  rfl

-- From round `∑ i, (|S i| - 1)` on, the rounds are the limit.
example (k : ℕ) (hk : ∑ i, (Fintype.card (S i) - 1) ≤ k) :
    G.iteratedDeletion.1.1 k = G.iteratedDeletion.1.2.1 :=
  G.iteratedDeletion.2.2.2.2.2.1 k hk

-- No strategy of the limit is strictly dominated in the restricted game of the limit, and every
-- player keeps a strategy in it.
example : G.IsStrictDeletionTerminal G.strictDeletionLimit :=
  G.isStrictDeletionTerminal_strictDeletionLimit

example (i : ι) : (G.strictDeletionLimit i).Nonempty :=
  G.strictDeletionRound_nonempty _ i

end General

/-! ### The rounds of a concrete game -/

-- Action sets: three rows and two columns.
def A : Fin 2 → Type
  | 0 => Fin 3
  | 1 => Fin 2

instance instFintypeA : ∀ i, Fintype (A i)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | 1 => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqA : ∀ i, DecidableEq (A i)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))

def T : A 0 := (0 : Fin 3)
def M : A 0 := (1 : Fin 3)
def B : A 0 := (2 : Fin 3)
def L : A 1 := (0 : Fin 2)
def R : A 1 := (1 : Fin 2)

theorem T_ne_M : T ≠ M := by decide
theorem T_ne_B : T ≠ B := by decide
theorem M_ne_B : M ≠ B := by decide
theorem L_ne_R : L ≠ R := by decide

theorem A0_cases (b : A 0) : b = T ∨ b = M ∨ b = B := by
  revert b; decide

theorem A1_cases (c : A 1) : c = L ∨ c = R := by
  revert c; decide

theorem sum_A0 (f : A 0 → ℝ) : ∑ b, f b = f T + f M + f B :=
  Fin.sum_univ_three (f := f)

-- Row and column utilities.
def rowPay (r : A 0) (c : A 1) : ℝ := (![![4, 0], ![0, 4], ![1, 1]] : Fin 3 → Fin 2 → ℝ) r c

def colPay (r : A 0) (c : A 1) : ℝ := (![![1, 2], ![1, 2], ![3, 0]] : Fin 3 → Fin 2 → ℝ) r c

@[simp] theorem rowPay_T_L : rowPay T L = 4 := rfl
@[simp] theorem rowPay_T_R : rowPay T R = 0 := rfl
@[simp] theorem rowPay_M_L : rowPay M L = 0 := rfl
@[simp] theorem rowPay_M_R : rowPay M R = 4 := rfl
@[simp] theorem rowPay_B_L : rowPay B L = 1 := rfl
@[simp] theorem rowPay_B_R : rowPay B R = 1 := rfl
@[simp] theorem colPay_T_L : colPay T L = 1 := rfl
@[simp] theorem colPay_T_R : colPay T R = 2 := rfl
@[simp] theorem colPay_M_L : colPay M L = 1 := rfl
@[simp] theorem colPay_M_R : colPay M R = 2 := rfl
@[simp] theorem colPay_B_L : colPay B L = 3 := rfl
@[simp] theorem colPay_B_R : colPay B R = 0 := rfl

-- The profile with row `r` and column `c`, and the game.
def prof (r : A 0) (c : A 1) : ∀ i, A i
  | 0 => r
  | 1 => c

def game : StrategicGame (Fin 2) A where
  payoff i σ := match i with
    | 0 => rowPay (σ 0) (σ 1)
    | 1 => colPay (σ 0) (σ 1)
  strategy_nonempty i := match i with
    | 0 => ⟨T⟩
    | 1 => ⟨L⟩

theorem payoff_row_update (σ : ∀ i, A i) (b : A 0) :
    game.payoff 0 (Function.update σ 0 b) = rowPay b (σ 1) := by
  simp [game]

theorem payoff_col_update (σ : ∀ i, A i) (c : A 1) :
    game.payoff 1 (Function.update σ 1 c) = colPay (σ 0) c := by
  simp [game]

theorem sum_single_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ b, (StdSimplex.single (R := ℝ) a).weights b * f b = f a := by
  simp [StdSimplex.weights_single, Finsupp.single_apply]

-- The half-half mixture of `T` and `M`.
noncomputable def halfTMWeights (b : A 0) : ℝ := if b = B then 0 else 1 / 2

noncomputable def halfTM : StdSimplex ℝ (A 0) :=
  StdSimplex.ofWeights halfTMWeights
    (fun b ↦ by unfold halfTMWeights; split_ifs <;> norm_num)
    (by rw [sum_A0]; simp [halfTMWeights, T_ne_B, M_ne_B]; norm_num)

theorem halfTM_weights (b : A 0) : halfTM.weights b = halfTMWeights b :=
  StdSimplex.ofWeights_weights _ _ _ b

-- Families of surviving strategies.
def fam (r : Set (A 0)) (c : Set (A 1)) : ∀ i, Set (A i)
  | 0 => r
  | 1 => c

def X1 : ∀ i, Set (A i) := fam {T, M} Set.univ
def X2 : ∀ i, Set (A i) := fam {T, M} {R}
def X3 : ∀ i, Set (A i) := fam {M} {R}

-- `B` is strictly dominated in the whole game by the half-half mixture of `T` and `M`.
theorem B_dominated : game.IsStrictlyDominatedIn ⊤ 0 B := by
  refine ⟨halfTM, fun _ _ ↦ trivial, fun σ _ ↦ ?_⟩
  simp only [payoff_row_update, sum_A0, halfTM_weights, halfTMWeights, T_ne_B, M_ne_B,
    ↓reduceIte]
  rcases A1_cases (σ 1) with h | h <;> rw [h] <;> norm_num

-- `L` is strictly dominated by `R` against the rows `T` and `M`.
theorem L_dominated : game.IsStrictlyDominatedIn X1 1 L := by
  refine ⟨StdSimplex.single R, fun _ _ ↦ trivial, fun σ hσ ↦ ?_⟩
  have h0 : σ 0 ∈ ({T, M} : Set (A 0)) := hσ 0 (by decide)
  rw [sum_single_mul]
  simp only [payoff_col_update, neg_lt_neg_iff]
  rcases h0 with h | h <;> rw [h] <;> norm_num

-- `T` is strictly dominated by `M` against the column `R`.
theorem T_dominated : game.IsStrictlyDominatedIn X2 0 T := by
  refine ⟨StdSimplex.single M, fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · have : b = M := by
      by_contra hne
      exact hb (by simp [StdSimplex.weights_single, Ne.symm hne])
    rw [this]
    exact Or.inr rfl
  · have h1 : σ 1 ∈ ({R} : Set (A 1)) := hσ 1 (by decide)
    rw [Set.mem_singleton_iff] at h1
    rw [sum_single_mul]
    simp only [payoff_row_update, neg_lt_neg_iff, h1]
    norm_num

-- A strategy with the largest payoff against an admissible profile is not strictly dominated.
theorem not_dominated_row {X : ∀ i, Set (A i)} {a : A 0} (c : A 1) (hc : c ∈ X 1)
    (hmax : ∀ b ∈ X 0, rowPay b c ≤ rowPay a c) : ¬ game.IsStrictlyDominatedIn X 0 a :=
  game.not_isStrictlyDominatedIn_of_forall_le (prof a c)
    (fun j hj ↦ by
      have hj1 : j = 1 := by
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> simp_all
      subst hj1
      exact hc)
    (fun b hb ↦ by simpa [payoff_row_update, prof] using hmax b hb)

theorem not_dominated_col {X : ∀ i, Set (A i)} {a : A 1} (r : A 0) (hr : r ∈ X 0)
    (hmax : ∀ b ∈ X 1, colPay r b ≤ colPay r a) : ¬ game.IsStrictlyDominatedIn X 1 a :=
  game.not_isStrictlyDominatedIn_of_forall_le (prof r a)
    (fun j hj ↦ by
      have hj0 : j = 0 := by
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> simp_all
      subst hj0
      exact hr)
    (fun b hb ↦ by simpa [payoff_col_update, prof] using hmax b hb)

theorem round1 : game.strictDeletionRound 1 = X1 := by
  funext i
  match i with
  | 0 =>
    ext a
    rw [mem_strictDeletionRound_succ, strictDeletionRound_zero]
    rcases A0_cases a with rfl | rfl | rfl
    · refine iff_of_true ⟨trivial, not_dominated_row L trivial fun b _ ↦ ?_⟩ (Or.inl rfl)
      rcases A0_cases b with rfl | rfl | rfl <;> norm_num
    · refine iff_of_true ⟨trivial, not_dominated_row R trivial fun b _ ↦ ?_⟩ (Or.inr rfl)
      rcases A0_cases b with rfl | rfl | rfl <;> norm_num
    · refine iff_of_false (fun h ↦ h.2 B_dominated) ?_
      simp [X1, fam, T_ne_B.symm, M_ne_B.symm]
  | 1 =>
    ext a
    rw [mem_strictDeletionRound_succ, strictDeletionRound_zero]
    refine iff_of_true ⟨trivial, ?_⟩ (Set.mem_univ a)
    rcases A1_cases a with rfl | rfl
    · refine not_dominated_col B trivial fun b _ ↦ ?_
      rcases A1_cases b with rfl | rfl <;> norm_num
    · refine not_dominated_col T trivial fun b _ ↦ ?_
      rcases A1_cases b with rfl | rfl <;> norm_num

theorem round2 : game.strictDeletionRound 2 = X2 := by
  funext i
  match i with
  | 0 =>
    ext a
    rw [mem_strictDeletionRound_succ, round1]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · refine not_dominated_row L trivial fun b hb ↦ ?_
      rcases hb with rfl | rfl <;> norm_num
    · refine not_dominated_row R trivial fun b hb ↦ ?_
      rcases hb with rfl | rfl <;> norm_num
  | 1 =>
    ext a
    rw [mem_strictDeletionRound_succ, round1]
    rcases A1_cases a with rfl | rfl
    · refine iff_of_false (fun h ↦ h.2 L_dominated) ?_
      simp [X2, fam, L_ne_R]
    · refine iff_of_true ⟨trivial, not_dominated_col T (Or.inl rfl) fun b _ ↦ ?_⟩ rfl
      rcases A1_cases b with rfl | rfl <;> norm_num

theorem round3 : game.strictDeletionRound 3 = X3 := by
  funext i
  match i with
  | 0 =>
    ext a
    rw [mem_strictDeletionRound_succ, round2]
    rcases A0_cases a with rfl | rfl | rfl
    · refine iff_of_false (fun h ↦ h.2 T_dominated) ?_
      simp [X3, fam, T_ne_M]
    · refine iff_of_true ⟨Or.inr rfl, not_dominated_row R rfl fun b hb ↦ ?_⟩ rfl
      rcases hb with rfl | rfl <;> norm_num
    · refine iff_of_false (fun h ↦ ?_) ?_
      · simpa [X2, fam, T_ne_B.symm, M_ne_B.symm] using h.1
      · simp [X3, fam, M_ne_B.symm]
  | 1 =>
    ext a
    rw [mem_strictDeletionRound_succ, round2]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rw [show a = R from h]
    exact game.not_isStrictlyDominatedIn_of_eq_singleton
      (fun j ↦ match j with | 0 => ⟨T, Or.inl rfl⟩ | 1 => ⟨R, rfl⟩) rfl

-- The round bound is `(3 - 1) + (2 - 1) = 3`, so the limit is round `3`, `{M} × {R}`.
example : game.strictDeletionLimit = X3 := by
  rw [← round3]
  rfl

-- Round `3` still deletes `T`: the round bound is attained.
example : game.strictDeletionRound 3 ≠ game.strictDeletionRound 2 := by
  rw [round3, round2]
  intro h
  have hT : T ∈ X3 0 := by rw [h]; exact Or.inl rfl
  simp [X3, fam, T_ne_M] at hT

end MathlibExtTest.GameTheory.IteratedStrictDeletion
