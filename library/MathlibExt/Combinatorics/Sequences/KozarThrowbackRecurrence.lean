/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

@[expose] public section

namespace MetaMathlibExt

section

private def tbStep (Y : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < Y 0 then Y (i + 1) else if i = Y 0 then Y 0 else Y i

private def tbX : ℕ → ℕ := fun i => i + 3

private def Yseq (k : ℕ) : ℕ → ℕ := Nat.iterate tbStep k tbX

private theorem tbStep_injective (Y : ℕ → ℕ) (hY : Function.Injective Y) :
    Function.Injective (tbStep Y) := by
  intro a b hab
  unfold tbStep at hab
  split_ifs at hab <;> apply hY at hab <;> omega

private theorem tbStep_mem (Y : ℕ → ℕ) (i : ℕ) : ∃ j, tbStep Y i = Y j := by
  unfold tbStep
  by_cases h : i < Y 0
  · exact ⟨i + 1, by rw [ite_eq_left h]⟩
  · by_cases h2 : i = Y 0
    · exact ⟨0, by rw [ite_eq_right h, ite_eq_left h2]⟩
    · exact ⟨i, by rw [ite_eq_right h, ite_eq_right h2]⟩

private theorem tbStep_fwd (Y : ℕ → ℕ) (p : ℕ) (hp : 1 ≤ p) (h : p - 1 < Y 0) :
    tbStep Y (p - 1) = Y p := by
  unfold tbStep
  rw [ite_eq_left h]
  have hpp : p - 1 + 1 = p := by omega
  rw [hpp]

private theorem tbStep_fwd_stay (Y : ℕ → ℕ) (p : ℕ) (hp : 1 ≤ p) (h : ¬ p - 1 < Y 0) :
    tbStep Y p = Y p := by
  unfold tbStep
  have h1 : ¬ p < Y 0 := by omega
  have h2 : ¬ p = Y 0 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

private theorem tbStep_preimage (Y : ℕ → ℕ) (p : ℕ) : ∃ p', tbStep Y p' = Y p := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨Y 0, ?_⟩
    unfold tbStep
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  · have hp1 : 1 ≤ p := by omega
    by_cases h : p - 1 < Y 0
    · exact ⟨p - 1, tbStep_fwd Y p hp1 h⟩
    · exact ⟨p, tbStep_fwd_stay Y p hp1 h⟩

private theorem Yseq_succ (k : ℕ) (i : ℕ) : Yseq (k + 1) i = tbStep (Yseq k) i :=
  congrFun (Function.iterate_succ_apply' tbStep k tbX) i

private theorem tbX_injective : Function.Injective tbX := by
  intro a b hab
  unfold tbX at hab
  simp at hab
  omega

private theorem three_le_tbX (i : ℕ) : 3 ≤ tbX i := by
  unfold tbX
  show 3 ≤ i + 3
  omega

private theorem three_le_Yseq (k : ℕ) (i : ℕ) : 3 ≤ Yseq k i := by
  induction k generalizing i with
  | zero => exact three_le_tbX i
  | succ k ih =>
    rw [Yseq_succ]
    obtain ⟨j, hj⟩ := tbStep_mem (Yseq k) i
    rw [hj]
    exact ih j

private theorem Yseq_injective (k : ℕ) : Function.Injective (Yseq k) := by
  induction k with
  | zero => exact tbX_injective
  | succ k ih =>
    intro a b hab
    rw [Yseq_succ, Yseq_succ] at hab
    exact tbStep_injective (Yseq k) ih hab

private theorem Yseq_pos_exists (k : ℕ) (v : ℕ) (hv : 3 ≤ v) : ∃ p, Yseq k p = v := by
  have hj : tbX (v - 3) = v := by
    unfold tbX
    show v - 3 + 3 = v
    omega
  induction k with
  | zero => exact ⟨v - 3, hj⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨p', hp'⟩ := tbStep_preimage (Yseq k) p
    refine ⟨p', ?_⟩
    rw [Yseq_succ, hp', hp]

private theorem key (p : ℕ) :
    ∀ (k0 : ℕ) (v : ℕ), 3 ≤ v → Yseq k0 p = v → ∃ k, k0 ≤ k ∧ Yseq k 0 = v := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro k0 v hv hpos
    by_cases hp0 : p = 0
    · subst hp0
      exact ⟨k0, le_rfl, hpos⟩
    have hp : 1 ≤ p := by omega
    suffices ∃ k ≥ k0, Yseq k (p - 1) = v by
      obtain ⟨k, hk, hkv⟩ := this
      obtain ⟨m, hm, hmv⟩ := ih (p - 1) (by omega) k v hv hkv
      exact ⟨m, hk.trans hm, hmv⟩
    -- If `v` never moves one place left, every step leaves it at `p`.
    by_contra hnever
    push Not at hnever
    have hsmall (k : ℕ) (hk : k0 ≤ k) (hkv : Yseq k p = v) : ¬ p - 1 < Yseq k 0 := by
      intro hlt
      apply hnever (k + 1) (hk.trans (Nat.le_succ k))
      rw [Yseq_succ, tbStep_fwd _ p hp hlt, hkv]
    have hstay (k : ℕ) (hk : k0 ≤ k) : Yseq k p = v := by
      induction k, hk using Nat.le_induction with
      | base => exact hpos
      | succ k hk ihk =>
        rw [Yseq_succ, tbStep_fwd_stay _ p hp (hsmall k hk ihk), ihk]
    -- The `p` distinct entries ahead of `v` cannot all fit in [3, p).
    have hcard : (Finset.Ico 3 p).card < ((Finset.range p).image (Yseq k0)).card := by
      rw [Nat.card_Ico, Finset.card_image_of_injective _ (Yseq_injective k0), Finset.card_range]
      omega
    obtain ⟨y, hy, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi3 := three_le_Yseq k0 i
    have hlarge : p ≤ Yseq k0 i := le_of_not_gt fun h => hout (Finset.mem_Ico.mpr ⟨hi3, h⟩)
    -- By induction this earlier entry leads, forcing the shift.
    obtain ⟨k, hk, heq⟩ := ih i (Finset.mem_range.mp hi) k0 _ hi3 rfl
    exact hsmall k hk (hstay k hk) (by omega)

/-- **Kozar's conjecture on the throwback sequence.** For a sequence
$Y = (Y_0, Y_1, Y_2, \dots)$ of natural numbers, the throwback step produces the sequence $Y'$
with $Y'_i = Y_{i+1}$ for $i < Y_0$, $Y'_{Y_0} = Y_0$, and $Y'_i = Y_i$ for $i > Y_0$: the
leading term $Y_0$ moves to index $Y_0$, the terms $Y_1, \dots, Y_{Y_0}$ shift one place to the
left, and all later terms stay in place. Let $X$ be the sequence with $X_i = i + 3$ (that is,
$3, 4, 5, \dots$), and let $T_k$ be the leading term of the sequence obtained from $X$ by $k$
throwback steps. Then for every natural number $n \ge 3$ and every natural number $N$ there is
$k \ge N$ with $T_k = n$; that is, every $n \ge 3$ equals $T_k$ for infinitely many $k$.

This is Kozar's conjecture for OEIS A357081. Darnell and Dribus prove a more general recurrence
theorem for every sequence of distinct positive integers.

Source: Jesiah Darnell and
Benjamin F. Dribus, “Throwback Sequences of Positive Integers”,
`https://cs.uwaterloo.ca/journals/JIS/VOL28/Dribus/dribus4.tex`
(full SHA-256 `91dac9c7d7f6c550c7644258f70d07a03c43f6c7ffc28235addd4dc7598ac86b`);
conjecture/introduction lines 71–80 (span SHA-256
`70d48f104dceb3101445c02233f446b984d48e2f9843a23a7ea661e55741e449`); exact
throwback definition lines 98–103 (span SHA-256
`6c3a467d42a32e27785634c47c0c2e0ab98cbb5c1b8c8170b0f23ad6d6dfeefc`); general
recurrence theorem and proof lines 124–137 (span SHA-256
`fae94ddbaa20aa3fee2d0efef1edd5ee1a73dc13ba62c6053c969a09e915abb5`);
concept id `jis_grounded_4375195697bd0ce6cf205efc`.

Proves `Wanted` entry `kozar_throwback_recurrence`.
-/
theorem kozar_throwback_recurrence :
    let throwbackStep : (ℕ → ℕ) → (ℕ → ℕ) := fun Y i =>
      if i < Y 0 then Y (i + 1) else if i = Y 0 then Y 0 else Y i
    let X : ℕ → ℕ := fun i => i + 3
    let T : ℕ → ℕ := fun k => (Nat.iterate throwbackStep k X) 0
    ∀ n : ℕ, 3 ≤ n → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ T k = n := by
  intro throwbackStep X T n hn N
  obtain ⟨p, hp⟩ := Yseq_pos_exists N n hn
  obtain ⟨k, hkN, hk_eq⟩ := key p N n hn hp
  exact ⟨k, hkN, hk_eq⟩

end

end MetaMathlibExt
