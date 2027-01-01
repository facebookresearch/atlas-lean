/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.InformationTheory.LogSum

/-!
# Fano's inequality

For a joint distribution `p` on `α × β` with full support and an estimator `g : β → α`, the
conditional entropy `H(X | Y)` is at most `h(Pe) + Pe log(|α| - 1)`, where `Pe` is the
probability that `g` guesses wrong and `h` is the binary entropy.
-/

@[expose] public section

open Finset BigOperators

namespace MathlibExt.InformationTheory.Fano

/-- **Fano's inequality, general form.** Let $\alpha$ and $\beta$ be finite nonempty sets with
$|\alpha| \ge 2$, let $p : \alpha \times \beta \to \mathbb{R}$ satisfy $p(a, b) > 0$ for all
$a, b$ and $\sum_{a, b} p(a, b) = 1$, and let $g : \beta \to \alpha$. Put
$p_Y(b) = \sum_a p(a, b)$, let $P_e = \sum_b \sum_{a \ne g(b)} p(a, b)$ be the probability that
$g$ guesses wrong, and let $H(X \mid Y) = -\sum_{a, b} p(a, b) \log (p(a, b) / p_Y(b))$, where
$\log$ is the natural logarithm. Then
$$H(X \mid Y) \le -P_e \log P_e - (1 - P_e) \log (1 - P_e) + P_e \log (|\alpha| - 1).$$

This version does not assume decidable equality on $\beta$. -/
theorem fano_inequality_general
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq α]
    (p : α → β → ℝ)
    (hp_pos : ∀ a b, 0 < p a b)
    (hp_sum : ∑ a : α, ∑ b : β, p a b = 1)
    (g : β → α)
    (hcard : 2 ≤ Fintype.card α) :
    let pY : β → ℝ := fun y => ∑ a : α, p a y
    let Pe : ℝ := ∑ b : β, ∑ a : α, if g b ≠ a then p a b else 0
    let HXY : ℝ := -(∑ a : α, ∑ b : β, p a b * Real.log (p a b / pY b))
    HXY ≤ -Pe * Real.log Pe - (1 - Pe) * Real.log (1 - Pe)
      + Pe * Real.log ((Fintype.card α - 1 : ℕ) : ℝ) := by
  intro pY Pe HXY
  let U : Finset (β × α) := univ ×ˢ univ
  let C := U.filter (fun x => g x.1 = x.2)
  let E := U.filter (fun x => g x.1 ≠ x.2)
  let P : β × α → ℝ := fun x => p x.2 x.1
  let Q : β × α → ℝ := fun x => pY x.1
  have split_sum (f : β × α → ℝ) :
      (∑ x ∈ C, f x) + (∑ x ∈ E, f x) = ∑ a, ∑ b, f (b, a) :=
    (sum_filter_add_sum_filter_not U (fun x => g x.1 = x.2) f).trans
      (sum_product_right univ univ f)
  have hPE : ∑ x ∈ E, P x = Pe := by
    unfold E U
    rw [sum_filter, sum_product]
  have hPC : ∑ x ∈ C, P x = 1 - Pe := by
    rw [eq_sub_iff_add_eq, ← hPE, split_sum]
    exact hp_sum
  -- Each observation contributes its marginal once on C and |α| - 1 times on E.
  have hY : ∑ b, pY b = 1 := by
    unfold pY
    rw [sum_comm]
    exact hp_sum
  have hQC : ∑ x ∈ C, Q x = 1 := by
    unfold C U
    rw [sum_filter, sum_product]
    simpa only [Q, Fintype.sum_ite_eq] using hY
  have hQE : ∑ x ∈ E, Q x = ((Fintype.card α - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, eq_sub_iff_add_eq', ← hQC, split_sum]
    simp [Q, hY]
  have logSum (s : Finset (β × α)) :=
    Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div s P Q
      (fun x _ => (hp_pos x.2 x.1).le)
      (fun x _ => sum_pos (fun a _ => hp_pos a x.1) univ_nonempty)
  have h := neg_le_neg (add_le_add (logSum C) (logSum E))
  rw [split_sum, hPC, hPE, hQC, hQE, div_one] at h
  have hPe : 0 < Pe := by
    rw [← hPE]
    refine sum_pos (fun x _ => hp_pos x.2 x.1) ?_
    obtain ⟨b⟩ := ‹Nonempty β›
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hcard (g b)
    exact ⟨(b, a), by simp [E, U, ha.symm]⟩
  have hK : ((Fintype.card α - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α - 1 ≠ 0)
  refine h.trans_eq ?_
  rw [Real.log_div hPe.ne' hK]
  ring

set_option linter.unusedDecidableInType false in
/--
**Fano's inequality.** Let $\alpha$ and $\beta$ be finite nonempty sets with $|\alpha| \ge 2$, let
$p : \alpha \times \beta \to \mathbb{R}$ satisfy $p(a, b) > 0$ for all $a, b$ and
$\sum_{a, b} p(a, b) = 1$, and let $g : \beta \to \alpha$ be an estimator. Put
$p_Y(b) = \sum_a p(a, b)$, let $P_e = \sum_b \sum_{a \ne g(b)} p(a, b)$ be the probability that
$g$ guesses wrong, and let $H(X \mid Y) = -\sum_{a, b} p(a, b) \log (p(a, b) / p_Y(b))$, where
$\log$ is the natural logarithm. Then
$$H(X \mid Y) \le -P_e \log P_e - (1 - P_e) \log (1 - P_e) + P_e \log (|\alpha| - 1).$$

Source: R. M. Fano, Transmission of Information, MIT Press (1961).
Proves `Wanted` entry `fano_inequality`.
It follows from `fano_inequality_general`; the unused `[DecidableEq β]` keeps the source's shape.
-/
theorem fano_inequality
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq α] [DecidableEq β]
    (p : α → β → ℝ)
    (hp_pos : ∀ a b, 0 < p a b)
    (hp_sum : ∑ a : α, ∑ b : β, p a b = 1)
    (g : β → α)
    (hcard : 2 ≤ Fintype.card α) :
    let pY : β → ℝ := fun y => ∑ a : α, p a y
    let Pe : ℝ := ∑ b : β, ∑ a : α, if g b ≠ a then p a b else 0
    let HXY : ℝ := -(∑ a : α, ∑ b : β, p a b * Real.log (p a b / pY b))
    HXY ≤ -Pe * Real.log Pe - (1 - Pe) * Real.log (1 - Pe)
      + Pe * Real.log ((Fintype.card α - 1 : ℕ) : ℝ) :=
  fano_inequality_general p hp_pos hp_sum g hcard

end MathlibExt.InformationTheory.Fano
