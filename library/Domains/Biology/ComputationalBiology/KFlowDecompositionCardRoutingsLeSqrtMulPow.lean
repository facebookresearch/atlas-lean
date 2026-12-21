/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds


/-!
# The number of routings over a top-cut

For a finite arc type, arbitrary arc endpoints and vertex numbering, and `k ≥ 2`,
`card_routings_le_sqrt_mul_pow` bounds the number of surjections onto a top-cut by
`√k · (0.649 k) ^ k`. The proof bounds Stirling numbers by weighted binomial coefficients
and applies a factorial estimate; the cases `k = 2` and `k = 3` are checked directly.

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Lemma 4 (and its proof),
<https://doi.org/10.48550/arXiv.1706.07851>.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow

open Domains.Biology.ComputationalBiology.FlowDecomposition

open scoped Classical in
private abbrev surjCount (n m : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin m // Function.Surjective f}

private lemma tail_avoids {n m : ℕ}
    (f : {f : Fin (n + 1) → Fin (m + 1) // Function.Surjective f})
    (h : ¬ Function.Surjective (fun j : Fin n => f.1 j.succ)) (j : Fin n) :
    f.1 j.succ ≠ f.1 0 := by
  intro hj
  apply h
  intro b
  obtain ⟨i, hi⟩ := f.2 b
  cases i using Fin.cases with
  | zero => exact ⟨j, hj.trans hi⟩
  | succ i => exact ⟨i, hi⟩

private lemma tail_pred_surj {n m : ℕ}
    (f : {f : Fin (n + 1) → Fin (m + 1) // Function.Surjective f})
    (h : ¬ Function.Surjective (fun j : Fin n => f.1 j.succ)) :
    Function.Surjective (fun j : Fin n =>
      (finSuccAboveEquiv (f.1 0)).symm ⟨f.1 j.succ, tail_avoids f h j⟩) := by
  intro b
  obtain ⟨i, hi⟩ := f.2 ((f.1 0).succAbove b)
  cases i using Fin.cases with
  | zero => exact (Fin.succAbove_ne (f.1 0) b hi.symm).elim
  | succ i => exact ⟨i, by
      apply (finSuccAboveEquiv (f.1 0)).injective
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply]
      exact Subtype.ext hi⟩

open scoped Classical in
private noncomputable def surjEncode (n m : ℕ)
    (f : {f : Fin (n + 1) → Fin (m + 1) // Function.Surjective f}) :
    (Fin (m + 1) × {f : Fin n → Fin (m + 1) // Function.Surjective f}) ⊕
      (Fin (m + 1) × {f : Fin n → Fin m // Function.Surjective f}) :=
  if h : Function.Surjective (fun j : Fin n => f.1 j.succ) then
    .inl (f.1 0, ⟨fun j => f.1 j.succ, h⟩)
  else .inr (f.1 0, ⟨fun j => (finSuccAboveEquiv (f.1 0)).symm
    ⟨f.1 j.succ, tail_avoids f h j⟩, tail_pred_surj f h⟩)

private lemma surjEncode_injective (n m : ℕ) : Function.Injective (surjEncode n m) := by
  classical
  intro f g hfg
  unfold surjEncode at hfg
  by_cases hf : Function.Surjective (fun j : Fin n => f.1 j.succ)
  · by_cases hg : Function.Surjective (fun j : Fin n => g.1 j.succ)
    · rw [dite_eq_left hf, dite_eq_left hg] at hfg
      have he := Sum.inl.inj hfg
      apply Subtype.ext
      funext j
      cases j using Fin.cases with
      | zero => exact congrArg Prod.fst he
      | succ j => exact congrFun (congrArg (fun p => p.2.1) he) j
    · rw [dite_eq_left hf, dite_eq_right hg] at hfg
      simp at hfg
  · by_cases hg : Function.Surjective (fun j : Fin n => g.1 j.succ)
    · rw [dite_eq_right hf, dite_eq_left hg] at hfg
      simp at hfg
    · rw [dite_eq_right hf, dite_eq_right hg] at hfg
      have he := Sum.inr.inj hfg
      have h0 : f.1 0 = g.1 0 := congrArg Prod.fst he
      apply Subtype.ext
      funext j
      cases j using Fin.cases with
      | zero => exact h0
      | succ j =>
        have hfj := congrArg Subtype.val ((finSuccAboveEquiv (f.1 0)).apply_symm_apply
          ⟨f.1 j.succ, tail_avoids f hf j⟩)
        have hgj := congrArg Subtype.val ((finSuccAboveEquiv (g.1 0)).apply_symm_apply
          ⟨g.1 j.succ, tail_avoids g hg j⟩)
        change (f.1 0).succAbove _ = f.1 j.succ at hfj
        change (g.1 0).succAbove _ = g.1 j.succ at hgj
        exact hfj.symm.trans ((congrArg
          (fun p : Fin (m + 1) × {f : Fin n → Fin m // Function.Surjective f} =>
            p.1.succAbove (p.2.1 j)) he).trans hgj)


private lemma surjCount_step (n m : ℕ) :
    surjCount (n + 1) (m + 1) ≤ (m + 1) * (surjCount n (m + 1) + surjCount n m) := by
  classical
  have h := Fintype.card_le_of_injective (surjEncode n m) (surjEncode_injective n m)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_add] using h

private lemma surjCount_le (n m : ℕ) :
    surjCount n m ≤ Nat.stirlingSecond n m * m.factorial := by
  classical
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      calc surjCount 0 0 ≤ Fintype.card (Fin 0 → Fin 0) := Fintype.card_subtype_le _
        _ = 1 := by simp
    | succ m =>
      have hempty : IsEmpty {f : Fin 0 → Fin (m + 1) // Function.Surjective f} :=
        ⟨fun f => by obtain ⟨j, _⟩ := f.2 0; exact Fin.elim0 j⟩
      simp [surjCount]
  | succ n ih =>
    cases m with
    | zero => simp [surjCount]
    | succ m =>
      calc surjCount (n + 1) (m + 1)
          ≤ (m + 1) * (surjCount n (m + 1) + surjCount n m) := surjCount_step n m
        _ ≤ (m + 1) * (Nat.stirlingSecond n (m + 1) * (m + 1).factorial +
            Nat.stirlingSecond n m * m.factorial) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (ih _) (ih _))
        _ = Nat.stirlingSecond (n + 1) (m + 1) * (m + 1).factorial := by
          rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
          ring


private lemma stirling_weight_bound (n m : ℕ) (hm : m ≤ n) :
    (Nat.stirlingSecond (n + 1) (m + 1) : ℝ) * ((m + 1).factorial : ℝ) ≤
      ((n + 1).factorial : ℝ) * (n.choose m : ℝ) * (1 / 2 : ℝ) ^ (n - m) := by
  induction n generalizing m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hm; norm_num [Nat.stirlingSecond_self]
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst m
      simp [Nat.stirlingSecond_self]
    have hm' : m ≤ n := by omega
    cases m with
    | zero =>
      have h : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ n := by
        simpa [Nat.stirlingSecond_one_right] using ih 0 (Nat.zero_le n)
      simp only [Nat.zero_add, Nat.stirlingSecond_one_right, Nat.factorial_one,
        Nat.cast_one, Nat.choose_zero_right, mul_one, Nat.sub_zero]
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith [mul_nonneg hn
        (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ n)]
    | succ m =>
      have h₁ := ih (m + 1) hm'
      have h₀ := ih m (by omega)
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hc₁ : (n.choose (m + 1) : ℝ) =
          ((n + 1).choose (m + 1) : ℝ) * ((n : ℝ) - m) / ((n : ℝ) + 1) := by
        apply (eq_div_iff hn).mpr
        have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n (m + 1))
        rw [Nat.add_sub_add_right] at h
        push_cast [Nat.cast_sub (by omega : m ≤ n)] at h
        exact h
      have hc₀ : (n.choose m : ℝ) =
          ((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1) := by
        apply (eq_div_iff hn).mpr
        exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.add_one_mul_choose_eq n m)
      have hp : (1 / 2 : ℝ) ^ (n - m) = (1 / 2 : ℝ) ^ (n - (m + 1)) / 2 := by
        have he : n - m = n - (m + 1) + 1 := by omega
        rw [he, pow_succ]
        ring
      have hcoeff : ((m : ℝ) + 2) * (2 * n - m + 1) ≤
          ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - m by linarith)
          (show (0 : ℝ) ≤ n - m - 1 by linarith)]
      have hrec : (Nat.stirlingSecond (n + 1 + 1) (m + 1 + 1) : ℝ) *
          ((m + 1 + 1).factorial : ℝ) =
          ((m : ℝ) + 2) * ((Nat.stirlingSecond (n + 1) (m + 1 + 1) : ℝ) *
            ((m + 1 + 1).factorial : ℝ) +
            (Nat.stirlingSecond (n + 1) (m + 1) : ℝ) * ((m + 1).factorial : ℝ)) := by
        rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ (m + 1)]
        push_cast
        ring
      rw [hrec]
      calc ((m : ℝ) + 2) *
          ((Nat.stirlingSecond (n + 1) (m + 1 + 1) : ℝ) *
              ((m + 1 + 1).factorial : ℝ) +
            (Nat.stirlingSecond (n + 1) (m + 1) : ℝ) * ((m + 1).factorial : ℝ))
          ≤ ((m : ℝ) + 2) * (((n + 1).factorial : ℝ) *
              (n.choose (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (n - (m + 1)) +
            ((n + 1).factorial : ℝ) * (n.choose m : ℝ) * (1 / 2 : ℝ) ^ (n - m)) :=
              mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) (by positivity)
        _ = (((n + 1).factorial : ℝ) * ((n + 1).choose (m + 1) : ℝ) *
            (1 / 2 : ℝ) ^ (n - (m + 1)) / (2 * ((n : ℝ) + 1))) *
              (((m : ℝ) + 2) * (2 * n - m + 1)) := by
          rw [hc₁, hc₀, hp]
          field_simp [hn]
          ring
        _ ≤ (((n + 1).factorial : ℝ) * ((n + 1).choose (m + 1) : ℝ) *
            (1 / 2 : ℝ) ^ (n - (m + 1)) / (2 * ((n : ℝ) + 1))) *
              (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = ((n + 1 + 1).factorial : ℝ) * ((n + 1).choose (m + 1) : ℝ) *
            (1 / 2 : ℝ) ^ (n + 1 - (m + 1)) := by
          rw [Nat.add_sub_add_right, hp, Nat.factorial_succ (n + 1), Nat.cast_mul]
          push_cast
          field_simp [hn]
          ring


private lemma stirling_bound (n m : ℕ) :
    (Nat.stirlingSecond (n + 1) m : ℝ) * (m.factorial : ℝ) ≤
      ((n + 1).factorial : ℝ) * (3 / 2 : ℝ) ^ n := by
  by_cases hm : m ≤ n + 1
  · cases m with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul]
      positivity
    | succ m =>
      have h := stirling_weight_bound n m (by omega)
      have hb : (n.choose m : ℝ) * (1 / 2 : ℝ) ^ (n - m) ≤ (3 / 2 : ℝ) ^ n := by
        calc (n.choose m : ℝ) * (1 / 2 : ℝ) ^ (n - m)
            ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (1 / 2 : ℝ) ^ (n - j) :=
              Finset.single_le_sum (fun j _ => (by positivity :
                (0 : ℝ) ≤ (n.choose j : ℝ) * (1 / 2 : ℝ) ^ (n - j)))
                (Finset.mem_range.mpr (by omega))
          _ = (3 / 2 : ℝ) ^ n := by
            simpa only [one_pow, one_mul, mul_comm, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
              using (add_pow (1 : ℝ) (1 / 2) n).symm
      exact h.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (n + 1).factorial))
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    positivity

private lemma factorial_bound (n : ℕ) :
    ((n + 1).factorial : ℝ) ≤
      Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) * (1 / Real.exp 1) ^ n := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  change Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hd : 0 < Real.sqrt (2 * (n + 1 : ℝ)) * ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1) :=
    by positivity
  push_cast at h
  have h' := (div_le_iff₀ hd).mp h
  calc ((n + 1).factorial : ℝ)
      ≤ (Real.exp 1 / Real.sqrt 2) *
          (Real.sqrt (2 * (n + 1 : ℝ)) * ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1)) := by
        simpa using h'
    _ = Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) * (1 / Real.exp 1) ^ n := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, pow_succ, one_div_pow]
      field_simp
      ring

private lemma numerical_bound (n : ℕ) (hn : 3 ≤ n) :
    ((n + 1).factorial : ℝ) * (3 / 2 : ℝ) ^ n ≤
      Real.sqrt (n + 1) * (0.649 * (n + 1)) ^ (n + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hc : (1 / Real.exp 1) * (3 / 2 : ℝ) ≤ 5 / 9 := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    nlinarith
  have hp : (5 / 9 : ℝ) ^ n ≤ 0.649 ^ (n + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, show 3 + m + 1 = 4 + m by omega, pow_add]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      (by positivity) (by positivity)
  calc ((n + 1).factorial : ℝ) * (3 / 2 : ℝ) ^ n
      ≤ (Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) * (1 / Real.exp 1) ^ n) *
          (3 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (factorial_bound n) (by positivity)
    _ = Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) *
        ((1 / Real.exp 1) * (3 / 2 : ℝ)) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) * (5 / 9 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc n) (by positivity)
    _ ≤ Real.sqrt (n + 1) * (n + 1 : ℝ) ^ (n + 1) * 0.649 ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = Real.sqrt (n + 1) * (0.649 * (n + 1)) ^ (n + 1) := by rw [mul_pow]; ring



open scoped Classical in
private lemma routingCount_le_surjCount {V E : Type*} [Fintype E]
    (tail head : E → V) (ord : V → ℕ) (i k : ℕ) :
    (Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card ≤
      surjCount k (Fintype.card (topCut tail head ord i)) := by
  classical
  let C := topCut tail head ord i
  let e := Fintype.equivFin C
  let f : {g : Fin k → E // IsRouting tail head ord i g} →
      {g : Fin k → Fin (Fintype.card C) // Function.Surjective g} := fun g =>
    ⟨fun j => e ⟨g.1 j, g.2.1 j⟩, fun b => by
      obtain ⟨j, hj⟩ := g.2.2 (e.symm b).1 (e.symm b).2
      refine ⟨j, ?_⟩
      have h : (⟨g.1 j, g.2.1 j⟩ : C) = e.symm b := Subtype.ext hj
      change e ⟨g.1 j, g.2.1 j⟩ = b
      rw [h, Equiv.apply_symm_apply]⟩
  have hinj : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    funext j
    have he := congrFun (congrArg Subtype.val hgh) j
    exact congrArg Subtype.val (e.injective he)
  have h := Fintype.card_le_of_injective f hinj
  simpa only [surjCount, Fintype.card_subtype, C] using h

private lemma stirling_real_bound (k m : ℕ) (hk : 2 ≤ k) :
    (Nat.stirlingSecond k m : ℝ) * (m.factorial : ℝ) ≤
      Real.sqrt k * (0.649 * k) ^ k := by
  cases k with
  | zero => omega
  | succ n =>
    by_cases hn : 3 ≤ n
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (stirling_bound n m).trans (numerical_bound n hn)
    have hn' : n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl
    · have hcount : (Nat.stirlingSecond 2 m : ℝ) * (m.factorial : ℝ) ≤ 2 := by
        by_cases hm : m ≤ 2
        · interval_cases m <;> norm_num [Nat.stirlingSecond]
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
          norm_num
      have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hb : (2 : ℝ) ≤ Real.sqrt 2 * (0.649 * 2) ^ 2 := by
        nlinarith
      exact hcount.trans hb
    · have hcount : (Nat.stirlingSecond 3 m : ℝ) * (m.factorial : ℝ) ≤ 6 := by
        by_cases hm : m ≤ 3
        · interval_cases m <;> norm_num [Nat.stirlingSecond]
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
          norm_num
      have hs : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      have hb : (6 : ℝ) ≤ Real.sqrt 3 * (0.649 * 3) ^ 3 := by
        nlinarith
      exact hcount.trans hb

open Classical in
/-- **At most √k (0.649 k) ^ k routings over a top-cut.** Let `tail head : E → V` be an arc network
on a finite arc type, `ord : V → ℕ` a vertex numbering, `i ∈ ℕ`, and `k ≥ 2`. Then there are at
most `√k · (0.649 k) ^ k` routings `g : Fin k → E` of `k` paths out of `{v | ord v < i}`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Lemma 4. -/
public theorem card_routings_le_sqrt_mul_pow {V E : Type*} [Fintype E]
    (tail head : E → V) (ord : V → ℕ) (i k : ℕ) (hk : 2 ≤ k) :
    ((Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card : ℝ) ≤
      Real.sqrt k * (0.649 * k) ^ k := by
  calc ((Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card : ℝ)
      ≤ (surjCount k (Fintype.card (topCut tail head ord i)) : ℝ) := by
        exact_mod_cast routingCount_le_surjCount tail head ord i k
    _ ≤ (Nat.stirlingSecond k (Fintype.card (topCut tail head ord i)) : ℝ) *
        ((Fintype.card (topCut tail head ord i)).factorial : ℝ) := by
      exact_mod_cast surjCount_le k (Fintype.card (topCut tail head ord i))
    _ ≤ Real.sqrt k * (0.649 * k) ^ k := stirling_real_bound k _ hk

end Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow
