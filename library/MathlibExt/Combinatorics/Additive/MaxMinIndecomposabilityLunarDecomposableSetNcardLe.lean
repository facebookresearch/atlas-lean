/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposability
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting decomposable lunar numbers

`MetaMathlibExt.lunarDecomposableSet_ncard_le` bounds the number of products of two
nonmonomial lunar numbers.
-/

namespace MetaMathlibExt

@[expose] public section

open Pointwise

section Helpers

-- The b - 1 choices for each positive digit save enough to pay for a factor n ^ 2.
private lemma fiber_constant {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (d : ℝ), 0 < d →
      (n : ℝ) ^ 2 * ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2) ≤
        K * (b : ℝ) ^ (n + 1) * (b : ℝ) ^ (d / 2 - n / b) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have ha : 1 ≤ (b : ℝ) - 1 := by linarith
  let r := (b : ℝ) / (b - 1 : ℝ)
  have hr : 1 < r := (one_lt_div (by linarith : 0 < (b : ℝ) - 1)).mpr (by linarith)
  have hl := Real.log_pos hr
  refine ⟨(4 / Real.log r) ^ 2, by positivity, ?_⟩
  intro n d hd
  let x := ((b : ℝ) - 1) * n / b + d / 2
  have hx : (n : ℝ) / 2 ≤ x := by
    have h : (n : ℝ) / 2 ≤ ((b : ℝ) - 1) * n / b := by
      rw [le_div_iff₀ hb0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    dsimp [x]
    linarith
  have hn : (n : ℝ) ≤ 4 / Real.log r * Real.exp (Real.log r * x / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith [Real.add_one_le_exp (Real.log r * x / 2)]
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves,
    ← Real.rpow_def_of_pos (by linarith : 0 < r)] at hn2
  calc
    _ ≤ ((4 / Real.log r) ^ 2 * r ^ x) * ((b : ℝ) - 1) ^ x :=
      mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg (by linarith) _)
    _ = (4 / Real.log r) ^ 2 * (b : ℝ) ^ x := by
      rw [mul_assoc, ← Real.mul_rpow (by linarith : 0 ≤ r) (by linarith),
        show r * ((b : ℝ) - 1) = b from div_mul_cancel₀ _ (by linarith)]
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast (b : ℝ) (n + 1), ← Real.rpow_add hb0]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      dsimp [x]
      rw [sub_mul, one_mul, sub_div, mul_comm (b : ℝ), mul_div_cancel_right₀ _ hb0.ne']
      linarith

private def shortProducts (b n : ℕ) (v d : ℝ) : Set (Fin (n + 1) → Fin b) :=
  {h | h ∈ lunarDecomposableSet b n \ lunarHoeffdingExtremalSet b n d ∧
    ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
      (∀ k : Fin (n + 1), v < (k : ℝ) → (f k : ℕ) = 0) ∧
      maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}

-- These products are those of the low-degree factor bound; one power of n goes into the constant.
private lemma short_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
      ((shortProducts b n v d).ncard : ℝ) ≤ K * (b : ℝ) ^ (n + 1) *
        (v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (b : ℝ) ^ (d / 2 - n / b)) := by
  obtain ⟨K, hK, hbound⟩ := fiber_constant hb
  refine ⟨K, hK, fun n hn d v hd hv => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  calc ((shortProducts b n v d).ncard : ℝ)
      ≤ v * (n : ℝ) ^ (2 * d + 3) * (2 : ℝ) ^ v *
          ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2) :=
        lunar_low_degree_factor_ncard_le hb n hd hv
    _ = v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v *
          ((n : ℝ) * ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2)) := by
        rw [show 2 * d + 3 = 2 * d + 2 + 1 by ring,
          Real.rpow_add (by linarith : (0 : ℝ) < n), Real.rpow_one]
        ring
    _ ≤ v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v *
          ((n : ℝ) ^ 2 * ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hb1 _)
    _ ≤ v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v *
          (K * (b : ℝ) ^ (n + 1) * (b : ℝ) ^ (d / 2 - n / b)) :=
        mul_le_mul_of_nonneg_left (hbound n d hd) (by positivity)
    _ = _ := by ring

private abbrev LongCode (b n k : ℕ) :=
  Fin (n + 1) × Fin b × (Fin (k + 1) → Fin (b / 2)) × (Fin (n - k + 1) → Fin b)

private def decode {b n k : ℕ} (c : LongCode b n k) : ℕ → ℕ :=
  maxMinMul (fun i => if i = c.1.val then c.2.1.val else digitSeq c.2.2.1 i)
    (digitSeq c.2.2.2)

private def longProducts (b n : ℕ) (v : ℝ) (k : Fin (n + 1)) :
    Set (Fin (n + 1) → Fin b) :=
  {h | v ≤ k.val ∧ digitSeq h ∈ Set.range (decode (b := b) (n := n) (k := k.val))}

private lemma long_mem {b n k : ℕ} (hb : 2 ≤ b) {v : ℝ} (hk : k ≤ n) (hv : v ≤ k)
    {f g h : Fin (n + 1) → Fin b} (hf : lunarLevelCount (b / 2) f ≤ 1)
    (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h)
    (hF : ∀ t, 1 ≤ digitSeq f t → t ≤ k) (hG : ∀ t, 1 ≤ digitSeq g t → t ≤ n - k) :
    h ∈ longProducts b n v ⟨k, by omega⟩ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ∀ i, i ≠ j → (f i : ℕ) < b / 2 := by
    by_cases he : ∃ j, b / 2 ≤ (f j : ℕ)
    · obtain ⟨j, hj⟩ := he
      refine ⟨j, fun i hi => lt_of_not_ge fun h' => hi ?_⟩
      exact Finset.card_le_one_iff.mp hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, fun i _ => lt_of_not_ge fun h' => he ⟨i, h'⟩⟩
  let u : Fin (k + 1) → Fin (b / 2) := fun i =>
    ⟨min (digitSeq f i) (b / 2 - 1), by omega⟩
  let w : Fin (n - k + 1) → Fin b := fun i =>
    g (i.castLE (Nat.add_le_add_right (Nat.sub_le n k) 1))
  have h₁ : (fun i => if i = j.val then (f j).val else digitSeq u i) = digitSeq f := by
    funext i
    by_cases he : i = j.val
    · subst i
      simp only [digitSeq, dite_eq_left j.isLt, ite_true]
    rw [ite_eq_right he]
    by_cases hi : i < k + 1
    · have hin : i < n + 1 := by omega
      have hlt := hj ⟨i, hin⟩ (fun e => he (congrArg Fin.val e))
      simp only [digitSeq, hi, hin, dite_eq_left, u]
      omega
    · have hh : ¬ 1 ≤ digitSeq f i := fun h' => hi (Nat.lt_succ_of_le (hF i h'))
      rw [digitSeq_of_le _ (by omega)]
      omega
  have h₂ : digitSeq w = digitSeq g := by
    funext i
    by_cases hi : i < n - k + 1
    · simp [w, digitSeq, hi, show i < n + 1 by omega]
    · have hh : ¬ 1 ≤ digitSeq g i := fun h' => hi (Nat.lt_succ_of_le (hG i h'))
      rw [digitSeq_of_le _ (by omega)]
      omega
  refine ⟨hv, ⟨j, f j, u, w⟩, ?_⟩
  change maxMinMul (fun i => if i = j.val then (f j).val else digitSeq u i) (digitSeq w) = _
  rw [h₁, h₂, hfg]

private lemma long_bound {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) (v : ℝ) :
    ((⋃ k, longProducts b n v k).ncard : ℝ) ≤
      (4 * (b : ℝ) ^ 2) * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-v)) := by
  have hb0 : 0 < b := by omega
  let M := ((n : ℝ) + 1) * (b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)
  have hM (k : Fin (n + 1)) : ((longProducts b n v k).ncard : ℝ) ≤ M := by
    by_cases hv : v ≤ k.val
    · have hi : Function.Injective (digitSeq (n := n + 1) (b := b)) := by
        intro f g e
        funext i
        exact Fin.ext (by simpa only [digitSeq, dite_eq_left i.isLt] using congrFun e i.val)
      have hs : digitSeq '' longProducts b n v k ⊆
          Set.range (decode (b := b) (n := n) (k := k.val)) := by
        rintro _ ⟨h, hh, rfl⟩
        exact hh.2
      have hr := Set.ncard_image_le (s := (Set.univ : Set (LongCode b n k.val))) (f := decode)
      rw [Set.image_univ, Set.ncard_univ] at hr
      have hc := (Set.ncard_le_ncard hs (Set.finite_range _)).trans hr
      rw [Set.ncard_image_of_injective _ hi] at hc
      simp only [LongCode, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] at hc
      have ha : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self b 2
      refine (Nat.cast_le.mpr hc).trans ?_
      push_cast
      calc
        _ ≤ ((n : ℝ) + 1) * (b * (((b : ℝ) / 2) ^ (k.val + 1) *
              (b : ℝ) ^ (n - k.val + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)
        _ = ((n : ℝ) + 1) * (b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow,
            show n + 3 = k.val + 1 + (n - k.val + 1) + 1 by omega, pow_succ, pow_add,
            div_eq_mul_inv]
          ring
        _ ≤ M := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
    · have he : longProducts b n v k = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hv h.1
      rw [he, Set.ncard_empty, Nat.cast_zero]
      dsimp [M]
      positivity
  have hc : ((⋃ k, longProducts b n v k).ncard : ℝ) ≤
      ∑ k, ((longProducts b n v k).ncard : ℝ) := by
    exact_mod_cast Set.ncard_iUnion_le_of_fintype (longProducts b n v)
  refine (hc.trans (Finset.sum_le_sum fun i _ => hM i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ = ((n : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)) := by dsimp [M]; ring
    _ ≤ (2 * (n : ℝ)) ^ 2 * ((b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by rw [show n + 3 = n + 1 + 2 by omega, pow_add]; ring

private lemma product_comm (f g : ℕ → ℕ) : maxMinMul f g = maxMinMul g f := by
  have h (a b : ℕ → ℕ) (t : ℕ) : maxMinMul a b t ≤ maxMinMul b a t := by
    apply Finset.sup_le
    rintro ⟨i, j⟩ hij
    change min (a i) (b j) ≤ _
    rw [min_comm]
    apply Finset.le_sup (f := fun p : ℕ × ℕ => min (b p.1) (a p.2)) (b := (j, i))
    rw [Finset.mem_antidiagonal, add_comm]
    exact Finset.mem_antidiagonal.mp hij
  exact funext fun t => le_antisymm (h f g t) (h g f t)

private lemma cover {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (d v : ℝ) :
    lunarDecomposableSet b n ⊆ lunarHoeffdingExtremalSet b n d ∪
      (lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d) ∪
      shortProducts b n v d ∪ ⋃ k, longProducts b n v k := by
  rintro h ⟨f, g, hf, hg, hfg⟩
  by_cases hH : h ∈ lunarHoeffdingExtremalSet b n d
  · exact Or.inl (Or.inl (Or.inl hH))
  by_cases hL : h ∈ lunarLevelDecomposableSet b n
  · exact Or.inl (Or.inl (Or.inr ⟨hL, hH⟩))
  obtain ⟨u, w, hu, hw, he, hlow⟩ : ∃ u w : Fin (n + 1) → Fin b,
      2 ≤ lunarLevelCount 1 u ∧ 2 ≤ lunarLevelCount 1 w ∧
      maxMinMul (digitSeq u) (digitSeq w) = digitSeq h ∧ lunarLevelCount (b / 2) u ≤ 1 := by
    by_cases h' : 2 ≤ lunarLevelCount (b / 2) f
    · have h'' : ¬ 2 ≤ lunarLevelCount (b / 2) g := fun H => hL ⟨f, g, h', H, hfg⟩
      exact ⟨g, f, hg, hf, (product_comm _ _).trans hfg, by omega⟩
    · exact ⟨f, g, hf, hg, hfg, by omega⟩
  -- k is the position of the last positive digit of u.
  let S := Finset.univ.filter fun i : Fin (n + 1) => 1 ≤ (u i : ℕ)
  have hne : S.Nonempty := Finset.card_pos.mp (by change 0 < lunarLevelCount 1 u; omega)
  let k := S.max' hne
  have hu' (i : Fin (n + 1)) (hi : 1 ≤ (u i : ℕ)) : i ≤ k :=
    S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  by_cases hm : ((k : ℕ) : ℝ) ≤ v
  · refine Or.inl (Or.inr ⟨⟨⟨f, g, hf, hg, hfg⟩, hH⟩, u, w, hu, hw, fun i hi => ?_, he⟩)
    by_contra hi0
    have hik : ((i : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
      exact_mod_cast (show (i : ℕ) ≤ k from hu' i (by omega))
    linarith
  have hF (t : ℕ) (ht : 1 ≤ digitSeq u t) : t ≤ k := by
    by_cases htn : t < n + 1
    · exact hu' ⟨t, htn⟩ (by simpa only [digitSeq, dite_eq_left htn] using ht)
    · rw [digitSeq_of_le u (by omega)] at ht
      omega
  have hk1 : 1 ≤ digitSeq u k := by
    simpa only [digitSeq, dite_eq_left k.isLt] using (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hG (t : ℕ) (ht : 1 ≤ digitSeq w t) : t ≤ n - k := by
    have hkt : 1 ≤ digitSeq h (k + t) := by
      rw [← he, maxMinMul]
      exact (le_min hk1 ht).trans
        (Finset.le_sup (f := fun p : ℕ × ℕ => min (digitSeq u p.1) (digitSeq w p.2))
          (b := ((k : ℕ), t)) (Finset.mem_antidiagonal.mpr rfl))
    have := k.isLt
    by_contra hgt
    rw [digitSeq_of_le h (by omega)] at hkt
    omega
  exact Or.inr (Set.mem_iUnion.mpr ⟨k, long_mem hb (Nat.le_of_lt_succ k.isLt)
    (le_of_lt (lt_of_not_ge hm)) hlow he hF hG⟩)

private lemma union_bound {α : Type} [Finite α] {S T : Set α} {x y : ℝ}
    (hs : (S.ncard : ℝ) ≤ x) (ht : (T.ncard : ℝ) ≤ y) :
    ((S ∪ T).ncard : ℝ) ≤ x + y := by
  exact le_trans (by exact_mod_cast Set.ncard_union_le S T) (add_le_add hs ht)

private lemma adjust_level (n : ℕ) (d : ℝ) :
    (2 : ℝ) ^ (d / 2 - n / 3) ≤ 2 * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) := by
  conv_rhs => lhs; rw [← Real.rpow_one 2]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Helpers

/-- **Upper bound on the number of decomposable lunar numbers.** Fix an integer $b \ge 2$. There
is a constant $C > 0$ such that for every integer $n \ge 2$ and all reals $d > 0$ and $v > 0$, the
set $\Sigma_b^n$ of decomposable lunar numbers of base $b$ and degree at most $n$ satisfies
$$|\Sigma_b^n| \le C b^{n+1} \Big(n^2 e^{-d^2/(4(n+2))} + n^{2d+4} 2^{d/2-(n+1)/3} +
v n^{2d+2} 2^v b^{d/2-n/b} + n^2 2^{-v}\Big).$$

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Proposition 21 (`jis-2025-25.2.7-prop-21`). -/
public theorem lunarDecomposableSet_ncard_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
      ((lunarDecomposableSet b n).ncard : ℝ) ≤ C * (b : ℝ) ^ (n + 1) *
        ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) +
          (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) +
          v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (b : ℝ) ^ (d / 2 - n / b) +
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (-v))
    := by
  obtain ⟨A, hA, hH⟩ := lunarHoeffdingExtremalSet_ncard_le hb
  obtain ⟨K, hK, hS⟩ := short_bound hb
  let C := A + 2 + K + 4 * (b : ℝ) ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n hn d v hd hv
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hC : A ≤ C ∧ 2 ≤ C ∧ K ≤ C ∧ 4 * (b : ℝ) ^ 2 ≤ C := by
    dsimp [C]
    exact ⟨by linarith [sq_nonneg (b : ℝ)], by linarith [sq_nonneg (b : ℝ)],
      by linarith [sq_nonneg (b : ℝ)], by linarith⟩
  have h₁ : ((lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      C * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2)))) := by
    refine (hH n (by omega) d hd).trans ?_
    rw [show A * (n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) * (b : ℝ) ^ n =
      A * (b : ℝ) ^ n * ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2)))) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC.1
      (pow_le_pow_right₀ hb' (Nat.le_succ n)) (by positivity) (hA.le.trans hC.1)) (by positivity)
  have h₂ : ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      C * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ (2 * d + 4) *
        (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) := by
    refine (lunarLevelDecomposableSet_diff_ncard_le hb n hd).trans ?_
    calc
      _ ≤ (n : ℝ) ^ (2 * d + 4) * (2 * (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) *
          (b : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (adjust_level n d) (by positivity)) (by positivity)
      _ = 2 * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ (2 * d + 4) *
          (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC.2.1 (by positivity)) (by positivity)
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (cover hb n d v))).trans ?_
  rw [mul_add, mul_add (C * _) (_ + _), mul_add (C * _) (_ * _)]
  refine union_bound (union_bound (union_bound h₁ h₂) ?_) ?_
  · exact (hS n hn d v hd hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC.2.2.1 (by positivity)) (by positivity))
  · exact (long_bound hb hn v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC.2.2.2 (by positivity)) (by positivity))

end

end MetaMathlibExt
