/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.PlotkinBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin

/-!
# The asymptotic Plotkin bound

Partition a code of length `m + k` by its last `k` symbols. Keeping only the first `m`
symbols preserves distances within each part. Choosing `m` just below the Plotkin
threshold gives a finite logarithmic bound and an eventual rate bound, even at relative
distance `1 - 1/q`.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*
  (draft of 26 August 2025, §4.4, pp. 81–82)][guruswami2025coding].
-/

public section

namespace MathlibExt.Combinatorics.Coding.PlotkinBound

open Finset Filter Real

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem card_le_of_shortening {m k d : ℕ} (C : Finset (Fin (m + k) → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hm : (Fintype.card α - 1) * m < Fintype.card α * d) :
    C.card ≤ Fintype.card α * d * Fintype.card α ^ k := by
  let keep (x : Fin (m + k) → α) : Fin m → α := x ∘ Fin.castAdd k
  let drop (x : Fin (m + k) → α) : Fin k → α := x ∘ Fin.natAdd m
  suffices h : C.card ≤ Fintype.card α * d * (univ : Finset (Fin k → α)).card by
    simpa [Fintype.card_fun] using h
  refine card_le_mul_card_image_of_maps_to (f := drop) (fun _ _ ↦ mem_univ _) _ ?_
  intro z _
  let S := C.filter fun x ↦ drop x = z
  have hdist (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      hammingDist x y = hammingDist (keep x) (keep y) := by
    have he : drop x = drop y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    simp only [hammingDist, card_filter]
    apply Fin.sum_trunc
    intro j
    exact ite_eq_right (not_not.mpr (congrFun he j))
  have hinj : Set.InjOn keep S := by
    intro x hx y hy he
    apply eq_of_hammingDist_eq_zero
    rw [hdist x hx y hy, he, hammingDist_self]
  have hsep : ∀ a ∈ S.image keep, ∀ b ∈ S.image keep, a ≠ b → d ≤ hammingDist a b := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [← hdist x hx y hy]
    exact hC x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (ne_of_apply_ne keep hab)
  rw [← card_image_iff.mpr hinj]
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hm)).trans (card_mul_le _ hsep hm)

-- A real target length `t` lets us use the same rounding argument for both bounds.
private theorem logb_card_le_of_shortening {n d : ℕ} (C : Finset (Fin n → α))
    (hq : 2 ≤ Fintype.card α) (hd : 0 < d)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ n)
    (htd : t ≤ Fintype.card α * (d : ℝ) / (Fintype.card α - 1 : ℝ)) :
    logb (Fintype.card α) C.card ≤ n - t + 2 + logb (Fintype.card α) d := by
  set q := Fintype.card α
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let m := ⌈t⌉₊ - 1
  have hmn : m ≤ n := (Nat.sub_le _ _).trans (Nat.ceil_le.mpr htn)
  have hlower : t ≤ (m : ℝ) + 1 := by
    apply (Nat.le_ceil t).trans
    exact_mod_cast (show ⌈t⌉₊ ≤ m + 1 by unfold m; omega)
  have hm : (q - 1) * m < q * d := by
    rcases ht.eq_or_lt with ht | ht
    · simp [m, ← ht, Nat.mul_pos (show 0 < q by omega) hd]
    have hmt : (m : ℝ) < t := Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr ht) one_pos)
    have h := (lt_div_iff₀ (sub_pos.mpr hq')).mp (hmt.trans_le htd)
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ q by omega)] at h
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [h0, Nat.cast_zero, logb_zero]
    linarith [logb_nonneg hq' hd']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hcard : (C.card : ℝ) ≤ q * (d : ℝ) * (q : ℝ) ^ k := by
    exact_mod_cast card_le_of_shortening C hC hm
  have h := logb_le_logb_of_le hq' (by exact_mod_cast hpos) hcard
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_self_eq_one hq'] at h
  rw [Nat.cast_add]
  linarith

/-- **Finite logarithmic Plotkin bound.** Let $C$ be any code of length $n$ over an alphabet
of size $q \ge 2$. Suppose its distinct words have Hamming distance at least the positive
integer $d$, with $qd \le (q-1)n$. Then

$$\log_q |C| \le n - \frac{qd}{q-1} + 2 + \log_q d.$$

For the empty code the logarithm of zero is taken to be zero.

Source: [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*
(draft of 26 August 2025, Theorem 4.4.1(2) and proof of Corollary 4.4.2, (4.7),
pp. 81–82)][guruswami2025coding]. The explicit additive term is derived here. -/
theorem logb_card_le_plotkin {n d : ℕ} (C : Finset (Fin n → α))
    (hq : 2 ≤ Fintype.card α) (hd : 0 < d)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hdn : Fintype.card α * d ≤ (Fintype.card α - 1) * n) :
    let q : ℝ := Fintype.card α
    logb q C.card ≤ n - q * d / (q - 1) + 2 + logb q d := by
  have hq' : (1 : ℝ) < Fintype.card α := by exact_mod_cast hq
  refine logb_card_le_of_shortening C hq hd hC (by positivity) ?_ le_rfl
  rw [div_le_iff₀ (sub_pos.mpr hq'), mul_comm (n : ℝ), ← Nat.cast_one,
    ← Nat.cast_sub (show 1 ≤ Fintype.card α by omega)]
  exact_mod_cast hdn

/-- **Asymptotic Plotkin bound.** Over a fixed alphabet of size $q \ge 2$, let $C_s$ be codes
of lengths $n_s$ tending to infinity. For $0 \le \delta \le 1 - 1/q$, suppose distinct words
in $C_s$ differ in at least $\delta n_s$ positions. For every $\varepsilon > 0$, eventually

$$\log_q |C_s| \le \left(1 - \frac{q}{q-1} \delta + \varepsilon\right)n_s.$$

No convergence of the rates is assumed, and the logarithm of zero is taken to be zero.

Source: [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*
(draft of 26 August 2025, Corollary 4.4.2 and its proof, pp. 81–82)][guruswami2025coding].
The eventual inequality for a uniform relative distance lower bound is derived here. -/
theorem asymptotic_plotkin_bound {n : ℕ → ℕ} (C : ∀ s, Finset (Fin (n s) → α))
    (hq : 2 ≤ Fintype.card α) (hn : Tendsto n atTop atTop)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδq : δ ≤ 1 - 1 / (Fintype.card α : ℝ))
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * n s ≤ hammingDist x y) :
    let q : ℝ := Fintype.card α
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, logb q (C s).card ≤ (1 - q / (q - 1) * δ + ε) * n s := by
  intro q ε hε
  have hq' : 1 < q := by unfold q; exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq'
  have hsub := sub_pos.mpr hq'
  have hδ1 : δ ≤ 1 := hδq.trans (sub_le_self _ (div_nonneg zero_le_one hq0.le))
  have hratio : q / (q - 1) * δ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsub, one_mul]
    have h := mul_le_mul_of_nonneg_left hδq hq0.le
    change q * δ ≤ q * (1 - 1 / q) at h
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hq0.ne'] at h
  have hlen : Tendsto (fun s ↦ (n s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have herr := ((Asymptotics.isLittleO_const_id_atTop (2 : ℝ)).add
    (isLittleO_logb_id_atTop (b := q))).def hε
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hlen.eventually herr] with s hs he
  have hns : (0 : ℝ) ≤ n s := by positivity
  have herror : 2 + logb q (n s) ≤ ε * n s := by
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hns] at he
    exact (le_abs_self _).trans he
  -- Round the distance up, using separation of distinct words when δ = 0. Even if this
  -- puts `d` above the finite bound's cutoff, the unrounded target `t` still fits in `n s`.
  let d := max 1 ⌈δ * n s⌉₊
  have hd : 0 < d := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdn : d ≤ n s := max_le hs (Nat.ceil_le.mpr (mul_le_of_le_one_left hns hδ1))
  have hsep : ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → d ≤ hammingDist x y := by
    intro x hx y hy hne
    exact max_le (hammingDist_pos.mpr hne) (Nat.ceil_le.mpr (hC s x hx y hy hne))
  let t := q / (q - 1) * δ * n s
  have htn : t ≤ n s := mul_le_of_le_one_left hns hratio
  have htd : t ≤ q * d / (q - 1) := by
    have hd' : δ * n s ≤ (d : ℝ) := Nat.ceil_le.mp (le_max_right _ _)
    unfold t
    rw [mul_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hq0.le) hsub.le
  have h := logb_card_le_of_shortening (C s) hq hd hsep (by unfold t; positivity) htn htd
  have hlog := logb_le_logb_of_le hq' (by exact_mod_cast hd : (0 : ℝ) < d)
    (by exact_mod_cast hdn : (d : ℝ) ≤ n s)
  change logb q (C s).card ≤ n s - t + 2 + logb q d at h
  unfold t at h
  linarith

end MathlibExt.Combinatorics.Coding.PlotkinBound
