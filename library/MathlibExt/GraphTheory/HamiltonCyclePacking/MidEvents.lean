/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogEvents
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidNumbers

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The structure of a random graph of polylogarithmic degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/- The generating function of the sizes of all sets. -/
private theorem sum_inv_pow_card_le {n : ℕ} (hn : 1 ≤ n) (I : Finset (Finset (Fin n))) :
    ∑ U ∈ I, (1 / (n : ℝ)) ^ #U ≤ 3 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ∑ U ∈ I, (1 / (n : ℝ)) ^ #U ≤ ∑ U : Finset (Fin n), (1 / (n : ℝ)) ^ #U :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h3 := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun U => U.Nonempty)
    fun U => (1 / (n : ℝ)) ^ #U
  have h4 : ∑ U ∈ (univ : Finset (Finset (Fin n))) with ¬ U.Nonempty, (1 / (n : ℝ)) ^ #U = 1 := by
    have : ({U ∈ (univ : Finset (Finset (Fin n))) | ¬ U.Nonempty}) = {∅} := by
      ext U; simp
    rw [this, sum_singleton, card_empty, pow_zero]
  have h5 := sum_pow_card_le (n := n) (y := 1 / n) (by positivity) (le_of_eq (by field_simp))
  have h6 : (n : ℝ) * (1 / n) = 1 := by field_simp
  rw [h6] at h5
  linarith

open Classical in
/- Very small sets span at most as many pairs as vertices, for any density. -/
private theorem pr_not_cyc_general_le {n L : ℕ} {p D : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hn : 1 ≤ n)
    (hD1 : 1 ≤ D) (hDn : D ≤ n) (hp : p * n * L ^ 2 ≤ D) :
    pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ L →
      #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ #U) ≤ 9 * D ^ (L + 1) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < D := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (n / D) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.log_nonneg ((one_le_div hD0).mpr hDn)
  have het : Real.exp t = n / D := by rw [ht, Real.exp_log (by positivity)]
  obtain ⟨c, hc⟩ : ∃ c, c = 3 * D ^ (L + 1) / n := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  let I : Finset (Finset (Fin n)) := {U | #U ≤ L}
  have hone : ∀ U ∈ I, pr (completeBoard n) p (fun S => (#U : ℝ) + 1 ≤ #(S ∩ pairsIn U)) ≤
      c * (1 / n) ^ #U := by
    intro U hU
    have h2 : #U ≤ L := (mem_filter.mp hU).2
    have h3 : (#U : ℝ) ≤ L := by exact_mod_cast h2
    refine (pr_card_ge_le (t := t) h0 h1 ht0).trans ?_
    have h4 : (#(pairsIn U) : ℝ) ≤ L ^ 2 := by
      have : (#(pairsIn U) : ℝ) ≤ #U * #U := by exact_mod_cast card_pairsIn_le U
      refine this.trans ?_
      rw [pow_two]; gcongr
    have h6 : p * #(pairsIn U) * Real.exp t ≤ 1 := by
      rw [het, mul_div_assoc', div_le_one hD0]
      calc p * #(pairsIn U) * n ≤ p * L ^ 2 * n := by gcongr
        _ = p * n * L ^ 2 := by ring
        _ ≤ D := hp
    have h7 : Real.exp (-(t * ((#U : ℝ) + 1))) = (D / n) ^ (#U + 1) := by
      rw [show -(t * ((#U : ℝ) + 1)) = ((#U + 1 : ℕ) : ℝ) * (-t) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, het, inv_div]
    calc Real.exp (p * #(pairsIn U) * Real.exp t - t * (#U + 1)) ≤
          Real.exp (1 + -(t * (#U + 1))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (D ^ (#U + 1) * (1 / n) ^ (#U + 1)) := by
          rw [Real.exp_add, h7, div_eq_mul_one_div D, mul_pow]
      _ ≤ 3 * (D ^ (L + 1) * (1 / n) ^ (#U + 1)) := by
          gcongr
          · have := Real.exp_one_lt_d9; linarith
      _ = c * (1 / n) ^ #U := by rw [hc, pow_succ (1 / (n : ℝ))]; ring
  refine (pr_mono h0 h1 fun S hS hno => ?_).trans ((pr_exists_le I _ h0 h1).trans
    ((sum_le_sum hone).trans ?_))
  · push Not at hno
    obtain ⟨U, h2, h3⟩ := hno
    refine ⟨U, mem_filter.mpr ⟨mem_univ _, h2⟩, ?_⟩
    rw [inter_pairsIn hS]
    exact_mod_cast h3
  · rw [← mul_sum]
    calc c * ∑ U ∈ I, (1 / (n : ℝ)) ^ #U ≤ c * 3 := by
          gcongr; exact sum_inv_pow_card_le hn I
      _ = _ := by rw [hc]; ring

open Classical in
/-- The likely structure of a random graph whose mean degree lies between the logarithm and one
of its powers. -/
structure MidEvent (n : ℕ) (G : Finset (Sym2 (Fin n))) (T t₀ N₂ q : ℕ) (Δ d s : ℝ) : Prop where
  nice : NiceGraph n G (lowSet G T) q Δ
  low : ∃ v, #{u | s(v, u) ∈ G} ≤ t₀
  card : #(lowSet G T) ≤ N₂
  dev : ∀ v, |(#{u | s(v, u) ∈ G} : ℝ) - d| ≤ s

/-- The numerical facts for large `l = log n`. -/
structure MidLarge (l η δ γ₀ c : ℝ) (L : ℕ) : Prop where
  big : 1000 ≤ l
  a1 : 200 / η * l ^ 280 ≤ Real.exp (3 / 4 * l)
  a2 : 4 / η * l ^ 0 ≤ Real.exp (1 / 20 * l)
  a3 : 9 * ((L : ℝ) ^ 2 + 1) ^ (L + 1) / η * l ^ (70 * (L + 1)) ≤ Real.exp (1 * l)
  a4 : 8 / η * l ^ 70 ≤ Real.exp (1 * l)
  a5 : ((L : ℝ) ^ 2 + 1) * l ^ 70 ≤ Real.exp (1 * l)
  a6 : 100 * l ^ 70 ≤ Real.exp (1 * l)
  b1 : 140 / c * l ^ 71 ≤ Real.exp (4 / 5 * l)
  b2 : 142 / c * Real.log l ≤ √l
  b3 : 256 / δ ^ 2 * l ^ 0 ≤ Real.exp (4 / 5 * l)
  b4 : 100 * l ^ 0 ≤ Real.exp (4 / 5 * l)
  b5 : 10 ^ 6 / δ * l ^ 0 ≤ Real.exp (1 * l)
  b6 : 4 / γ₀ * l ^ 0 ≤ Real.exp (1 * l)

/-- For any fixed parameters the `MidLarge` inequalities hold for all sufficiently large `l`. -/
theorem eventually_midLarge (η δ γ₀ c : ℝ) (L : ℕ) :
    ∀ᶠ l : ℝ in Filter.atTop, MidLarge l η δ γ₀ c L := by
  filter_upwards [Filter.eventually_ge_atTop 1000, eventually_pow_le_exp (200 / η) 280
      (show (0 : ℝ) < 3 / 4 by norm_num), eventually_pow_le_exp (4 / η) 0
      (show (0 : ℝ) < 1 / 20 by norm_num),
      eventually_pow_le_exp (9 * ((L : ℝ) ^ 2 + 1) ^ (L + 1) / η) (70 * (L + 1))
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp (8 / η) 70
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp ((L : ℝ) ^ 2 + 1) 70
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp 100 70
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp (140 / c) 71
      (show (0 : ℝ) < 4 / 5 by norm_num), eventually_loglog (142 / c) 1,
      eventually_pow_le_exp (256 / δ ^ 2) 0 (show (0 : ℝ) < 4 / 5 by norm_num),
      eventually_pow_le_exp 100 0 (show (0 : ℝ) < 4 / 5 by norm_num),
      eventually_pow_le_exp (10 ^ 6 / δ) 0 (show (0 : ℝ) < 1 by norm_num),
      eventually_pow_le_exp (4 / γ₀) 0 (show (0 : ℝ) < 1 by norm_num)]
    with l h1 h2 h3 h4 h5 h6 h6' h7 h8 h9 h10 h11 h12
  rw [pow_one] at h8
  exact ⟨h1, h2, h3, h4, h5, h6, h6', h7, h8, h9, h10, h11, h12⟩

/-- The `MidLarge` bounds with the prescribed positive tolerance and exponent give
`4 exp (-x l) ≤ η`. -/
theorem MidLarge.small {l η δ γ₀ c : ℝ} {L : ℕ} (h : MidLarge l η δ γ₀ c L) (hη : 0 < η) {x : ℝ}
    (hx : 1 / 20 ≤ x) : 4 * Real.exp (-(x * l)) ≤ η := by
  have hl := h.big
  have ha2 := h.a2
  rw [pow_zero, mul_one, div_le_iff₀ hη] at ha2
  have h1 : Real.exp (1 / 20 * l) * Real.exp (-(x * l)) ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 < Real.exp (-(x * l)) := Real.exp_pos _
  calc 4 * Real.exp (-(x * l)) ≤ Real.exp (1 / 20 * l) * η * Real.exp (-(x * l)) := by gcongr
    _ = Real.exp (1 / 20 * l) * Real.exp (-(x * l)) * η := by ring
    _ ≤ 1 * η := by gcongr
    _ = η := one_mul _

open Classical in
/-- Under the middle-range size, density and quantile bounds, the probability of failure of
`MidEvent` is at most `6η`. -/
theorem pr_not_midEvent_le {n T t₀ N₂ q : ℕ} {l p η δ γ₀ c : ℝ}
    (hn : 100 ≤ n) (hln : l = Real.log n)
    (hη : 0 < η) (hl : MidLarge l η δ γ₀ c (6 * q)) (hp0 : 0 < p) (hp16 : 16 * l ≤ p * n)
    (hpn : p * n ≤ l ^ 70) (hT : binC (n - 2) p T ≤ Real.exp (-(7 / 8 * l)))
    (ht₀ : Real.exp (-(15 / 16 * l)) ≤ binC (n - 2) p t₀) (hN₂ : Real.exp (l / 5) ≤ (N₂ : ℝ) + 1) :
    pr (completeBoard n) p (fun G => ¬ MidEvent n G T t₀ N₂ q (l ^ 80) (p * n)
      (8 * √(p * n * l) + 2)) ≤ 6 * η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnl : (n : ℝ) = Real.exp l := by rw [hln, Real.exp_log hn0]
  have hl0 : 0 < l := by linarith [hl.big]
  have hl1 : 1 ≤ l := by linarith [hl.big]
  have h8p : 8 * p ≤ η := by
    have h1 := hl.a4
    rw [one_mul, ← hnl, div_mul_eq_mul_div, div_le_iff₀ hη] at h1
    have h3 : 8 * p * n ≤ η * n := by linarith
    exact le_of_mul_le_mul_right h3 hn0
  have hp1 : p ≤ 1 / 100 := by
    have h1 := hl.a6
    rw [one_mul, ← hnl] at h1
    have h5 : p * n ≤ 1 / 100 * n := by linarith
    exact le_of_mul_le_mul_right h5 hn0
  have hp1' : p ≤ 1 := by linarith
  have hsq : √(p * n * l) ≤ p * n := by
    rw [Real.sqrt_le_left (by positivity)]
    calc p * n * l ≤ p * n * (p * n) := by gcongr; linarith
      _ = _ := by ring
  have h70 : 1 ≤ l ^ 70 := one_le_pow₀ hl1
  -- the five parts
  have P₁ := (pr_not_scattered_le hp0.le (by linarith) (by omega) (t := T)
    (Q := 8 * Real.exp (-(7 / 8 * l))) (by linarith)).trans
      (scattered_small hη hl0.le hnl hp0.le h70
      hpn (by refine le_trans (le_of_eq ?_) hl.a1; ring))
  have P₂ : pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ 6 * q →
      #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ #U) ≤ η := by
    have hL : (0 : ℝ) ≤ ((6 * q : ℕ) : ℝ) ^ 2 := by positivity
    refine (pr_not_cyc_general_le (L := 6 * q) (D := (((6 * q : ℕ) : ℝ) ^ 2 + 1) * l ^ 70)
      hp0.le hp1'
      (by omega) ?_ ?_ ?_).trans ?_
    · nlinarith
    · have h1 := hl.a5
      rwa [one_mul, ← hnl] at h1
    · calc p * n * ((6 * q : ℕ) : ℝ) ^ 2 ≤ l ^ 70 * (((6 * q : ℕ) : ℝ) ^ 2 + 1) := by
            gcongr; linarith
        _ = _ := by ring
    · have h1 := hl.a3
      rw [one_mul, ← hnl, div_mul_eq_mul_div, div_le_iff₀ hη] at h1
      rw [div_le_iff₀ hn0]
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (mul_comm _ _)))
      rw [mul_pow, ← pow_mul]; ring
  have P₃ : pr (completeBoard n) p (fun S => ∃ v, 8 * √(p * n * l) + 2 ≤
      |(#{y | s(v, y) ∈ S} : ℝ) - p * n|) ≤ η := by
    have h1 := pr_degree_general (n := n) (p := p) (q := p) hn hp0.le hp1' (.inl rfl)
      (by rw [← hln]; exact hp16)
    rw [← hln] at h1
    refine h1.trans ?_
    have h2 := hl.small hη (x := 1) (by norm_num)
    have h3 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by rw [hnl]; exact Real.one_le_exp hl0.le) (by norm_num)
    have h4 : 1 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 1 := one_div_le_one_div_of_le (by positivity) h3
    refine h4.trans ?_
    rw [pow_one, hnl, one_div, ← Real.exp_neg]
    rw [one_mul] at h2
    linarith [Real.exp_pos (-l)]
  have P₄ : pr (completeBoard n) p (fun S => ∀ v, t₀ < #{u | s(v, u) ∈ S}) ≤ 2 * η := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := pr_no_small_le (n := m) (t := t₀) (ω := Real.exp (1 / 16 * l)) (by omega) hp0.le
      (by linarith) (Real.exp_pos _) (by
        have h2 : m + 1 - 2 = m - 1 := by omega
        rw [h2] at ht₀
        have h3 : ((m : ℝ) + 1) = Real.exp l := by rw [← hnl]; push_cast; ring
        rw [h3]
        calc Real.exp (1 / 16 * l) = Real.exp l * Real.exp (-(15 / 16 * l)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ _ := by gcongr)
    refine h1.trans ?_
    have h2 := hl.small hη (x := 1 / 16) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv] at h2
    linarith
  have P₅ : pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) ≤ η := by
    have h1 := pr_card_lowSet_le (n := n) (t := T) (N := N₂) hp0.le (by linarith) (by omega)
    have h2 : (n : ℝ) * binC (n - 2) p T ≤ Real.exp (l / 8) := by
      rw [hnl]
      calc Real.exp l * binC (n - 2) p T ≤ Real.exp l * Real.exp (-(7 / 8 * l)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h3 : 0 ≤ pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) := pr_nonneg hp0.le hp1'
    have h4 : pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) * Real.exp (l / 5) ≤
        Real.exp (l / 8) := le_trans (by gcongr) (h1.trans h2)
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h4
    have h5 := hl.small hη (x := 3 / 40) (by norm_num)
    have h6 : l / 8 - l / 5 = -(3 / 40 * l) := by ring
    rw [h6] at h4
    linarith [Real.exp_pos (-(3 / 40 * l))]
  have hor : ∀ {A B : Finset (Sym2 (Fin n)) → Prop} {a b : ℝ}, pr (completeBoard n) p A ≤ a →
      pr (completeBoard n) p B ≤ b → pr (completeBoard n) p (fun S => A S ∨ B S) ≤ a + b :=
    fun h1 h2 => (pr_or_le hp0.le hp1').trans (add_le_add h1 h2)
  refine (pr_mono hp0.le hp1' fun S hS hno => ?_).trans ((hor P₁ (hor P₂ (hor P₃ (hor P₄
    P₅)))).trans (le_of_eq (by ring)))
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hall
  rw [not_not] at g₁ g₂ g₅
  push Not at g₃ g₄
  refine hno ⟨⟨fun e he => not_isDiag_of_mem_completeBoard (hS he), g₁.1, g₁.2.1, g₁.2.2, g₂,
    fun v => ?_⟩, g₄, g₅, fun v => (g₃ v).le⟩
  have h1 := (abs_le.mp (g₃ v).le).2
  have h2 : 9 * l ^ 70 + 2 ≤ l ^ 80 := by
    have h3 : 11 * l ^ 70 ≤ l ^ 71 := by
      calc 11 * l ^ 70 ≤ l * l ^ 70 := by gcongr; linarith [hl.big]
        _ = _ := by ring
    have h4 : l ^ 71 ≤ l ^ 80 := pow_le_pow_right₀ hl1 (by norm_num)
    linarith
  linarith

open Classical in
/-- Under the stated order, density and threshold bounds, the probability that a second-round
degree exceeds `N₃` is at most `η`. -/
theorem pr_mid_second_degree_le {n N₃ : ℕ} {S₁ : Finset (Sym2 (Fin n))} {l η ρ : ℝ}
    (hn : (n : ℝ) = Real.exp l) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h1 : 6 * l ≤ (N₃ : ℝ) + 1) (h2 : 6 * (ρ * n) ≤ (N₃ : ℝ) + 1)
    (ha2 : 4 * Real.exp (-(1 * l)) ≤ η) :
    pr (completeBoard n \ S₁) ρ (fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃) ≤ η := by
  rw [← pr_inter_eq (sdiff_subset : completeBoard n \ S₁ ⊆ completeBoard n) ρ
    fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃]
  refine (pr_mono hρ0 hρ1 fun S _ h => ?_).trans ((pr_large_degree_le (n := n) (t := 1)
    (D := (N₃ : ℝ) + 1) hρ0 hρ1 zero_le_one).trans ?_)
  · push Not at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    have h2 : #{u | s(v, u) ∈ S ∩ (completeBoard n \ S₁)} ≤ #{u | s(v, u) ∈ S} :=
      card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hu).2).1⟩
    exact_mod_cast hv.trans_le h2
  · rw [hn, ← Real.exp_add, ← hn]
    have h3 : l + (ρ * n * Real.exp 1 - 1 * ((N₃ : ℝ) + 1)) ≤ -(1 * l) := by
      have h4 : ρ * n * Real.exp 1 ≤ ((N₃ : ℝ) + 1) / 6 * 3 := by
        gcongr
        · linarith
        · have := Real.exp_one_lt_d9; linarith
      linarith
    have h5 := Real.exp_le_exp.mpr h3
    linarith [Real.exp_pos (-(1 * l))]

/- Lower bounds for the densities of the pieces. -/
private theorem mid_density_lo {l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ p₁ : ℝ} {m n i : ℕ}
    (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m)
    (hP1 : 49 / 50 * d ≤ p₁ * n) (hi : i ≤ m + 1) : 10 ^ 6 * l ≤ ε₁ ^ 2 * (p₁ / 2 ^ i * n) := by
  obtain ⟨p1, p2, p3, p4, hε1, hνY, hY1, hc₀Y, hm₀Y, hYd, hYd', hYγ, hεδ⟩ := mid_basic h F
  have hd0 : 0 < d := by linarith [F.Y0]
  have h1 : c₀ * Y / 4 ≤ p₁ / 2 ^ i * n := by
    calc c₀ * Y / 4 ≤ 49 / 50 * (c₀ * Y / 2) := by
          have : 0 < c₀ * Y := mul_pos p2 F.Y0
          linarith
      _ ≤ 49 / 50 * (d / 2 ^ (m + 1)) := mul_le_mul_of_nonneg_left F.g1 (by norm_num)
      _ = 49 / 50 * d / 2 ^ (m + 1) := by ring
      _ ≤ p₁ * n / 2 ^ (m + 1) := by gcongr
      _ ≤ p₁ * n / 2 ^ i := by
          have : 0 ≤ p₁ * n := by linarith
          gcongr; norm_num
      _ = _ := by ring
  have h2 := F.Yl
  have hl0 : 0 < l := by linarith [F.l0]
  calc 10 ^ 6 * l ≤ ε₁ ^ 2 * (c₀ * (10 ^ 7 / (ε₁ ^ 2 * c₀) * l) / 4) := by
        have e5 : ε₁ ^ 2 * (c₀ * (10 ^ 7 / (ε₁ ^ 2 * c₀) * l) / 4) = 10 ^ 7 / 4 * l := by field_simp
        rw [e5]; linarith
    _ ≤ ε₁ ^ 2 * (c₀ * Y / 4) := by gcongr
    _ ≤ _ := by gcongr

open Classical in
/-- Under the given middle-range scale and rounding bounds, the probability that the first graph
lacks a decreasing chain with the required corrector and reserve pieces satisfies the stated
estimate. -/
theorem pr_no_midChain_le {l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ p₁ : ℝ} {m n κ κ₀ : ℕ}
    (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m) (hn : 100 ≤ n)
    (hln : l = Real.log n) (hp0 : 0 < p₁) (hp1 : p₁ ≤ 1) (hP1 : 49 / 50 * d ≤ p₁ * n)
    (hκ : δ * n / 500 ≤ κ) (hκ₀ : γ₀ * n ≤ κ₀) (hκ4 : 4 ≤ κ) (hκ₀4 : 4 ≤ κ₀) :
    pr (completeBoard n) p₁ (fun G => ¬ ∃ U : ℕ → Finset (Sym2 (Fin n)), U 0 = G ∧
      (∀ i < m + 1, U (i + 1) ⊆ U i) ∧ IsCorrector n (U 0 \ U 1) (p₁ / 4) (2 * p₁) (48 * l) κ₀ ∧
      (∀ j < m, MidPiece n (U (j + 1) \ U (j + 1 + 1)) (p₁ / 2 ^ (j + 2)) ε₁ l κ) ∧
      MidPiece n (U (m + 1)) (p₁ / 2 ^ (m + 1)) ε₁ l κ) ≤ (50 * m + 70) / (n : ℝ) ^ 3 := by
  obtain ⟨q1, q2, q3, q4, hε1, hνY, hY1, hc₀Y, hm₀Y, hYd, hYd', hYγ, hεδ⟩ := mid_basic h F
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith [F.l0]
  have hY0 := F.Y0
  have hd0 : 0 < d := by linarith
  have hpiece : ∀ i ≤ m + 1, pr (completeBoard n) (p₁ / 2 ^ i)
      (fun D => ¬ MidPiece n D (p₁ / 2 ^ i) ε₁ l κ) ≤ 50 / (n : ℝ) ^ 3 := by
    intro i hi
    have h1 := mid_density_lo h F hP1 hi
    obtain ⟨z, hz⟩ : ∃ z, z = p₁ / 2 ^ i * n := ⟨_, rfl⟩
    rw [← hz] at h1
    have hz0 : 0 < z := by rw [hz]; positivity
    have h2 : ε₁ ^ 2 * z ≤ 1 * z := by
      gcongr; exact pow_le_one₀ q1.le (by linarith)
    have h3 : ε₁ ^ 2 * z ≤ ε₁ * z := by
      gcongr; exact pow_le_of_le_one q1.le (by linarith) (by norm_num)
    rw [hln]
    refine pr_not_midPiece_le hn (by positivity) ((div_le_self hp0.le (one_le_pow₀
      (by norm_num))).trans hp1) q1 (by linarith) hκ4 ?_ ?_ ?_ ?_
    · have e1 : δ = 10 ^ 5 * ε₁ := by rw [h.ε0]; field_simp
      have e2 : (δ * n / 500) ^ 2 ≤ (κ : ℝ) ^ 2 := by
        have := h.δ0
        gcongr
      have e3 : p₁ / 2 ^ i * (δ * n / 500) ^ 2 = 40000 * (ε₁ ^ 2 * z) * n := by
        rw [hz, e1]; ring
      have e4 : p₁ / 2 ^ i * (δ * n / 500) ^ 2 ≤ p₁ / 2 ^ i * (κ : ℝ) ^ 2 := by gcongr
      rw [e3] at e4
      refine le_trans ?_ e4
      have := F.l0
      gcongr; linarith
    · rw [← hln, ← hz]; linarith
    · rw [← hln, ← hz]; linarith
    · rw [← hz]; have := F.l0; linarith
  have hcor : pr (completeBoard n) (p₁ / 2)
      (fun D => ¬ IsCorrector n D (p₁ / 4) (2 * p₁) (48 * l) κ₀) ≤ 20 / (n : ℝ) ^ 3 := by
    have e1 : p₁ / 2 = 2 * (p₁ / 4) := by ring
    have e2 : 10 ^ 8 * l ≤ γ₀ ^ 2 * d := by
      have e3 : (10 ^ 4 * Y) ^ 2 ≤ (γ₀ * d) ^ 2 := by gcongr
      rw [mul_pow, F.Y2, mul_pow] at e3
      have e4 : d * (10 ^ 8 * l) ≤ d * (γ₀ ^ 2 * d) := by linarith
      exact le_of_mul_le_mul_left e4 hd0
    have e3 : γ₀ ≤ 1 := by rw [h.γ0]; have := h.m1; linarith
    have e4 : γ₀ ^ 2 * d ≤ 1 * d := by gcongr; exact pow_le_one₀ q4.le e3
    rw [e1]
    refine pr_not_corrector_le (by omega) (by positivity) (by linarith) hκ₀4 ?_ ?_ (by linarith)
      (by rw [hln])
    · have e5 : (γ₀ * n) ^ 2 ≤ (κ₀ : ℝ) ^ 2 := by gcongr
      have e6 : p₁ / 4 * (γ₀ * n) ^ 2 ≤ p₁ / 4 * (κ₀ : ℝ) ^ 2 := by gcongr
      refine le_trans ?_ e6
      have e7 : γ₀ ^ 2 * (49 / 50 * d) ≤ γ₀ ^ 2 * (p₁ * n) := by gcongr
      have e8 : p₁ / 4 * (γ₀ * n) ^ 2 = γ₀ ^ 2 * (p₁ * n) / 4 * n := by ring
      rw [e8]
      have := F.l0
      gcongr; linarith
    · rw [← hln]; linarith
  let Bad : ℕ → Finset (Sym2 (Fin n)) → Prop := fun i D =>
    if i = 0 then ¬ IsCorrector n D (p₁ / 4) (2 * p₁) (48 * l) κ₀
    else ¬ MidPiece n D (p₁ / 2 ^ (i + 1)) ε₁ l κ
  have h3 := pr_no_chain_le (completeBoard n) (fun D => ¬ MidPiece n D (p₁ / 2 ^ (m + 1)) ε₁ l κ)
    (m + 1) Bad p₁ hp0.le hp1
  refine le_trans (pr_mono hp0.le hp1 fun G _ hno => ?_) (h3.trans ?_)
  · rintro ⟨U, u1, u2, u3⟩
    refine hno ⟨U, u1, fun i hi => (u2 i hi).1, ?_, fun i hi => ?_, not_not.mp u3⟩
    · have := (u2 0 (by omega)).2
      simp only [Bad, ite_true, not_not, zero_add] at this
      exact this
    · have := (u2 (i + 1) (by omega)).2
      simp only [Bad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, not_not] at this
      exact this
  · rw [sum_range_succ']
    have e1 : pr (completeBoard n) (p₁ / 2 ^ (0 + 1)) (Bad 0) ≤ 20 / (n : ℝ) ^ 3 := by
      simp only [Bad, ite_true, zero_add, pow_one]
      exact hcor
    have e2 : ∑ i ∈ range m, pr (completeBoard n) (p₁ / 2 ^ (i + 1 + 1)) (Bad (i + 1)) ≤
        ∑ _i ∈ range m, 50 / (n : ℝ) ^ 3 := by
      refine sum_le_sum fun i hi => ?_
      have h4 := hpiece (i + 1 + 1) (by have := mem_range.mp hi; omega)
      simp only [Bad, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      exact h4
    have e3 := hpiece (m + 1) le_rfl
    rw [sum_const, card_range, nsmul_eq_mul] at e2
    calc _ ≤ m * (50 / (n : ℝ) ^ 3) + 20 / (n : ℝ) ^ 3 + 50 / (n : ℝ) ^ 3 := by gcongr
      _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
