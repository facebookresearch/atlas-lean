/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The packing theorem when the mean degree is of the order of the logarithm
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- Under the given size, probability and growth bounds, the sum of the four separation error terms
is bounded by the prescribed tolerance. -/
theorem scattered_small {N p l M η : ℝ} (hη : 0 < η) (hl : 0 ≤ l) (hN : N = Real.exp l) (hp : 0 ≤ p)
    (hM : 1 ≤ M) (hpN : p * N ≤ M) (h : 200 * M ^ 4 / η ≤ Real.exp (3 / 4 * l)) :
    N ^ 2 * (p * (8 * Real.exp (-(7 / 8 * l))) ^ 2) + (N ^ 3 * (p ^ 2 *
      (8 * Real.exp (-(7 / 8 * l))) ^ 2) + (N ^ 5 * (p ^ 4 * (8 * Real.exp (-(7 / 8 * l))) ^ 2) +
        N ^ 4 * (p ^ 4 * (8 * Real.exp (-(7 / 8 * l)))))) ≤ η := by
  have hN0 : 0 < N := by rw [hN]; exact Real.exp_pos l
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(3 / 4 * l)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(7 / 8 * l)) := ⟨_, rfl⟩
  have h1 : N * q ^ 2 = E := by
    rw [hN, hE, hq, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h2 : q ≤ E := by
    rw [hq, hE]; exact Real.exp_le_exp.mpr (by linarith)
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hpN0 : 0 ≤ p * N := by positivity
  have hM4 : ∀ j ≤ 4, (p * N) ^ j ≤ M ^ 4 := fun j hj =>
    (pow_le_pow_left₀ hpN0 hpN j).trans (pow_le_pow_right₀ hM hj)
  have e1 : N ^ 2 * (p * (8 * q) ^ 2) ≤ 64 * M ^ 4 * E := by
    calc N ^ 2 * (p * (8 * q) ^ 2) = 64 * (p * N) ^ 1 * (N * q ^ 2) := by ring
      _ ≤ 64 * M ^ 4 * E := by have := hM4 1 (by norm_num); rw [h1]; gcongr
  have e2 : N ^ 3 * (p ^ 2 * (8 * q) ^ 2) ≤ 64 * M ^ 4 * E := by
    calc N ^ 3 * (p ^ 2 * (8 * q) ^ 2) = 64 * (p * N) ^ 2 * (N * q ^ 2) := by ring
      _ ≤ 64 * M ^ 4 * E := by have := hM4 2 (by norm_num); rw [h1]; gcongr
  have e3 : N ^ 5 * (p ^ 4 * (8 * q) ^ 2) ≤ 64 * M ^ 4 * E := by
    calc N ^ 5 * (p ^ 4 * (8 * q) ^ 2) = 64 * (p * N) ^ 4 * (N * q ^ 2) := by ring
      _ ≤ 64 * M ^ 4 * E := by have := hM4 4 le_rfl; rw [h1]; gcongr
  have e4 : N ^ 4 * (p ^ 4 * (8 * q)) ≤ 8 * M ^ 4 * E := by
    calc N ^ 4 * (p ^ 4 * (8 * q)) = 8 * (p * N) ^ 4 * q := by ring
      _ ≤ 8 * M ^ 4 * E := by have := hM4 4 le_rfl; gcongr
  have e5 : 200 * M ^ 4 * E ≤ η := by
    rw [div_le_iff₀ hη] at h
    have h3 : Real.exp (3 / 4 * l) * E = 1 := by rw [hE, ← Real.exp_add]; simp
    calc 200 * M ^ 4 * E ≤ Real.exp (3 / 4 * l) * η * E := by gcongr
      _ = Real.exp (3 / 4 * l) * E * η := by ring
      _ = η := by rw [h3, one_mul]
  rw [← hq]
  linarith

open Classical in
/- The likely structure. -/
private theorem pr_not_logEvent_le {n T t₀ N₁ N₂ L : ℕ} {l p K η m₀ ω δ₂ δ₃ ε c₁ C₁ ε₀ : ℝ}
    (hn : 5 ≤ n)
    (hln : l = Real.log n) (hη : 0 < η) (hK : 1 ≤ K)
    (hl : LogLarge l K η m₀ ω δ₂ δ₃ ε c₁ C₁ ε₀ L) (hp0 : 0 < p) (hpK : p * n ≤ K * l)
    (hT : binC (n - 2) p T ≤ Real.exp (-(7 / 8 * l)))
    (ht₀ : Real.exp (-(15 / 16 * l)) ≤ binC (n - 2) p t₀)
    (hN₁ : 16 * K * N₁ ≤ Real.exp (l / 4)) (hN₂ : Real.exp (l / 5) ≤ (N₂ : ℝ) + 1) :
    pr (completeBoard n) p (fun G => ¬ LogEvent n G T t₀ N₁ N₂ L ((3 * K + 3) * l) (8 * K * l / n)
      (δ₃ * l)) ≤ 8 * η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnl : (n : ℝ) = Real.exp l := by rw [hln, Real.exp_log hn0]
  have hl0 : 0 < l := by linarith [hl.big]
  have hl1 : 1 ≤ l := by linarith [hl.big]
  have hK0 : 0 < K := by linarith
  have hKl : 1 ≤ K * l := by nlinarith
  -- small quantities
  have ha2 := hl.a2
  rw [pow_zero, mul_one, div_le_iff₀ hη] at ha2
  have hsmall : ∀ c : ℝ, 1 / 20 ≤ c → 4 * Real.exp (-(c * l)) ≤ η := by
    intro c hc
    have h1 : Real.exp (1 / 20 * l) * Real.exp (-(c * l)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < Real.exp (-(c * l)) := Real.exp_pos _
    calc 4 * Real.exp (-(c * l)) ≤ Real.exp (1 / 20 * l) * η * Real.exp (-(c * l)) := by gcongr
      _ = Real.exp (1 / 20 * l) * Real.exp (-(c * l)) * η := by ring
      _ ≤ 1 * η := by gcongr
      _ = η := one_mul _
  have h8p : 8 * p ≤ η := by
    have h1 := hl.a4
    rw [pow_one, one_mul, ← hnl, div_mul_eq_mul_div, div_le_iff₀ hη] at h1
    have h2 : 8 * (p * n) ≤ η * n := by linarith
    have h3 : 8 * p * n ≤ η * n := by linarith
    exact le_of_mul_le_mul_right h3 hn0
  have hp1 : p ≤ 1 / 2 := by
    have h1 := hl.a4
    have h2 := hl.b10
    rw [pow_one, one_mul, ← hnl] at h2
    have h3 : 2 * (p * n) ≤ n := by nlinarith
    have h4 : p * n ≤ 1 / 2 * n := by linarith
    exact le_of_mul_le_mul_right h4 hn0
  have hp1' : p ≤ 1 := by linarith
  -- the seven parts
  have P₁ := (pr_not_scattered_le hp0.le hp1 hn (t := T) (Q := 8 * Real.exp (-(7 / 8 * l)))
    (by linarith)).trans (scattered_small hη hl0.le hnl hp0.le hKl hpK (by
      refine le_trans (le_of_eq ?_) hl.a1; ring))
  have P₂ : pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ N₁ →
      2 * #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ 3 * #U) ≤ η := by
    refine (pr_not_few_le hp0.le hp1' hln (by omega) hl1 hpK hN₁ (by linarith [hl.big])).trans ?_
    have h1 := hsmall (1 / 16) (by norm_num)
    have h2 : Real.exp (-(l / 16)) = Real.exp (-(1 / 16 * l)) := by ring_nf
    rw [h2]
    linarith [Real.exp_pos (-(1 / 16 * l))]
  have P₃ : pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ L →
      #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ #U) ≤ η := by
    refine (pr_not_cyc_le hp0.le hp1' hln (by omega) hl1 hK0.le hpK).trans ?_
    have h1 := hl.a3
    rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ hη] at h1
    have h2 : Real.exp (K * (L : ℝ) ^ 2 + (L + 1) * Real.log l - l) =
        Real.exp (K * (L : ℝ) ^ 2) * l ^ (L + 1) / Real.exp l := by
      rw [Real.exp_sub, Real.exp_add]
      congr 2
      rw [mul_comm, Real.exp_mul, Real.exp_log hl0]
      exact_mod_cast Real.rpow_natCast l (L + 1)
    rw [h2, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos l)]
    linarith
  have P₄ : pr (completeBoard n) p (fun S => ∃ v, (3 * K + 3) * l ≤ #{u | s(v, u) ∈ S}) ≤ η := by
    refine (pr_large_degree_le (t := 1) hp0.le hp1' zero_le_one).trans ?_
    rw [hnl, ← Real.exp_add, ← hnl]
    have h1 : l + (p * n * Real.exp 1 - 1 * ((3 * K + 3) * l)) ≤ -(1 * l) := by
      have h2 : p * n * Real.exp 1 ≤ K * l * 3 := by
        gcongr; have := Real.exp_one_lt_d9; linarith
      linarith
    have h2 := hsmall 1 (by norm_num)
    have h3 := Real.exp_le_exp.mpr h1
    linarith [Real.exp_pos (-(1 * l))]
  have P₅ : pr (completeBoard n) p (fun S => ¬ UpperPairs (fun x y => s(x, y) ∈ S) (8 * K * l / n)
      (δ₃ * l)) ≤ η := by
    have h1 := pr_not_upper_sparse_le (n := n) (q := p) (τ := δ₃ * l) (l₂ := Real.log (K * l) + 1)
      (by omega) hp0.le hp1' (by linarith [Real.log_nonneg hKl]) (by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        refine hpK.trans (le_mul_of_one_le_right (by positivity) ?_)
        have := Real.add_one_le_exp (1 : ℝ); linarith) hl.b1
    have h3 : ∀ S : Finset (Sym2 (Fin n)), UpperPairs (fun x y => s(x, y) ∈ S) (8 * p) (δ₃ * l) →
        UpperPairs (fun x y => s(x, y) ∈ S) (8 * K * l / n) (δ₃ * l) := by
      intro S h' A C
      refine (h' A C).trans ?_
      have h2 : 8 * p ≤ 8 * K * l / n := by rw [le_div_iff₀ hn0]; linarith
      exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _
    refine (pr_mono hp0.le hp1' fun S _ h h' => h (h3 S h')).trans (h1.trans ?_)
    have h4 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by rw [hnl]; exact Real.one_le_exp hl0.le) (by norm_num)
    have h5 : 1 / (n : ℝ) ^ 4 ≤ 1 / (n : ℝ) ^ 1 := one_div_le_one_div_of_le (by positivity) h4
    refine h5.trans ?_
    have h2 := hsmall 1 (by norm_num)
    rw [pow_one, hnl, one_div, ← Real.exp_neg]
    rw [one_mul] at h2
    linarith [Real.exp_pos (-l)]
  have P₆ : pr (completeBoard n) p (fun S => ∀ v, t₀ < #{u | s(v, u) ∈ S}) ≤ 2 * η := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := pr_no_small_le (n := m) (t := t₀) (ω := Real.exp (1 / 16 * l)) (by omega) hp0.le hp1
      (Real.exp_pos _) (by
        have h2 : m + 1 - 2 = m - 1 := by omega
        rw [h2] at ht₀
        have h3 : ((m : ℝ) + 1) = Real.exp l := by rw [← hnl]; push_cast; ring
        rw [h3]
        calc Real.exp (1 / 16 * l) = Real.exp l * Real.exp (-(15 / 16 * l)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ _ := by gcongr)
    refine h1.trans ?_
    have h2 := hsmall (1 / 16) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv] at h2
    linarith
  have P₇ : pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) ≤ η := by
    have h1 := pr_card_lowSet_le (n := n) (t := T) (N := N₂) hp0.le hp1 (by omega)
    have h2 : (n : ℝ) * binC (n - 2) p T ≤ Real.exp (l / 8) := by
      rw [hnl]
      calc Real.exp l * binC (n - 2) p T ≤ Real.exp l * Real.exp (-(7 / 8 * l)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h3 : 0 ≤ pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) := pr_nonneg hp0.le hp1'
    have h4 : pr (completeBoard n) p (fun S => ¬ #(lowSet S T) ≤ N₂) * Real.exp (l / 5) ≤
        Real.exp (l / 8) := le_trans (by gcongr) (h1.trans h2)
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h4
    have h5 := hsmall (3 / 40) (by norm_num)
    have h6 : l / 8 - l / 5 = -(3 / 40 * l) := by ring
    rw [h6] at h4
    linarith [Real.exp_pos (-(3 / 40 * l))]
  have hor : ∀ {A B : Finset (Sym2 (Fin n)) → Prop} {a b : ℝ}, pr (completeBoard n) p A ≤ a →
      pr (completeBoard n) p B ≤ b → pr (completeBoard n) p (fun S => A S ∨ B S) ≤ a + b :=
    fun h1 h2 => (pr_or_le hp0.le hp1').trans (add_le_add h1 h2)
  refine (pr_mono hp0.le hp1' fun S _ hno => ?_).trans ((hor P₁ (hor P₂ (hor P₃ (hor P₄ (hor P₅
    (hor P₆ P₇)))))).trans (le_of_eq (by ring)))
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := hall
  rw [not_not] at g₁ g₂ g₃ g₅ g₇
  push Not at g₄ g₆
  exact hno ⟨g₁.1, g₁.2.1, g₁.2.2, g₂, g₃, fun v => (g₄ v).le, g₅, g₆, g₇⟩

/- The numbers of the union bound. -/
private theorem log_union_small {n N₂ N₃ : ℕ} {l η m₀ ω c₁ w : ℝ} (hη : 0 < η) (hm₀ : 0 < m₀)
    (hω : 0 < ω)
    (hc₁ : 0 < c₁) (hn : (n : ℝ) = Real.exp l) (hl : 100 ≤ l) (hw : w = ω * l)
    (hN₂ : (N₂ : ℝ) ≤ Real.exp (l / 5)) (hN₃ : (N₃ : ℝ) ≤ m₀ * l)
    (h9 : (2 * m₀ + 20) / (c₁ * ω) * l ^ 2 ≤ Real.exp (4 / 5 * l))
    (ha2 : 4 * Real.exp (-(1 * l)) ≤ η) :
    ((n : ℝ) ^ N₂ * Real.exp 1) * (((n : ℝ) ^ 2) ^ (N₂ * N₃) * Real.exp 1) * (2 * n) *
      Real.exp (-(c₁ * n * w)) ≤ η := by
  have hl0 : 0 < l := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (l / 5) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  rw [← hE] at hN₂
  have e1 : (n : ℝ) ^ N₂ = Real.exp (N₂ * l) := by rw [hn, ← Real.exp_nat_mul]
  have e2 : ((n : ℝ) ^ 2) ^ (N₂ * N₃) = Real.exp (2 * (N₂ * N₃) * l) := by
    rw [hn, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have key : N₂ * l + 1 + (2 * (N₂ * N₃) * l + 1) + (1 + l) - c₁ * n * w ≤ -(1 * l) := by
    have h3 : (N₂ : ℝ) * l ≤ E * l := by gcongr
    have h4 : 2 * ((N₂ : ℝ) * N₃) * l ≤ 2 * (E * (m₀ * l)) * l := by gcongr
    have h5 : (2 * m₀ + 20) * l ^ 2 * E ≤ c₁ * n * w := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h9
      have h6 : (n : ℝ) = Real.exp (4 / 5 * l) * E := by
        rw [hn, hE, ← Real.exp_add]; ring_nf
      have h7 : 0 ≤ (2 * m₀ + 20) * l ^ 2 := by positivity
      calc (2 * m₀ + 20) * l ^ 2 * E ≤ Real.exp (4 / 5 * l) * (c₁ * ω) * E := by gcongr
        _ = c₁ * n * (ω * 1) := by rw [h6]; ring
        _ ≤ c₁ * n * w := by rw [hw]; gcongr; linarith
    have h8 : l * 1 ≤ l * E := by gcongr
    have h9' : l * E * 1 ≤ l * E * l := by gcongr; linarith
    have h10 : 1 * 1 ≤ l * E := by gcongr; linarith
    nlinarith
  calc _ ≤ Real.exp (N₂ * l) * Real.exp 1 * (Real.exp (2 * (N₂ * N₃) * l) * Real.exp 1) *
        (Real.exp 1 * Real.exp l) * Real.exp (-(c₁ * n * w)) := by
        rw [e1, e2, hn]; gcongr
    _ = Real.exp (N₂ * l + 1 + (2 * (N₂ * N₃) * l + 1) + (1 + l) - c₁ * n * w) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        congr 1
    _ ≤ Real.exp (-(1 * l)) := Real.exp_le_exp.mpr key
    _ ≤ η := by linarith [Real.exp_pos (-(1 * l))]

/-- For `0 ≤ ρ ≤ p ≤ 1 / 2` and `n ≥ 0`, the first rate `(p - ρ) / (1 - ρ)` lies in `[0, 1]`,
combines with `ρ` to give `p` and gives a scale between `(p - ρ)n` and `pn`. -/
theorem first_density {p ρ n : ℝ} (hρ0 : 0 ≤ ρ) (hρp : ρ ≤ p) (hp : p ≤ 1 / 2) (hn : 0 ≤ n) :
    0 ≤ (p - ρ) / (1 - ρ) ∧ (p - ρ) / (1 - ρ) ≤ 1 ∧ 1 - (1 - (p - ρ) / (1 - ρ)) * (1 - ρ) = p ∧
      p * n - ρ * n ≤ (p - ρ) / (1 - ρ) * n ∧ (p - ρ) / (1 - ρ) * n ≤ p * n := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : p - ρ ≤ (p - ρ) / (1 - ρ) := by
    rw [le_div_iff₀ h1]
    nlinarith
  have h3 : (p - ρ) / (1 - ρ) ≤ p := by
    rw [div_le_iff₀ h1]; nlinarith
  refine ⟨div_nonneg (by linarith) h1.le, h3.trans (by linarith), by field_simp; ring, ?_, ?_⟩
  · rw [← sub_mul]; gcongr
  · gcongr

open Classical in
/- Degrees in the second round. -/
private theorem pr_second_degree_le {n N₃ : ℕ} {S₁ : Finset (Sym2 (Fin n))} {l η m₀ ω : ℝ}
    (hη : 0 < η)
    (hm₀ : 0 < m₀) (hω0 : 0 < ω) (hω : ω * Real.exp (6 / m₀) ≤ 1) (hn : (n : ℝ) = Real.exp l)
    (hl : 1 ≤ l) (hρ : ω * l / n ≤ 1) (hN₃ : m₀ / 2 * l ≤ (N₃ : ℝ) + 1)
    (ha2 : 4 * Real.exp (-(1 * l)) ≤ η) :
    pr (completeBoard n \ S₁) (ω * l / n) (fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃) ≤ η := by
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos l
  have hρ0 : 0 ≤ ω * l / n := by positivity
  rw [← pr_inter_eq (sdiff_subset : completeBoard n \ S₁ ⊆ completeBoard n) (ω * l / n)
    fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃]
  refine (pr_mono hρ0 hρ fun S _ h => ?_).trans ((pr_large_degree_le (n := n) (t := 6 / m₀)
    (D := (N₃ : ℝ) + 1) hρ0 hρ (by positivity)).trans ?_)
  · push Not at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    have h2 : #{u | s(v, u) ∈ S ∩ (completeBoard n \ S₁)} ≤ #{u | s(v, u) ∈ S} :=
      card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hu).2).1⟩
    exact_mod_cast hv.trans_le h2
  · have h1 : ω * l / n * n = ω * l := by field_simp
    rw [h1, hn, ← Real.exp_add]
    have h2 : l + (ω * l * Real.exp (6 / m₀) - 6 / m₀ * ((N₃ : ℝ) + 1)) ≤ -(1 * l) := by
      have h3 : ω * l * Real.exp (6 / m₀) ≤ 1 * l := by
        calc ω * l * Real.exp (6 / m₀) = ω * Real.exp (6 / m₀) * l := by ring
          _ ≤ 1 * l := by gcongr
      have h4 : 6 / m₀ * (m₀ / 2 * l) ≤ 6 / m₀ * ((N₃ : ℝ) + 1) := by gcongr
      have h5 : 6 / m₀ * (m₀ / 2 * l) = 3 * l := by field_simp; norm_num
      linarith
    have h3 := Real.exp_le_exp.mpr h2
    linarith [Real.exp_pos (-(1 * l))]

/- The pairs between large sets in the first round. -/
private theorem pr_first_pairs_le {n : ℕ} {p₁ l η ε δ₂ : ℝ} (hη : 0 < η) (hn1 : 1 ≤ n)
    (hp0 : 0 < p₁)
    (hp1 : p₁ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ₂) (hδ1 : δ₂ ≤ 1)
    (hn : (n : ℝ) = Real.exp l) (hd : 4 / 5 * l ≤ p₁ * n)
    (h7 : 4096 / (ε ^ 2 * δ₂ ^ 4) ≤ l) (ha2 : 4 * Real.exp (-(1 * l)) ≤ η) :
    pr (completeBoard n) p₁ (fun S => ¬ ∀ A C : Finset (Fin n), |(#(S ∩ incPairs A C) : ℝ) -
      p₁ * #(completeBoard n ∩ incPairs A C)| < ε * δ₂ ^ 2 * (p₁ * n) * n / 8) ≤ η := by
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos l
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hM : 0 < p₁ * n * n := by positivity
  have h1 := pr_inc_pairs_le (n := n) (E := completeBoard n) (ρ := p₁) (M := p₁ * n * n)
    (t := ε * δ₂ ^ 2 * (p₁ * n) * n / 8) 1 hp0.le hp1 hM (by
      have := card_completeBoard_le n
      calc p₁ * #(completeBoard n) ≤ p₁ * (n : ℝ) ^ 2 := by gcongr
        _ = _ := by ring) (by positivity) (by
      have h2 : ε * δ₂ ^ 2 ≤ 1 := by
        have : δ₂ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
        nlinarith [sq_nonneg δ₂]
      calc ε * δ₂ ^ 2 * (p₁ * n) * n / 8 ≤ 1 * (p₁ * n) * n / 8 := by gcongr
        _ ≤ _ := by linarith) (by
      have e1 : (ε * δ₂ ^ 2 * (p₁ * n) * n / 8) ^ 2 / (4 * (p₁ * n * n)) =
          ε ^ 2 * δ₂ ^ 4 * (p₁ * n) * n / 256 := by field_simp; ring
      rw [e1, le_div_iff₀ (by norm_num)]
      rw [div_le_iff₀ (by positivity)] at h7
      have h3 : ε ^ 2 * δ₂ ^ 4 * (4 / 5 * l) * n ≤ ε ^ 2 * δ₂ ^ 4 * (p₁ * n) * n := by gcongr
      have h4 : 4096 * (n : ℝ) ≤ l * (ε ^ 2 * δ₂ ^ 4) * n := by gcongr
      push_cast
      linarith)
  refine h1.trans ?_
  rw [Nat.cast_one, one_mul]
  have h2 : l ≤ n := by rw [hn]; linarith [Real.add_one_le_exp l]
  have h3 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(1 * l)) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-(1 * l))]

/- The large sets of a good graph. -/
private theorem log_large_sets {n N₂ : ℕ} {l d ε δ₂ K : ℝ} (hn : (n : ℝ) = Real.exp l)
    (hl : 100 ≤ l)
    (hε : 0 < ε) (hδ : 0 < δ₂) (hK : 1 ≤ K) (hd : 4 / 5 * l ≤ d) (hN₂ : (N₂ : ℝ) ≤ Real.exp (l / 5))
    (h5 : 100 / (ε * δ₂ ^ 2) * l ^ 0 ≤ Real.exp (1 * l))
    (h6 : 100 * (3 * K + 3) / (ε * δ₂ ^ 2) * l ^ 1 ≤ Real.exp (4 / 5 * l)) :
    d + 2 * (ε * δ₂ ^ 2 * d * n / 8) + 2 * (N₂ * ((3 * K + 3) * l)) ≤ ε * d * δ₂ ^ 2 * n := by
  have hl0 : 0 < l := by linarith
  have hd0 : 0 < d := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos l
  have hx : 0 < ε * δ₂ ^ 2 := by positivity
  rw [pow_zero, mul_one, one_mul, ← hn, div_le_iff₀ hx] at h5
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hx] at h6
  have h1 : 100 * d ≤ n * (ε * δ₂ ^ 2) * d := by gcongr
  have h2 : 100 * (3 * K + 3) * l * Real.exp (l / 5) ≤ ε * δ₂ ^ 2 * n := by
    have h3 : (n : ℝ) = Real.exp (4 / 5 * l) * Real.exp (l / 5) := by
      rw [hn, ← Real.exp_add]; ring_nf
    calc 100 * (3 * K + 3) * l * Real.exp (l / 5) ≤
        Real.exp (4 / 5 * l) * (ε * δ₂ ^ 2) * Real.exp (l / 5) := by gcongr
      _ = ε * δ₂ ^ 2 * n := by rw [h3]; ring
  have h3 : 2 * ((N₂ : ℝ) * ((3 * K + 3) * l)) ≤ 2 * (Real.exp (l / 5) * ((3 * K + 3) * l)) := by
    gcongr
  have h4 : ε * δ₂ ^ 2 * n * 1 ≤ ε * δ₂ ^ 2 * n * d := by gcongr; linarith
  linarith

open Filter Topology unitInterval in
/-- For each fixed `K ≥ 1` and `ε > 0`, eventually `packProb n p ≥ 1 - ε` for every edge
probability with `0.9 log n < n p ≤ K log n`. -/
theorem packProb_log (K ε' : ℝ) (hK : 1 ≤ K) (hε' : 0 < ε') : ∀ᶠ n : ℕ in atTop, ∀ p : I,
    9 / 10 * Real.log n / n < (p : ℝ) → (p : ℝ) * n ≤ K * Real.log n → 1 - ε' ≤ packProb n p := by
  classical
  obtain ⟨η, hη⟩ : ∃ η, η = ε' / 12 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  -- the constants
  obtain ⟨m₀, ε₀, hm₀, hε₀, hε₀1, hquant⟩ := exists_log_quantiles K hK
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ε₀ / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * K + 3 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min (m₀ / 4) (min (4 / 5) (4 * C * ε)) := ⟨_, rfl⟩
  have hη₀0 : 0 < η₀ := by rw [hη₀]; positivity
  have hη₀1 : η₀ ≤ m₀ / 4 := by rw [hη₀]; exact min_le_left _ _
  have hη₀2 : η₀ ≤ 4 / 5 := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη₀3 : η₀ ≤ 4 * C * ε := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = min (1 / 10) (min (ε₀ / 4) (Real.exp (-(6 / m₀)))) := ⟨_, rfl⟩
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hω1 : ω ≤ 1 / 10 := by rw [hω]; exact min_le_left _ _
  have hω2 : ω ≤ ε₀ / 4 := by rw [hω]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hω3 : ω * Real.exp (6 / m₀) ≤ 1 := by
    have h1 : ω ≤ Real.exp (-(6 / m₀)) := by
      rw [hω]; exact (min_le_right _ _).trans (min_le_right _ _)
    calc ω * Real.exp (6 / m₀) ≤ Real.exp (-(6 / m₀)) * Real.exp (6 / m₀) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨q, δ₂', δ₃, c₁, C₁, hq, hδ₂', hδ₃, hc₁, hC₁, hclosing⟩ := pr_log_closing_le η₀ C (8 * K) ε
    hη₀0 hη₀2 hC1 (by linarith) hε0 (by rw [hε]; linarith) hη₀3
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂, δ₂ = min δ₂' 1 := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂]; positivity
  have hδ₂1 : δ₂ ≤ 1 := by rw [hδ₂]; exact min_le_right _ _
  have hδ₂2 : δ₂ ≤ δ₂' := by rw [hδ₂]; exact min_le_left _ _
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hclosing, hlog.eventually hquant, hlog.eventually (eventually_logLarge (K := K)
    (η := η) (m₀ := m₀) (ω := ω) (δ₂ := δ₂) (δ₃ := δ₃) (ε := ε) (c₁ := c₁) (C₁ := C₁) (ε₀ := ε₀)
    (6 * q) hK hω0 hδ₃), eventually_ge_atTop 5] with n h1 h2 hl hn p hp1 hp2
  obtain ⟨p, hpI0, hpI1⟩ := p
  simp only at hp1 hp2
  obtain ⟨l, hln⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hln] at h1 h2 hl hp1 hp2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnl : (n : ℝ) = Real.exp l := by rw [hln, Real.exp_log hn0]
  have hl100 := hl.big
  have hl0 : 0 < l := by linarith
  have hpn : 9 / 10 * l < p * n := by rwa [div_lt_iff₀ hn0] at hp1
  have hp0 : 0 < p := by
    have h3 : 0 < p * n := by linarith
    exact pos_of_mul_pos_left h3 hn0.le
  have hp3 : p ≤ 3 / 20 := by
    have h3 := hl.b10
    rw [pow_one, one_mul, ← hnl] at h3
    have h4 : p * n ≤ 3 / 20 * n := by linarith
    exact le_of_mul_le_mul_right h4 hn0
  have hm : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨T, t₀, hT1, ht₀, hTt, hTm⟩ := h2 (n - 2) p hp0 (by linarith) (by rw [hm]; linarith)
    (by rw [hm]; linarith)
  -- the sizes
  have hE5 : 1 ≤ Real.exp (l / 5) := Real.one_le_exp (by linarith)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = ⌊Real.exp (l / 4) / (16 * K)⌋₊ := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = ⌊Real.exp (l / 5)⌋₊ := ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N₃, N₃ = ⌊m₀ / 2 * l⌋₊ := ⟨_, rfl⟩
  have hN₁a : (N₁ : ℝ) ≤ Real.exp (l / 4) / (16 * K) := by
      rw [hN₁]; exact Nat.floor_le (by positivity)
  have hN₁b : Real.exp (l / 4) / (16 * K) ≤ (N₁ : ℝ) + 1 := by
    rw [hN₁]; exact (Nat.lt_floor_add_one _).le
  have hN₂a : (N₂ : ℝ) ≤ Real.exp (l / 5) := by rw [hN₂]; exact Nat.floor_le (by positivity)
  have hN₂b : Real.exp (l / 5) ≤ (N₂ : ℝ) + 1 := by rw [hN₂]; exact (Nat.lt_floor_add_one _).le
  have hN₃a : (N₃ : ℝ) ≤ m₀ / 2 * l := by rw [hN₃]; exact Nat.floor_le (by positivity)
  have hN₃b : m₀ / 2 * l ≤ (N₃ : ℝ) + 1 := by rw [hN₃]; exact (Nat.lt_floor_add_one _).le
  have hN12 : 3 * N₂ ≤ N₁ := by
    have h3 := hl.b3
    rw [pow_zero, mul_one] at h3
    have h4 : Real.exp (l / 4) = Real.exp (1 / 20 * l) * Real.exp (l / 5) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : 4 * Real.exp (l / 5) ≤ Real.exp (l / 4) / (16 * K) := by
      rw [le_div_iff₀ (by positivity), h4]
      calc 4 * Real.exp (l / 5) * (16 * K) = 64 * K * Real.exp (l / 5) := by ring
        _ ≤ _ := by gcongr
    have h6 : ((3 * N₂ : ℕ) : ℝ) ≤ N₁ := by push_cast; linarith
    exact_mod_cast h6
  -- the two rounds
  obtain ⟨w, hw⟩ : ∃ w, w = ω * l := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 1 / 10 * l := by rw [hw]; gcongr
  have hln' : l ≤ n := by rw [hnl]; linarith [Real.add_one_le_exp l]
  have hwn : w ≤ n := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = w / n := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρn : ρ * n = w := by rw [hρ]; field_simp
  have hρp : ρ ≤ p := by
    have h3 : ρ * n ≤ p * n := by rw [hρn]; linarith
    exact le_of_mul_le_mul_right h3 hn0
  obtain ⟨d1, d2, d3, d4, d5⟩ := first_density hρ0.le hρp (by linarith) hn0.le
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = (p - ρ) / (1 - ρ) := ⟨_, rfl⟩
  rw [← hp₁] at d1 d2 d3 d4 d5
  rw [hρn] at d4
  have hd1 : 4 / 5 * l ≤ p₁ * n := by linarith
  have hd2 : p₁ * n ≤ C * l := by
    refine d5.trans (hp2.trans ?_)
    gcongr; rw [hC]; linarith
  have hp₁0 : 0 < p₁ := by
    have h3 : 0 < p₁ * n := by linarith
    exact pos_of_mul_pos_left h3 hn0.le
  have ha2 : 4 * Real.exp (-(1 * l)) ≤ η := by
    have h3 := hl.a2
    rw [pow_zero, mul_one, div_le_iff₀ hη0] at h3
    have h4 : Real.exp (1 / 20 * l) * Real.exp (-(1 * l)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h5 : 0 < Real.exp (-(1 * l)) := Real.exp_pos _
    calc 4 * Real.exp (-(1 * l)) ≤ Real.exp (1 / 20 * l) * η * Real.exp (-(1 * l)) := by gcongr
      _ = Real.exp (1 / 20 * l) * Real.exp (-(1 * l)) * η := by ring
      _ ≤ 1 * η := by gcongr
      _ = η := one_mul _
  have hlow := log_large_sets hnl hl100 hε0 hδ₂0 hK hd1 hN₂a hl.b5 hl.b6
  have hlow' : p₁ * n + 2 * (ε * δ₂ ^ 2 * (p₁ * n) * n / 8) + 2 * (N₂ * ((3 * K + 3) * l)) ≤
      ε * (p₁ * n) * δ₂' ^ 2 * n := by
    refine hlow.trans ?_
    gcongr
  -- the failure
  refine le_packProb_of_pr ⟨p, hpI0, hpI1⟩ ?_
  have hEv := pr_not_logEvent_le (n := n) (L := 6 * q) hn hln hη0 hK hl hp0 hp2 hT1 ht₀
    (by
      calc 16 * K * (N₁ : ℝ) ≤ 16 * K * (Real.exp (l / 4) / (16 * K)) := by gcongr
        _ = Real.exp (l / 4) := by field_simp) hN₂b
  have key := pr_two_rounds_le (E := completeBoard n) (p₁ := p₁) (p₂ := ρ) (b₂ := η) (b₄ := η)
    (F := fun G => ¬ ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ G} ≤ #{u | s(v, u) ∈ G}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) (#{u | s(x₀, u) ∈ G} / 2))
    (A₁ := fun G => ¬ LogEvent n G T t₀ N₁ N₂ (6 * q) ((3 * K + 3) * l) (8 * K * l / n) (δ₃ * l))
    (A₂ := fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃)
    (A₃ := fun S₁ => ¬ ∀ A C : Finset (Fin n), |(#(S₁ ∩ incPairs A C) : ℝ) -
      p₁ * #(completeBoard n ∩ incPairs A C)| < ε * δ₂ ^ 2 * (p₁ * n) * n / 8)
    (J := fun S₁ S₂ => ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) (k : ℕ), #X ≤ N₂ ∧
      A ⊆ completeBoard n ∧ #A ≤ N₂ * N₃ ∧ k ≤ n ∧ GoodLog n (S₁ ∪ A) S₁ X k (p₁ * n) (η₀ * l)
        ((3 * K + 3) * l) (8 * K * l / n) (δ₃ * l) δ₂' ε q ∧
        ¬ HasCycles ((S₁ ∪ A) ∪ (S₂ ∩ closingPool n S₁ X)) k)
    d1 d2 hρ0.le (by linarith) (fun S₁ hS₁ S₂ hS₂ hF => ?_) (fun S₁ _ => ?_) (fun S₁ hS₁ => ?_)
  · rw [d3] at key
    have hF3 := pr_first_pairs_le (ε := ε) (δ₂ := δ₂)
      hη0 (by omega) hp₁0 d2 hε0 (by rw [hε]; linarith)
      hδ₂0 hδ₂1 hnl hd1 hl.b7 ha2
    refine key.trans ?_
    have h3 : 8 * η + (η + (η + η)) ≤ ε' := by rw [hη]; linarith
    exact le_trans (add_le_add hEv (add_le_add le_rfl (add_le_add hF3 le_rfl))) h3
  · -- without a failure there is a packing
    by_contra hall
    simp only [not_or, not_not] at hall
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hall
    refine hF (packing_of_events (t₃ := ε * δ₂ ^ 2 * (p₁ * n) * n / 8) (p₁ := p₁) (d := p₁ * n)
      (s := η₀ * l) (by omega) hS₁ (hS₂.trans sdiff_subset) g₁ g₂ hN12 ?_ ?_ rfl d1
        (by positivity) g₃
      hlow' hδ₂'.le hε0.le (by positivity) g₄)
    · have h3 : η₀ * l ≤ m₀ / 4 * l := by gcongr
      linarith
    · rw [hm] at hTm
      have h3 : (1 - ε₀) * ((n - 2) * p) ≤ (1 - ε₀) * (p * n) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : w ≤ ε₀ / 4 * l := by rw [hw]; gcongr
      have h5 : (1 - 4 * ε) * (p * n - w) ≤ (1 - 4 * ε) * (p₁ * n) := by
        have h6 : 0 ≤ 1 - 4 * ε := by rw [hε]; linarith
        gcongr
      have h6 : (1 - ε₀) * (p * n) ≤ (1 - 4 * ε) * (p * n - w) := by
        have h7 : 4 * ε = ε₀ / 2 := by rw [hε]; ring
        rw [h7]
        have h8 : ε₀ / 2 * (9 / 10 * l) ≤ ε₀ / 2 * (p * n) := by gcongr
        have h9 : 0 ≤ ε₀ / 2 * w := by positivity
        have h10 : 0 ≤ ε₀ * l := by positivity
        linarith
      linarith
  · rw [hρ, hw]
    exact pr_second_degree_le hη0 hm₀ hω0 hω3 hnl (by linarith) (by
      rw [← hw, ← hρ]; linarith) hN₃b ha2
  · refine (pr_closing_union_le (by omega) hρ0.le (by linarith)
      (b := Real.exp (-(c₁ * n * w))) (Real.exp_pos _).le fun H X k hX hG => ?_).trans
      (log_union_small hη0 hm₀ hω0 hc₁ hnl hl100 hw hN₂a (hN₃a.trans (by
        have : 0 ≤ m₀ * l := by positivity
        linarith)) hl.b9 ha2)
    rw [hρ]
    refine h1 H S₁ X k (p₁ * n) w hd1 hd2 (by rw [hC]; exact hG) ?_ (by rw [hw]; exact hl.b2) hwn
    have h3 := hl.b4
    rw [pow_zero, mul_one] at h3
    have h4 : (n : ℝ) = Real.exp (4 / 5 * l) * Real.exp (l / 5) := by
      rw [hnl, ← Real.exp_add]; ring_nf
    have h5 : (#X : ℝ) ≤ N₂ := by exact_mod_cast hX
    have h6 : 100 * Real.exp (l / 5) ≤ n := by rw [h4]; gcongr
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
