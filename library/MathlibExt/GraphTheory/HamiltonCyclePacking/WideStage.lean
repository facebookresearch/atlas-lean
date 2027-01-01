/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseStage

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# One stage with a sparse reserve whose degrees differ by a constant factor
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- A sparse reserve with degrees between `r` and `R r` that avoids the set `X`. -/
structure IsWide (n : ℕ) (Ea : Finset (Sym2 (Fin n))) (X : Finset (Fin n))
    (r R κ δ : ℝ) : Prop where
  hi : ∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ R * r
  lo : ∀ v ∉ X, r ≤ #{p | s(v, p) ∈ Ea}
  up : UpperPairs (fun x y => s(x, y) ∈ Ea) (R * r / n) (δ * r)
  large : ∀ H C : Finset (Fin n), δ * n ≤ #H → δ * n ≤ #C →
    κ * r / n * #H * #C ≤ (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ)

/- The growth factor of the potential. -/
private theorem wide_growth {n a r' : ℕ} {A c r Λ η lam γ : ℝ} (hn : 0 < n) (hη : 0 < η)
    (hγ : 0 < γ)
    (hlam : lam = 4 / (γ * η)) (hl : η * Real.log n ≤ r) (ha : (a : ℝ) ≤ Λ * r) (hr1 : 100 ≤ r)
    (hΛ : 0 ≤ Λ) (hrΛ : Λ * η ≤ r) (hr' : (r' : ℝ) ≤ r ^ 2) (hc : c = 5 * Real.log (5 * r))
    (hA0 : 0 ≤ A) (hA : A * Λ ≤ 1 / η) : ∃ g : ℝ, 1 ≤ g ∧
      Real.exp A ≤ g * (1 - 12 * (3 * r') * Real.exp (-c)) ∧
      12 * (3 * (r' : ℝ)) * Real.exp (-c) < 1 ∧ 8 * ((r' : ℝ) * (3 * r') + 1) * Real.exp (-c) ≤ 1 ∧
      (n : ℝ) * g ^ a ≤ Real.exp (lam * (γ * r)) := by
  have hr0 : 0 < r := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have he : Real.exp (-c) = 1 / (5 * r) ^ 5 := by
    rw [hc, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by positivity), one_div]
    norm_cast
  have h34 : r ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h45 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h05 : 1 ≤ r ^ 5 := one_le_pow₀ (by linarith)
  have h55 : (5 * r) ^ 5 = 3125 * r ^ 5 := by ring
  obtain ⟨x, hx⟩ : ∃ x, x = 12 * (3 * (r' : ℝ)) * Real.exp (-c) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / (8 * r) := by
    rw [hx, he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), h55]
    calc 12 * (3 * (r' : ℝ)) * (8 * r) ≤ 12 * (3 * r ^ 2) * (8 * r) := by gcongr
      _ = 288 * r ^ 3 := by ring
      _ ≤ 1 * (3125 * r ^ 5) := by linarith
  have hx2 : x ≤ 1 / 2 := hx1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨Real.exp A * (1 + 2 * x), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ Real.exp A := Real.one_le_exp hA0
    nlinarith
  · rw [← hx]
    have h1 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
    calc Real.exp A = Real.exp A * 1 := (mul_one _).symm
      _ ≤ Real.exp A * ((1 + 2 * x) * (1 - x)) := by gcongr
      _ = _ := by ring
  · rw [← hx]; linarith
  · rw [he, mul_one_div, div_le_one (by positivity), h55]
    calc 8 * ((r' : ℝ) * (3 * r') + 1) ≤ 8 * (r ^ 2 * (3 * r ^ 2) + 1) := by gcongr
      _ = 24 * r ^ 4 + 8 := by ring
      _ ≤ 3125 * r ^ 5 := by linarith
  · have h1 : (1 + 2 * x) ^ a ≤ Real.exp (2 * x * a) := by
      calc (1 + 2 * x) ^ a ≤ Real.exp (2 * x) ^ a := by
            gcongr; linarith [Real.add_one_le_exp (2 * x)]
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : 2 * x * a ≤ r / η := by
      have h3 : 2 * x * a ≤ 2 * (1 / (8 * r)) * (Λ * r) := by gcongr
      have h4 : 2 * (1 / (8 * r)) * (Λ * r) = Λ / 4 := by field_simp; ring
      have h5 : Λ ≤ r / η := by rw [le_div_iff₀ hη]; exact hrΛ
      linarith
    have h3 : Real.log n ≤ r / η := by rw [le_div_iff₀ hη]; linarith
    have h4 : a * A ≤ r / η := by
      calc (a : ℝ) * A ≤ Λ * r * A := by gcongr
        _ = A * Λ * r := by ring
        _ ≤ 1 / η * r := by gcongr
        _ = r / η := by ring
    calc (n : ℝ) * (Real.exp A * (1 + 2 * x)) ^ a =
        Real.exp (Real.log n) * (Real.exp (a * A) * (1 + 2 * x) ^ a) := by
          rw [Real.exp_log hn', mul_pow, ← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log n) * (Real.exp (a * A) * Real.exp (2 * x * a)) := by gcongr
      _ = Real.exp (Real.log n + (a * A + 2 * x * a)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h5 : lam * (γ * r) = 4 * (r / η) := by rw [hlam]; field_simp
          have h6 : 0 ≤ r / η := by positivity
          rw [h5]; linarith

/- The numbers that depend on the degree of the reserve. -/
private theorem wide_numerics₁ {ζ Q : ℝ} (hζ : 0 < ζ) : ∀ᶠ r : ℝ in Filter.atTop,
    100 ≤ r ∧ Q ≤ r ∧ 100 ≤ ζ * r ∧ 1000 * Real.log (5 * r) ≤ ζ * r ∧ 0 ≤ Real.log (5 * r) := by
  have h1 : Filter.Tendsto (fun r : ℝ => ζ * r) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hζ Filter.tendsto_id
  have h2 : (fun r : ℝ => Real.log (5 * r)) =o[Filter.atTop] fun r : ℝ => r := by
    have h3 := Real.isLittleO_log_id_atTop.comp_tendsto
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5) Filter.tendsto_id)
    have h4 : (fun r : ℝ => 5 * r) =O[Filter.atTop] fun r : ℝ => r :=
      Asymptotics.isBigO_const_mul_self 5 _ _
    exact h3.trans_isBigO h4
  filter_upwards [Filter.eventually_ge_atTop 100, Filter.eventually_ge_atTop Q,
    h1.eventually_ge_atTop 100, h2.bound (show 0 < ζ / 1000 by positivity)] with r r1 rQ r2 r3
  have h5 : 0 ≤ Real.log (5 * r) := Real.log_nonneg (by linarith)
  refine ⟨r1, rQ, r2, ?_, h5⟩
  rw [Real.norm_of_nonneg h5, Real.norm_of_nonneg (by linarith)] at r3
  linarith

/- The choice of the natural numbers for one stage. Here `y = θ n / R`. -/
private theorem wide_numerics₂ {θ r R κ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R)
    (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (r1 : 100 ≤ r) (r2 : 100 ≤ θ * (κ / (100 * R)) * r) (hy : 10 ^ 6 ≤ y) :
    ∃ r' d₀ d m M₁ μ h b Mu : ℕ,
      R * r ≤ r' ∧ (r' : ℝ) ≤ 101 / 100 * (R * r) ∧ (d₀ : ℝ) ≤ 3 / 4 * r ∧
      74 / 100 * r ≤ d₀ ∧ d + Mu = d₀ ∧ 1 / 2 * r ≤ d ∧ 24 / 1000 * (κ / R * r) ≤ Mu ∧
      (Mu : ℝ) ≤ 25 / 1000 * (κ / R * r) ∧ (m : ℝ) + 2 ≤ 1 / 2 * (θ * d) ∧ 22 / 100 * (θ * r) ≤ m ∧
      y / 1000 ≤ M₁ ∧ (M₁ : ℝ) ≤ y / 500 ∧ 49 / 1000 * y ≤ μ ∧
      (μ : ℝ) ≤ 5 / 100 * y ∧ 9 / 1000 * y ≤ h ∧ (h : ℝ) ≤ 1 / 100 * y ∧
      1 / 10 ^ 5 * y ^ 2 ≤ b ∧ (b : ℝ) ≤ 2 / 10 ^ 5 * y ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hy0 : 0 < y := by linarith
  have hfl : ∀ x : ℝ, 0 ≤ x → ((⌊x⌋₊ : ℕ) : ℝ) ≤ x ∧ x - 1 ≤ ((⌊x⌋₊ : ℕ) : ℝ) := fun x hx =>
    ⟨Nat.floor_le hx, by have := Nat.lt_floor_add_one x; linarith⟩
  have hce : ∀ x : ℝ, 0 ≤ x → x ≤ ((⌈x⌉₊ : ℕ) : ℝ) ∧ ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := fun x hx =>
    ⟨Nat.le_ceil x, (Nat.ceil_lt_add_one hx).le⟩
  have hz : κ / R ≤ 1 := by rw [div_le_one hR0]; linarith
  have hz0 : 0 < κ / R := by positivity
  have hzr : 10 ^ 4 ≤ κ / R * r := by
    have h1 : θ * (κ / (100 * R)) * r ≤ 1 * (κ / (100 * R)) * r := by gcongr
    have h2 : 1 * (κ / (100 * R)) * r = κ / R * r / 100 := by field_simp
    linarith
  have hzr1 : κ / R * r ≤ r := mul_le_of_le_one_left hr0.le hz
  have hRr : r ≤ R * r := le_mul_of_one_le_left hr0.le hR
  have hθr : 10 ^ 4 ≤ θ * r := by
    have h1 : θ * (κ / (100 * R)) * r = θ * r * (κ / R) / 100 := by field_simp
    have h2 : θ * r * (κ / R) ≤ θ * r * 1 := by gcongr
    linarith
  obtain ⟨a1, a2⟩ := hce (R * r) (by positivity)
  obtain ⟨b1, b2⟩ := hfl (3 / 4 * r) (by positivity)
  obtain ⟨c1, c2⟩ := hfl (25 / 1000 * (κ / R * r)) (by positivity)
  have hle : ⌊25 / 1000 * (κ / R * r)⌋₊ ≤ ⌊3 / 4 * r⌋₊ := by
    have : ((⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ) ≤ ((⌊3 / 4 * r⌋₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hd : ((⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ) =
      (⌊3 / 4 * r⌋₊ : ℝ) - ⌊25 / 1000 * (κ / R * r)⌋₊ := by rw [Nat.cast_sub hle]
  have hd57 : 1 / 2 * r ≤ ((⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ) := by
    rw [hd]; linarith
  have hθd : θ * (1 / 2 * r) ≤ θ * ((⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ) := by
    gcongr
  obtain ⟨m1, m2⟩ := hfl (1 / 2 * (θ * ((⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ)) - 2)
    (by linarith)
  obtain ⟨M1, M2⟩ := hce (y / 1000) (by linarith)
  obtain ⟨μ1, μ2⟩ := hfl (5 / 100 * y) (by linarith)
  obtain ⟨h1, h2⟩ := hfl (1 / 100 * y) (by linarith)
  obtain ⟨e1, e2⟩ := hfl (2 / 10 ^ 5 * y ^ 2) (by positivity)
  have hsq : (10 ^ 6 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
  exact ⟨⌈R * r⌉₊, ⌊3 / 4 * r⌋₊, ⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊,
    ⌊1 / 2 * (θ * ((⌊3 / 4 * r⌋₊ - ⌊25 / 1000 * (κ / R * r)⌋₊ : ℕ) : ℝ)) - 2⌋₊, ⌈y / 1000⌉₊,
    ⌊5 / 100 * y⌋₊, ⌊1 / 100 * y⌋₊, ⌊2 / 10 ^ 5 * y ^ 2⌋₊, ⌊25 / 1000 * (κ / R * r)⌋₊,
    a1, by linarith, b1, by linarith, Nat.sub_add_cancel hle, hd57, by linarith, c1, by linarith,
    by linarith, M1, by linarith, by linarith, μ1, by linarith, h1, by linarith, e1⟩

/- The numerical conditions of the merging process. -/
private theorem wide_numerics₃ {n a : ℕ} {r η Λ θ lam x R κ δ : ℝ} (hη : 0 < η) (hΛ : 1 ≤ Λ)
    (hR : 1 ≤ R)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hlam : lam = 4 / (κ / (100 * R) * η)) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ : δ = θ / (1000 * R)) (hθ2 : 3 * θ * Real.exp (2 * lam) * Λ ≤ 1 / η) (r1 : 100 ≤ r)
    (rQ : 2 * R ≤ r) (r2 : 100 ≤ θ * (κ / (100 * R)) * r)
    (r3 : 1000 * Real.log (5 * r) ≤ θ * (κ / (100 * R)) * r) (hy : 10 ^ 6 ≤ θ * n / R)
    (hrΛ : Λ * η ≤ r) (hr : η * Real.log n ≤ r) (ha : (a : ℝ) ≤ Λ * r) (hx : x ≤ n / 100) :
    ∃ r' d₀ d m M₁ μ h b Mu : ℕ, ∃ g c : ℝ, 0 < d ∧ 0 < Mu ∧ 0 < r' ∧ d + Mu ≤ d₀ ∧ 1 ≤ g ∧
      R * r ≤ r' ∧ (d₀ : ℝ) ≤ 3 / 4 * r ∧ 9 / 1000 * (θ * n / R) ≤ h ∧ (h : ℝ) + 1 ≤ n - x ∧
      1 / 10 ^ 5 * (θ * n / R) ^ 2 ≤ b ∧ (b : ℝ) ≤ 2 / 10 ^ 5 * (θ * n / R) ^ 2 ∧
      5 * (R * r / n) * M₁ + 6 * (δ * r) < m ∧ R * r / n * μ + 2 * (δ * r) < m ∧
      (∀ H C : ℝ, (M₁ : ℝ) < H → (μ : ℝ) < C → δ * n ≤ H ∧ δ * n ≤ C ∧
        (1 + 1 / 2) * (θ * Mu) * H < κ * r / n * H * C) ∧
      (n : ℝ) * g ^ a ≤ Real.exp (lam * (κ / (100 * R) * r)) ∧
      κ / (100 * R) * r + κ / (100 * R) * r ≤ Mu ∧
      4 * c ≤ (1 / 2) ^ 2 * (θ * d) ∧ 4 * c ≤ (1 / 2) ^ 2 * (θ * Mu) ∧
      8 * ((r' : ℝ) * (3 * r') + 1) * Real.exp (-c) ≤ 1 ∧ (m : ℝ) + 2 ≤ (1 - 1 / 2) * (θ * d) ∧
      ((3 * h + 2 * μ + 2 : ℕ) : ℝ) * r' ≤ ((n : ℝ) - x) * ((1 - 1 / 2) * (θ * d₀)) ∧
      Real.exp (3 * θ * Real.exp (2 * lam)) ≤ g * (1 - 12 * (3 * r') * Real.exp (-c)) ∧
      12 * (3 * (r' : ℝ)) * Real.exp (-c) < 1 := by
  have hR0 : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have h1 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [h1] at hy; norm_num at hy
  have hr0 : 0 < r := by linarith
  have hθr : 0 < θ * r := by positivity
  obtain ⟨y, hye⟩ : ∃ y, y = θ * n / R := ⟨_, rfl⟩
  rw [← hye] at hy ⊢
  have hyR : y * R = θ * n := by rw [hye]; field_simp
  have hyn : y ≤ n := by
    rw [hye, div_le_iff₀ hR0]
    calc θ * n ≤ 1 * n := by gcongr
      _ = n * 1 := by ring
      _ ≤ n * R := by gcongr
  obtain ⟨r', d₀, d, m, M₁, μ, h, b, Mu, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13,
    p14, p15, p16, p17, p18⟩ := wide_numerics₂ hθ0 hθ1 hR hκ0 hκ1 r1 r2 hy
  obtain ⟨z, hz⟩ : ∃ z, z = κ / R * r := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : κ / (100 * R) * r = z / 100 := by rw [hz]; field_simp
  have hz2 : θ * (κ / (100 * R)) * r = θ * z / 100 := by rw [hz]; field_simp
  have hzr : z ≤ r := by
    rw [hz]
    refine mul_le_of_le_one_left hr0.le ?_
    rw [div_le_one hR0]; linarith
  rw [← hz] at p7 p8
  rw [hz2] at r2 r3
  obtain ⟨c, hc⟩ : ∃ c, c = 5 * Real.log (5 * r) := ⟨_, rfl⟩
  have hRr : R * r ≤ r ^ 2 / 2 := by
    calc R * r ≤ r / 2 * r := by gcongr; linarith
      _ = r ^ 2 / 2 := by ring
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := wide_growth (n := n) (a := a) (r' := r') (γ := κ / (100 * R))
    (A := 3 * θ * Real.exp (2 * lam)) (by exact_mod_cast hn0) hη (by positivity) hlam hr ha r1
    (by linarith) hrΛ (by linarith) hc (by positivity) hθ2
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  have hMu0 : 0 < Mu := by
    have : (0 : ℝ) < Mu := by linarith
    exact_mod_cast this
  have hr'0 : 0 < r' := by
    have : (0 : ℝ) < r' := lt_of_lt_of_le (by positivity) p1
    exact_mod_cast this
  have hθz : θ * z ≤ θ * r := by gcongr
  have hθd : 1 / 2 * (θ * r) ≤ θ * d := by
    calc 1 / 2 * (θ * r) = θ * (1 / 2 * r) := by ring
      _ ≤ _ := by gcongr
  have hθM : 24 / 1000 * (θ * z) ≤ θ * Mu := by
    calc 24 / 1000 * (θ * z) = θ * (24 / 1000 * z) := by ring
      _ ≤ _ := by gcongr
  have hθM' : θ * Mu ≤ 25 / 1000 * (θ * z) := by
    calc θ * Mu ≤ θ * (25 / 1000 * z) := by gcongr
      _ = _ := by ring
  have hθd₀ : 74 / 100 * (θ * r) ≤ θ * d₀ := by
    calc 74 / 100 * (θ * r) = θ * (74 / 100 * r) := by ring
      _ ≤ _ := by gcongr
  have hδr : δ * r ≤ θ * r / 1000 := by
    rw [hδ, div_mul_eq_mul_div]
    gcongr
    linarith
  have hδn : δ * n = y / 1000 := by rw [hδ, hye]; field_simp
  have hβ : ∀ t : ℝ, R * r / n * (t * y) = t * (θ * r) := fun t => by rw [hye]; field_simp
  refine ⟨r', d₀, d, m, M₁, μ, h, b, Mu, g, c, hd0, hMu0, hr'0, p5.le, g1, p1, p3, p15,
    by linarith, p17, p18, ?_, ?_, fun H C hH hC => ⟨by rw [hδn]; linarith, by rw [hδn]; linarith,
    ?_⟩, g5, by rw [hz1]; linarith, by linarith, by linarith, g4, by linarith, ?_, g2, g3⟩
  · have h1 : 5 * (R * r / n) * (M₁ : ℝ) ≤ 5 * (R * r / n) * (1 / 500 * y) := by gcongr; linarith
    have h2 : 5 * (R * r / n) * (1 / 500 * y) = 1 / 100 * (θ * r) := by
      rw [mul_assoc, hβ]; ring
    linarith
  · have h1 : R * r / n * (μ : ℝ) ≤ R * r / n * (5 / 100 * y) := by gcongr
    rw [hβ] at h1
    linarith
  · have h3 : (0 : ℝ) < H := (Nat.cast_nonneg M₁).trans_lt hH
    have h4 : κ * r / n * H * (49 / 1000 * y) ≤ κ * r / n * H * C := by gcongr; linarith
    have h5 : κ * r / n * H * (49 / 1000 * y) = 49 / 1000 * (θ * z) * H := by
      rw [hye, hz]; field_simp
    have h6 : (1 + 1 / 2) * (θ * Mu) * H ≤ (1 + 1 / 2) * (25 / 1000 * (θ * z)) * H := by gcongr
    have h7 : 0 < θ * z * H := by positivity
    linarith
  · push_cast
    have h1 : (3 * (h : ℝ) + 2 * μ + 2) * r' ≤
        (3 * (1 / 100 * y) + 2 * (5 / 100 * y) + 2) * (101 / 100 * (R * r)) := by gcongr
    have h2 : 99 / 100 * n * (1 / 2 * (74 / 100 * (θ * r))) ≤
        ((n : ℝ) - x) * ((1 - 1 / 2) * (θ * d₀)) := by
      have h4 : 99 / 100 * (n : ℝ) ≤ n - x := by linarith
      have h6 : 0 ≤ (n : ℝ) - x := by linarith
      have h5 : (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
      calc 99 / 100 * n * (1 / 2 * (74 / 100 * (θ * r))) ≤
          (n - x) * (1 / 2 * (74 / 100 * (θ * r))) := by gcongr
        _ ≤ (n - x) * ((1 - 1 / 2) * (θ * d₀)) := by
            rw [← h5]; gcongr
    have h3 : (3 * (1 / 100 * y) + 2 * (5 / 100 * y) + 2) ≤ 14 / 100 * y := by linarith
    have h4 : (3 * (1 / 100 * y) + 2 * (5 / 100 * y) + 2) * (101 / 100 * (R * r)) ≤
        14 / 100 * y * (101 / 100 * (R * r)) := by gcongr
    have h5 : 14 / 100 * y * (101 / 100 * (R * r)) = 1414 / 10000 * (θ * n * r) := by
      rw [← hyR]; ring
    have h6 : 99 / 100 * n * (1 / 2 * (74 / 100 * (θ * r))) = 3663 / 10000 * (θ * n * r) := by ring
    have h7 : 0 ≤ θ * n * r := by positivity
    linarith

open Classical in
/- The pool contains many of the helpful pairs. -/
private theorem wide_pool {n h b T : ℕ} {y e : ℝ} {X : Finset (Fin n)} {E F : Finset (Sym2 (Fin n))}
    (hE : (#{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ E} : ℝ) ≤ e)
    (hF : ∀ e ∈ F, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∉ X) (hy : 0 ≤ y) (hT : (T : ℝ) + e ≤ 2 / 10 ^ 5 * y ^ 2)
    (h1 : 9 / 1000 * y ≤ h) (h2 : (b : ℝ) ≤ 2 / 10 ^ 5 * y ^ 2) (h3 : h * h ≤ 2 * #F) :
    b + T ≤ #(F ∩ E) := by
  have h4 : #F ≤ #(F ∩ E) + #{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ E} := by
    refine (card_le_card fun f hf => ?_).trans (card_union_le _ _)
    by_cases h : f ∈ E
    · exact mem_union_left _ (mem_inter.mpr ⟨hf, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (hF f hf).1, (hF f hf).2, h⟩)
  have h5 : (h : ℝ) * h ≤ 2 * #F := by exact_mod_cast h3
  have h6 : 9 / 1000 * y * (9 / 1000 * y) ≤ h * h := by gcongr
  have h7 : (#F : ℝ) ≤ #(F ∩ E) + #{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ E} := by
    exact_mod_cast h4
  have h8 : 0 ≤ y ^ 2 := by positivity
  have h9 : 9 / 1000 * y * (9 / 1000 * y) = 81 / 10 ^ 6 * y ^ 2 := by ring
  rw [h9] at h6
  have h10 : (b : ℝ) + T ≤ #(F ∩ E) := by linarith
  exact_mod_cast h10

open Classical in
/- The merging process for one stage. -/
private theorem wide_stage_data {n a : ℕ} {r η Λ θ lam R κ δ e : ℝ} {X : Finset (Fin n)}
    {Ea E : Finset (Sym2 (Fin n))} {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)}
    (hη : 0 < η) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hlam : lam = 4 / (κ / (100 * R) * η)) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ : δ = θ / (1000 * R)) (hθ2 : 3 * θ * Real.exp (2 * lam) * Λ ≤ 1 / η) (r1 : 100 ≤ r)
    (rQ : 2 * R ≤ r) (r2 : 100 ≤ θ * (κ / (100 * R)) * r)
    (r3 : 1000 * Real.log (5 * r) ≤ θ * (κ / (100 * R)) * r) (hy : 10 ^ 6 ≤ θ * n / R)
    (hrΛ : Λ * η ≤ r) (hr : η * Real.log n ≤ r) (ha : (a : ℝ) ≤ Λ * r)
    (hX : (#X : ℝ) ≤ n / 100) (hS : IsWide n Ea X r R κ δ)
    (fix : ∀ i < a, ∀ x, σ i x ≠ x) (sq : ∀ i < a, ∀ x, σ i (σ i x) ≠ x)
    (dis : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j)
    (offEa : ∀ i < a, ∀ x, s(x, σ i x) ∉ Ea) (offE : ∀ i < a, ∀ x, s(x, σ i x) ∉ E)
    (cyc : ∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x)
    (act : ∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X) (sep : Disjoint Ea E)
    (hE : (#{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ E} : ℝ) ≤ e)
    (hexc : ∀ i < a, ∀ v ∉ X,
      (#{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} : ℝ) ≤ r / 4)
    (hload : ∀ v ∉ X, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
      if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤ κ / (100 * R) * r)
    (hT : ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) + e ≤ 2 / 10 ^ 5 * (θ * n / R) ^ 2) :
    ∃ g κ' : ℝ, ∃ m M₁ μ h b : ℕ, 1 / 10 ^ 5 * (θ * n / R) ^ 2 ≤ b ∧
      ReserveData Ea E σ Ds X lam g κ' (R * r / n) (δ * r) a m M₁ μ h b := by
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨r', d₀, d, m, M₁, μ, h, b, Mu, g, c, q1, q2, q3, q4, q5, q6, q7, q9, q10, q11, q12,
    q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24⟩ := wide_numerics₃ hη hΛ hR hκ0 hκ1
    hlam hθ0 hθ1 hδ hθ2 r1 rQ r2 r3 hy hrΛ hr ha hX
  have hXc : (#Xᶜ : ℝ) = n - #X := by
    have := card_add_card_compl X
    rw [Fintype.card_fin] at this
    have h6 : (#X : ℝ) + #Xᶜ = n := by exact_mod_cast this
    linarith
  have hpool : ∀ F : Finset (Sym2 (Fin n)), h * h ≤ 2 * #F →
      (∀ e ∈ F, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∉ X) → b + ∑ i ∈ range a, #(Ds i) ≤ #(F ∩ E) :=
    fun F h1 h2 => wide_pool hE h2 (by linarith) hT q9 q12 h1
  have htotal : b + ∑ i ∈ range a, #(Ds i) ≤ #E := by
    refine (hpool _ (card_pairs_off (X := X) (h := h) ?_) fun e he =>
      (mem_filter.mp he).2).trans (card_le_card inter_subset_right)
    rw [← hXc] at q10
    exact_mod_cast q10
  refine ⟨g, (1 + 1 / 2) * (θ * Mu), m, M₁, μ, h, b, q11, ?_⟩
  refine reserveData_of_sparse (lD := ⌊κ / (100 * R) * r⌋₊) fix sq dis offEa offE cyc act hS.up
    (by positivity) (by positivity) sep q13 q14 (fun H C hH hC => ?_) hpool htotal hlam0 hθ0 hθ1
    (by norm_num) (by norm_num) q2 q1 q3 q4 (fun v => ?_) (fun i hi v hv => ?_) (fun v hv => ?_)
    q5 q16 ?_ q18 q19 q20 q21 q22 q23 q24
  · obtain ⟨h1, h2, h3⟩ := q15 #H #C (by exact_mod_cast hH) (by exact_mod_cast hC)
    exact h3.trans_le (hS.large H C h1 h2)
  · have h1 := (hS.hi v).trans q6
    exact_mod_cast h1
  · have h1 := hS.lo v hv
    have h2 := hexc i hi v hv
    have h3 : #{p | s(v, p) ∈ Ea} ≤ #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X} +
        #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      have h4 := (mem_filter.mp hp).2
      rw [mem_union, mem_filter, mem_filter]
      by_cases h5 : p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X
      · exact .inl ⟨mem_univ _, h4, h5⟩
      · exact .inr ⟨mem_univ _, h4, h5⟩
    have h4 : (#{p | s(v, p) ∈ Ea} : ℝ) ≤
        #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X} +
        #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} := by exact_mod_cast h3
    have h5 : (d₀ : ℝ) ≤ #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X} := by linarith
    exact_mod_cast h5
  · exact Nat.le_floor (hload v hv)
  · have h1 := Nat.floor_le (show 0 ≤ κ / (100 * R) * r by positivity)
    linarith

/- The probability bound for a merging process. -/
private theorem ReserveData.pr_le_exp {n : ℕ} (hn : 3 ≤ n) {Ea E : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {X : Finset (Fin n)}
    {lam g κ β τ₀ w z K : ℝ} {a m M μ h b : ℕ}
    (R : ReserveData Ea E σ Ds X lam g κ β τ₀ a m M μ h b) (hw0 : 0 ≤ w) (hwn : w ≤ n)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hK : K = Real.log (4 / z) + 1) (hE : (#E : ℝ) ≤ n ^ 2)
    (hb : z * n ^ 2 ≤ b)
    (hT : ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) * K ≤ z * n * w / 4) :
    pr E (w / n) (fun S => ¬ ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < a, IsFullCycle (τ i)) ∧
      (∀ i < a, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ S) ∧
      ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y) ≤
      Real.exp (-(z / 2 * n * w)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ₀ : (1 : ℝ) ≤ 4 / z := by rw [le_div_iff₀ hz0]; linarith
  refine (R.pr_no_cycles_le hn (ρ := w / n) (θ := 4 / z) (by positivity)
    ((div_le_one hn0).mpr hwn) hθ₀).trans ?_
  obtain ⟨T, hTe⟩ : ∃ T, T = ∑ i ∈ range a, #(Ds i) := ⟨_, rfl⟩
  rw [← hTe] at hT ⊢
  have h1 : (T : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have h2 : (4 / z) ^ T = Real.exp (T * Real.log (4 / z)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h3 : w / n * #E / (4 / z) ≤ z * n * w / 4 := by
    calc w / n * #E / (4 / z) ≤ w / n * n ^ 2 / (4 / z) := by gcongr
      _ = _ := by field_simp
  have h4 : z * n * w ≤ w / n * b := by
    calc z * n * w = w / n * (z * n ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  calc (T : ℝ) * ((4 / z) ^ T * Real.exp (w / n * #E / (4 / z) - w / n * b)) ≤
      Real.exp T * (Real.exp (T * Real.log (4 / z)) *
        Real.exp (w / n * #E / (4 / z) - w / n * b)) := by rw [h2]; gcongr
    _ = Real.exp (T * K + (w / n * #E / (4 / z) - w / n * b)) := by
        rw [← Real.exp_add, ← Real.exp_add, hK]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        linarith

open Classical in
/-- Under the stated wide-reserve, family and scale bounds, for sufficiently large `n` closing
pairs of density `w / n` fail to give the prescribed packing with probability at most
`exp (-c₁ n w)`. -/
theorem pr_wide_stage (η Λ R κ : ℝ) (hη : 0 < η) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ δ c₁ C₁ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧
    0 < c₁ ∧ 0 < C₁ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ (a : ℕ) (r w : ℝ) (X : Finset (Fin n))
      (Ea E : Finset (Sym2 (Fin n))) (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)),
      η * Real.log n ≤ r → r ≤ Real.log n ^ 80 → (a : ℝ) ≤ Λ * r → (#X : ℝ) ≤ n / 100 →
      IsWide n Ea X r R κ δ → (∀ i < a, ∀ x, σ i x ≠ x) → (∀ i < a, ∀ x, σ i (σ i x) ≠ x) →
      (∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) →
      (∀ i < a, ∀ x, s(x, σ i x) ∉ Ea) → (∀ i < a, ∀ x, s(x, σ i x) ∉ E) →
      (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) →
      (∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X) → Disjoint Ea E → (#E : ℝ) ≤ n ^ 2 →
      (#{e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ x ∈ e, x ∉ X) ∧ e ∉ E} : ℝ) ≤ n * Real.log n ^ 80 →
      (∀ i < a, ∀ v ∉ X, (#{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} : ℝ) ≤
        r / 4) →
      (∀ v ∉ X, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤ κ / (100 * R) * r) →
      ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) ≤ 17 * n * √(Λ * r) + Λ * r → C₁ * √r ≤ w → w ≤ n →
      pr E (w / n) (fun S => ¬ ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < a, IsFullCycle (τ i)) ∧
        (∀ i < a, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ S) ∧
        ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y) ≤
        Real.exp (-(c₁ * n * w)) := by
  have hR0 : 0 < R := by linarith
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 4 / (κ / (100 * R) * η) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (Real.exp (-(2 * lam)) / (3 * Λ * η)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact min_le_left _ _
  have hθ2 : 3 * θ * Real.exp (2 * lam) * Λ ≤ 1 / η := by
    have h1 : θ ≤ Real.exp (-(2 * lam)) / (3 * Λ * η) := by rw [hθ]; exact min_le_right _ _
    calc 3 * θ * Real.exp (2 * lam) * Λ ≤
        3 * (Real.exp (-(2 * lam)) / (3 * Λ * η)) * Real.exp (2 * lam) * Λ := by gcongr
      _ = 1 / η * (Real.exp (-(2 * lam)) * Real.exp (2 * lam)) := by field_simp
      _ = 1 / η := by rw [← Real.exp_add]; simp
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / 10 ^ 5 * (θ / R) ^ 2 := ⟨_, rfl⟩
  have hθR : θ / R ≤ 1 := by rw [div_le_one hR0]; linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by
    have : (θ / R) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hθR
    rw [hz]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = Real.log (4 / z) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have : 0 ≤ Real.log (4 / z) := Real.log_nonneg (by rw [le_div_iff₀ hz0]; linarith)
    linarith
  refine ⟨θ / (1000 * R), z / 2, 72 * (K * Λ) / z,
    by positivity, ?_, by positivity, by positivity, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (wide_numerics₁ (ζ := θ * (κ / (100 * R)))
    (Q := 2 * R) (by positivity))
  have hpoly : ∀ᶠ n : ℕ in Filter.atTop, 19 * Λ * Real.log n ^ 80 ≤ 2 * z * n := by
    have h1 := ((Real.isLittleO_pow_log_id_atTop (n := 80)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show 0 < 2 * z / (19 * Λ) by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with n h2 hn
    have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    simp only [Function.comp_apply, id] at h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
    calc 19 * Λ * Real.log n ^ 80 ≤ 19 * Λ * (2 * z / (19 * Λ) * n) := by gcongr
      _ = 2 * z * n := by field_simp
  filter_upwards [hpoly, hlog.eventually_ge_atTop (R₀ / η), hlog.eventually_ge_atTop Λ,
    hlog.eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 ^ 6 * R / θ),
    Filter.eventually_ge_atTop 100] with n n1 n2 n3 n4 n5 hn a r w X Ea E σ Ds hr hrl ha hX hS
    fix sq dis offEa offE cyc act sep hEc hE hexc hload hT hw hwn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨r1, rQ, r2, r3, r4⟩ := hR₀ r (by rw [div_le_iff₀ hη] at n2; linarith)
  have hy : 10 ^ 6 ≤ θ * n / R := by
    rw [div_le_iff₀ hθ0] at n5; rw [le_div_iff₀ hR0]; linarith
  have hr0 : 0 < r := by linarith
  have hrΛ : Λ * η ≤ r := by
    calc Λ * η ≤ Real.log n * η := by gcongr
      _ = η * Real.log n := mul_comm _ _
      _ ≤ r := hr
  have hl80 : 0 ≤ Real.log n ^ 80 := by positivity
  have hrn : r ≤ n := by
    have h2 : 2 * z * (n : ℝ) ≤ 19 * n := by nlinarith
    have h3 : 1 * Real.log n ^ 80 ≤ Λ * Real.log n ^ 80 := by gcongr
    linarith
  obtain ⟨hT1, hT2⟩ := sparse_arcs hΛ (by linarith) hrn hT
  have hy2 : 2 / 10 ^ 5 * (θ * n / R) ^ 2 = 2 * z * n * n := by rw [hz]; ring
  have hTe : ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) + n * Real.log n ^ 80 ≤
      2 / 10 ^ 5 * (θ * n / R) ^ 2 := by
    rw [hy2]
    have h1 : 18 * Λ * n * r ≤ 18 * Λ * n * Real.log n ^ 80 := by gcongr
    have h2 : (n : ℝ) * (1 * Real.log n ^ 80) ≤ n * (Λ * Real.log n ^ 80) := by gcongr
    have h3 : 19 * Λ * Real.log n ^ 80 * n ≤ 2 * z * n * n := by gcongr
    linarith
  obtain ⟨g, κ', m, M₁, μ, h, b, hb, RD⟩ := wide_stage_data hη hΛ hR hκ0 hκ1 hlam hθ0 hθ1 rfl hθ2 r1
    rQ r2 r3 hy hrΛ hr ha hX hS fix sq dis offEa offE cyc act sep hE hexc hload hTe
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  refine RD.pr_le_exp (by omega) hw0 hwn hz0 hz1 hK hEc
    (le_trans (le_of_eq (by rw [hz]; ring)) hb) ?_
  have h6 : 72 * (K * Λ) * √r ≤ z * w := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hz0] at hw
    linarith
  calc ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) * K ≤ 18 * Λ * n * √r * K := by gcongr
    _ = n / 4 * (72 * (K * Λ) * √r) := by ring
    _ ≤ n / 4 * (z * w) := by gcongr
    _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
