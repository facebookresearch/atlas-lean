/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LateRegular

import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseStage
import Mathlib.Tactic

/-!
# Parameters for the deterministic stages
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset Filter

/- Linear growth dominates the local and global errors in the thinning step. -/
private theorem eventually_thin_size {θ ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 0 < ρ)
    (hp1 : ρ ≤ 1) :
    ∀ᶠ R : ℝ in atTop, ∀ n r : ℕ, 10000 ≤ θ * n → (r : ℝ) ≤ 2 * R → ThinSize n r θ ρ R := by
  let y := ρ * θ ^ 2 / 20000
  let u := (ρ * (ρ * θ) * θ / 10 ^ 8) ^ 2 / (8 * ρ)
  have hy : 0 < y := by unfold y; positivity
  have hu : 0 < u := by unfold u; positivity
  have h1 := (tendsto_id.const_mul_atTop (mul_pos hp hθ)).eventually_ge_atTop 10000
  have h2 := (tendsto_id.const_mul_atTop hu).eventually_ge_atTop 8
  have h3 := Real.isLittleO_log_id_atTop.bound (show 0 < y / 2 by positivity)
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3,
    (tendsto_id.const_mul_atTop hy).eventually_ge_atTop (2 * Real.log 80)]
      with R hR hd hg hh h4 n r hn hr
  change 10000 ≤ ρ * θ * R at hd
  change 8 ≤ u * R at hg
  change 2 * Real.log 80 ≤ y * R at h4
  have hr0 : 0 < R := by linarith
  have hn0 : 0 < n := by by_contra! h; obtain rfl := Nat.eq_zero_of_le_zero h; norm_num at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  refine ⟨hr0, hn0, hθ, hθ1, hp, hp1, hn, by linarith, hr, ?_, ?_⟩
  · have h5 : Real.log R ≤ y / 2 * R := by
      simpa only [id_eq, Real.norm_of_nonneg (Real.log_nonneg hR),
        Real.norm_of_nonneg hr0.le] using hh
    have he : (ρ * (θ * R) / 50) ^ 2 / (4 * (ρ * (2 * R))) = y * R := by
      unfold y; field_simp; ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc 16 * ((r : ℝ) * 2 + 1) ≤ 80 * R := by linarith
      _ = Real.exp (Real.log 80 + Real.log R) := by
        rw [Real.exp_add, Real.exp_log hr0, Real.exp_log (by norm_num : (0 : ℝ) < 80)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hn' : (0 : ℝ) < n := by linarith
    have he : (ρ * (ρ * (θ * R)) * (θ * n) / 10 ^ 8) ^ 2 / (4 * (ρ * (n * (2 * R)))) =
        u * R * n := by unfold u; field_simp; ring
    rw [he]; nlinarith

/- Integer parameters rounding the minimum degree and pivot-set sizes. -/
private theorem pivot_size_of_growth {n r : ℕ} {θ ρ R lam g c : ℝ} (ht : ThinSize n r θ ρ R)
    (hlam : 0 < lam) (hr : 0 < r) (hR : 1000 ≤ R) (hc : 4 * c ≤ θ * R / 10 ^ 6)
    (h1 : Real.exp (3 * θ * Real.exp (2 * lam)) ≤ g * (1 - 12 * (3 * r) * Real.exp (-c)))
    (h2 : 12 * (3 * (r : ℝ)) * Real.exp (-c) < 1)
    (h3 : 8 * ((r : ℝ) * (3 * r) + 1) * Real.exp (-c) ≤ 1) :
    ∃ d m s : ℕ, PivotSize n r d m s R θ ρ lam g c := by
  have hθ := ht.th0
  have hR0 := ht.pos
  have hN := ht.N
  have hD := ht.d
  have hD' : 10000 ≤ θ * R := hD.trans (mul_le_of_le_one_left (by positivity) ht.p1)
  let d := ⌈R / 3⌉₊
  let m := ⌈θ * R / 4⌉₊
  let s := ⌈θ * n / 10⌉₊
  have d₀ : R / 3 ≤ d := Nat.le_ceil _
  have d₁ : (d : ℝ) ≤ R / 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have d₂ : θ * (R / 3) ≤ θ * d := by gcongr
  have m₀ : θ * R / 4 ≤ m := Nat.le_ceil _
  have m₁ : (m : ℝ) ≤ θ * R / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have s₀ : θ * n / 10 ≤ s := Nat.le_ceil _
  have s₁ : (s : ℝ) ≤ θ * n / 10 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have dpos : (0 : ℝ) < d := by linarith
  refine ⟨d, m, s, ht, hlam, by exact_mod_cast dpos, hr, by linarith, by linarith,
    by linarith, h3, m₀, by linarith, s₀, ?_, h1, h2⟩
  calc (s : ℝ) * r ≤ (θ * n / 10 + 1) * (2 * R) := by gcongr; exact ht.rR
    _ ≤ ((n : ℝ) - n / 100) * ((1 - 1 / 10) * (θ * (R / 3))) := by
      linarith [mul_le_mul_of_nonneg_right hN hR0.le]
    _ ≤ _ := by
      have hne : 0 ≤ (n : ℝ) - n / 100 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d₂ (by norm_num)) hne

private theorem eventually_few_designations {ξ : ℝ} (hx : 0 < ξ) :
    ∀ᶠ R : ℝ in atTop, ∀ n a : ℕ, R ≤ n → (a : ℝ) ≤ R → 16 * n * √a + a < ξ * R * n := by
  have h1 : Tendsto (fun R : ℝ => ξ * √R) atTop atTop := Real.tendsto_sqrt_atTop.const_mul_atTop hx
  filter_upwards [h1.eventually_ge_atTop 18, eventually_ge_atTop 1] with R hR hr n a hn ha
  have hsq : 1 ≤ √R := Real.one_le_sqrt.mpr hr
  have h2 : 18 * √R ≤ ξ * R := by
    calc 18 * √R ≤ ξ * √R * √R := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)
      _ = ξ * R := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  have h3 : (0 : ℝ) < n := by linarith
  calc 16 * n * √a + a ≤ 16 * n * √R + (n : ℝ) := by
        gcongr; exact Nat.cast_le (α := ℝ) |>.mp (ha.trans hn)
    _ < ξ * R * n := by nlinarith [mul_le_mul_of_nonneg_right h2 h3.le,
      mul_le_mul_of_nonneg_left hsq h3.le]

/-- For each `η > 0` there is a pivot parameter `0 < θ ≤ 1` for which all `0 < ρ ≤ 1` and `ξ > 0`
eventually admit the late-stage bounds at the specified scales. -/
theorem exists_late_parameters {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ ρ ξ : ℝ, 0 < ρ → ρ ≤ 1 → 0 < ξ →
      ∀ᶠ n : ℕ in atTop, ∀ (R : ℝ) (a : ℕ) (G Ea E : Finset (Sym2 (Fin n))) (X : Finset (Fin n)),
      η * Real.log n ≤ R → R ≤ n → (a : ℝ) ≤ 55 / 100 * R → LateCuts Ea R θ ρ →
      HitsTests G Ea E (2 * ρ * R * n) ((θ * n) ^ 2 / 10 ^ 5) (ξ * R * n) →
      (∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 101 / 100 * R) →
      (∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea}) → Disjoint Ea E → Ea ∪ E ⊆ G →
      LateReserve G Ea E X a R := by
  let lam := 200 * (400 / η)
  have hlam : 0 < lam := by unfold lam; positivity
  let θ := min 1 ((400 / η / 400) / (3 * Real.exp (2 * lam)))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : 3 * θ * Real.exp (2 * lam) * 1 ≤ 400 / η / 400 := by
    have h := (le_div_iff₀ (by positivity : 0 < 3 * Real.exp (2 * lam))).mp
      (show θ ≤ (400 / η / 400) / (3 * Real.exp (2 * lam)) from min_le_right _ _)
    linarith
  refine ⟨θ, hθ, hθ1, fun ρ ξ hp hp1 hx => ?_⟩
  have hθ' : 0 < θ / 10 := by positivity
  have hR : ∀ᶠ R : ℝ in atTop, ∀ (n a : ℕ) (G Ea E : Finset (Sym2 (Fin n))) (X : Finset (Fin n)),
      0 < n → 10000 ≤ θ * n → η * Real.log n ≤ R → R ≤ n → (a : ℝ) ≤ 55 / 100 * R →
      LateCuts Ea R θ ρ → HitsTests G Ea E (2 * ρ * R * n) ((θ * n) ^ 2 / 10 ^ 5) (ξ * R * n) →
      (∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 101 / 100 * R) →
      (∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea}) → Disjoint Ea E → Ea ∪ E ⊆ G →
      LateReserve G Ea E X a R := by
    filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop η,
      eventually_thin_size hθ hθ1 hp hp1, eventually_few_designations hx,
      eventually_few_designations (show 0 < θ / (4 * 10 ^ 8) by positivity),
      sparse_numerics₁ hθ'] with R hr hηR ht hz hf hnum n a G Ea E X
      hn hnθ hl hRn ha hcut hhit hmax hmin hd hsub
    let r := ⌈101 / 100 * R⌉₊
    let c := 5 * Real.log (5 * R)
    have hR0 : 0 < R := by linarith
    have r1 : 101 / 100 * R ≤ r := Nat.le_ceil _
    have r2 : (r : ℝ) ≤ 101 / 100 * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have r0 : (0 : ℝ) < r := by linarith
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := sparse_growth (r' := r) (c := c) hn hη rfl hl
      (by linarith : (a : ℝ) ≤ 1 * R) (by linarith) (by norm_num) (by linarith) (by linarith)
      rfl (by positivity) hθ2
    have hc : 4 * c ≤ θ * R / 10 ^ 6 := by unfold c; linarith [hnum.2.2.1]
    obtain ⟨d, m, s, hs⟩ := pivot_size_of_growth (ht n r hnθ (by linarith)) hlam
      (by exact_mod_cast r0) hr hc g2 g3 g4
    refine ⟨⟨r, d, m, s, θ, ρ, lam, g, c, _, hs, hcut, hhit, fun v => ?_, hmin, g1,
      ?_, hr, ha, hz n a hRn (by linarith), ?_⟩, hd, hsub⟩
    · exact Nat.cast_le (α := ℝ) |>.mp ((hmax v).trans r1)
    · have he : lam * (R / 20000) = 400 / η * (R / 100) := by unfold lam; ring
      rw [he]; exact g5
    · linarith [hf n a hRn (by linarith)]
  obtain ⟨M, hM⟩ := eventually_atTop.mp hR
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hη
  filter_upwards [hL.eventually_ge_atTop M, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hθ).eventually_ge_atTop 10000]
    with n hn hn1 hnθ R a G Ea E X h1
  exact hM R (hn.trans h1) n a G Ea E X hn1 hnθ h1

end MathlibExt.GraphTheory.HamiltonCyclePacking
