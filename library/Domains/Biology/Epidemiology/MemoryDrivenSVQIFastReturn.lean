/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQI
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Endemic stability for fast return in the memory-driven SVQI system

Proves local asymptotic stability and uniqueness of the endemic equilibrium in the fast-return
regime via a weighted quadratic neighborhood on the delayed window.

## References

* [M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination shape
  epidemic waves: a bifurcation approach in mathematical epidemiology*
  (Section 5, Theorem 6)][bouziane2026delay].
-/

open Set Filter Real
open scoped Topology
open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open MathlibExt.Dynamics.DelayEquilibriumStability

namespace WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted

private abbrev rates (P : Params) (d q : ℝ) : Params := { P with δ := d, q₂ := q }
private abbrev total (x : Fin 4 → ℝ) := x 0 + x 1 + x 2 + x 3

private lemma admissible {P : Params} (hP : P.Admissible) {d q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    (rates P d q).Admissible := { hP with δ_pos := hd, q₂_pos := hq }

private lemma balances {P : Params} {x : Fin 4 → ℝ} (hx : IsEndemicEquilibrium P x) :
    P.b = P.μ * total x + P.γ * x 3 ∧ P.β * (x 0 + P.σ * x 2) = P.γ + P.μ ∧
    (P.ρ + P.μ) * x 1 = P.q₂ * x 3 * x 0 + P.lam * x 2 ∧
    (P.δ / (1 + P.α * x 3) + P.σ * P.β * x 3 + P.lam + P.μ) * x 2 = P.q₁ * x 3 * x 0 := by
  have he : field P (x 3) x = 0 := hx.1
  have hs := field_sum P (x 3) x
  rw [he] at hs
  have hv := congrFun he 1
  have hq := congrFun he 2
  have hi := congrFun he 3
  simp only [field, Matrix.cons_val, Pi.zero_apply] at hv hq hi
  simp only [Pi.zero_apply, zero_add] at hs
  have hc : (P.β * (x 0 + P.σ * x 2) - (P.γ + P.μ)) * x 3 = 0 := by linear_combination hi
  exact ⟨by dsimp [total]; linarith, sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hx.2.ne'),
    by linarith, by linear_combination -hq⟩

-- Uniform bounds for the equilibria, including their distance from zero prevalence.
private lemma equilibrium_bounds {P : Params} (hP : P.Admissible) (hR : 1 < reproductionNumber P) :
    ∃ B ≥ 1, ∃ a > 0, ∀ d q : ℝ, 0 < d → 0 < q → q ≤ 1 → ∀ x,
      IsEndemicEquilibrium (rates P d q) x →
        (∀ j, 0 < x j ∧ x j ≤ B) ∧ d * x 2 ≤ B ∧ a ≤ x 3 := by
  let L := P.b / P.μ
  let C := P.q₁ * L / (P.lam + P.μ)
  let D := (L + P.lam * C) / (P.ρ + P.μ)
  let H := P.μ * (C + D + 1) + P.γ
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hγ := hP.γ_pos
  have hρ := hP.ρ_pos
  have hl := hP.lam_pos
  have hα := hP.α_pos
  have hb := hP.b_pos
  have h₁ := hP.q₁_pos
  have hL : 0 < L := div_pos hb hμ
  have hC : 0 < C := div_pos (mul_pos h₁ hL) (add_pos hl hμ)
  have hD : 0 < D := div_pos (by positivity) (add_pos hρ hμ)
  have hH : 0 < H := by dsimp [H]; positivity
  have hgap : 0 < P.b - P.μ * ((P.γ + P.μ) / P.β) := by
    rw [reproductionNumber, lt_div_iff₀ (mul_pos hμ (add_pos hγ hμ))] at hR
    rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hβ]; linarith
  refine ⟨max 1 (max L (P.q₁ * L * L * (1 + P.α * L))), le_max_left ..,
    (P.b - P.μ * ((P.γ + P.μ) / P.β)) / H, div_pos hgap hH, ?_⟩
  intro d q hd hq hq₁ x hx
  have hp := admissible hP hd hq
  have pos (j) : 0 < x j := by
    rw [eq_endemicState hp hx.1 hx.2]; exact endemicState_pos hp hx.2 j
  obtain ⟨hs, hi, hv, hz⟩ := balances hx
  change P.b = P.μ * total x + P.γ * x 3 at hs
  change P.β * (x 0 + P.σ * x 2) = P.γ + P.μ at hi
  change (P.ρ + P.μ) * x 1 = q * x 3 * x 0 + P.lam * x 2 at hv
  change (d / (1 + P.α * x 3) + P.σ * P.β * x 3 + P.lam + P.μ) * x 2 = _ at hz
  change _ = P.q₁ * x 3 * x 0 at hz
  have bound (j : Fin 4) : x j ≤ L := by
    apply le_trans (b := total x)
    · fin_cases j <;> dsimp [total] <;> linarith [pos 0, pos 1, pos 2, pos 3]
    · rw [le_div_iff₀ hμ]; nlinarith [mul_pos hγ (pos 3)]
  have hm : 0 < 1 + P.α * x 3 := by nlinarith [mul_pos hα (pos 3)]
  have hσ := hP.σ_nonneg
  have hz₁ : d / (1 + P.α * x 3) * x 2 ≤ P.q₁ * x 3 * x 0 := by
    nlinarith only [hz, mul_nonneg (mul_nonneg (mul_nonneg hσ hβ.le) (pos 3).le) (pos 2).le,
      mul_pos hl (pos 2), mul_pos hμ (pos 2)]
  have hz₂ : (P.lam + P.μ) * x 2 ≤ P.q₁ * x 3 * x 0 := by
    nlinarith only [hz, mul_nonneg (mul_nonneg (mul_nonneg hσ hβ.le) (pos 3).le) (pos 2).le,
      mul_pos (div_pos hd hm) (pos 2)]
  have hzC : x 2 ≤ C * x 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos hl hμ)]
    nlinarith only [hz₂, mul_le_mul_of_nonneg_left (bound 0) (mul_pos h₁ (pos 3)).le]
  have hvD : x 1 ≤ D * x 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos hρ hμ)]
    nlinarith only [hv, mul_le_mul_of_nonneg_left hzC hl.le,
      mul_le_mul_of_nonneg_right (mul_le_mul hq₁ (bound 0) (pos 0).le zero_le_one) (pos 3).le]
  have hS : x 0 ≤ (P.γ + P.μ) / P.β := by
    rw [le_div_iff₀ hβ]; nlinarith only [hi, mul_nonneg hβ.le (mul_nonneg hσ (pos 2).le)]
  refine ⟨fun j => ⟨pos j, (bound j).trans ((le_max_left ..).trans (le_max_right ..))⟩, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm] at hz₁
    refine hz₁.trans ((?_ : _ ≤ P.q₁ * L * L * (1 + P.α * L)).trans
      ((le_max_right ..).trans (le_max_right ..)))
    gcongr <;> first | exact (pos _).le | apply bound
  · rw [div_le_iff₀ hH]; dsimp [H, total] at *
    linarith only [hs, mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS hvD) hzC) hμ.le]

private abbrev nDiff (x y : Fin 4 → ℝ) := total y - total x
private abbrev inc (x y : Fin 4 → ℝ) (j : Fin 4) := y j - x j
private def core (w : ℝ) (x y : Fin 4 → ℝ) := nDiff x y ^ 2 + w * inc x y 3 ^ 2

-- For each point in the box the delay enters through just one scalar product.
private lemma input_bounds {P : Params} (hP : P.Admissible) {B K : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ L > 0, ∀ {x y : Fin 4 → ℝ} {m d r : ℝ}, 0 ≤ r →
      (∀ j, 0 < x j ∧ x j ≤ B) → d * x 2 ≤ B → 0 < d → 0 ≤ m → m ≤ B + 1 →
      |nDiff x y| ≤ r → |inc x y 3| ≤ K * r → |inc x y 1| ≤ r → |inc x y 2| ≤ r →
      |m - x 3| ≤ 2 * K * r →
      let U := m * inc x y 0 + (m - x 3) * x 0
      |U| ≤ L * r ∧
        |P.q₁ * U + (d * x 2 * P.α / ((1 + P.α * m) * (1 + P.α * x 3))) * (m - x 3) -
          P.σ * P.β * x 2 * inc x y 3| ≤ L * r := by
  let J := (B + 1) * (3 + K) + 2 * K * B
  let Z := P.q₁ * J + B * P.α * (2 * K) + P.σ * P.β * B * K
  have hB₀ : 0 < B := by linarith
  have hK₀ : 0 < K := by linarith
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨max J Z, hJ.trans_le (le_max_left ..), ?_⟩
  intro x y m d r hr hx hdx hd hm hmB hn hi hv hz hmem U
  have hS : |inc x y 0| ≤ (3 + K) * r := by
    have hid : inc x y 0 = nDiff x y - inc x y 3 - inc x y 1 - inc x y 2 := by
      dsimp [nDiff, total, inc]; ring
    rw [hid]; calc
      _ ≤ |nDiff x y| + |inc x y 3| + |inc x y 1| + |inc x y 2| := by
        grw [abs_sub, abs_sub, abs_sub]
      _ ≤ _ := by linarith
  have hU : |U| ≤ J * r := by
    dsimp [U]
    grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg hm, abs_of_pos (hx 0).1]
    calc
      _ ≤ (B + 1) * ((3 + K) * r) + (2 * K * r) * B := by
        gcongr <;> first | exact (hx _).2 | exact (hx _).1.le
      _ = _ := by dsimp [J]; ring
  have hα := hP.α_pos
  have h₁ := hP.q₁_pos
  have hσ := hP.σ_nonneg
  have hβ := hP.β_pos
  have hden : 1 ≤ (1 + P.α * m) * (1 + P.α * x 3) := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
         _ ≤ _ := by gcongr <;> nlinarith [mul_nonneg hα.le hm, mul_pos hα (hx 3).1]
  have hcoef : d * x 2 * P.α / ((1 + P.α * m) * (1 + P.α * x 3)) ≤ B * P.α := by
    apply le_trans (div_le_self (by positivity [ (hx 2).1 ]) hden)
    gcongr
  refine ⟨hU.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr), ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right J Z) hr)
  grw [abs_sub, abs_add_le, abs_mul, abs_mul, abs_mul (P.σ * P.β * x 2)]
  rw [abs_of_pos h₁, abs_of_nonneg (show 0 ≤ d * x 2 * P.α / _ by positivity [ (hx 2).1 ]),
    abs_of_nonneg (show 0 ≤ P.σ * P.β * x 2 by positivity [ (hx 2).1 ])]
  calc
    _ ≤ P.q₁ * (J * r) + (B * P.α) * (2 * K * r) + P.σ * P.β * B * (K * r) := by
      gcongr; exact (hx _).2
    _ = _ := by dsimp [Z]; ring

-- Subtract the equilibrium equations before estimating the large return term.
private lemma difference_field {P : Params} {x : Fin 4 → ℝ} (hx : IsEndemicEquilibrium P x)
    (m : ℝ) (y : Fin 4 → ℝ) (hm : 1 + P.α * m ≠ 0) (hxden : 1 + P.α * x 3 ≠ 0) :
    let F := field P m y
    let U := m * inc x y 0 + (m - x 3) * x 0
    let Z := P.q₁ * U + (P.δ * x 2 * P.α / ((1 + P.α * m) * (1 + P.α * x 3))) * (m - x 3) -
      P.σ * P.β * x 2 * inc x y 3
    total F = -P.μ * nDiff x y - P.γ * inc x y 3 ∧
      F 3 = P.β * y 3 * (nDiff x y - inc x y 3 - inc x y 1 - (1 - P.σ) * inc x y 2) ∧
      F 1 = P.q₂ * U + P.lam * inc x y 2 - (P.ρ + P.μ) * inc x y 1 ∧
      F 2 = Z - (P.δ / (1 + P.α * m) + P.σ * P.β * y 3 + P.lam + P.μ) * inc x y 2 := by
  obtain ⟨hs, hi, hv, hz⟩ := balances hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold total; rw [field_sum]; dsimp [nDiff, inc, total] at *; linarith
  · dsimp [field, nDiff, inc, total]; linear_combination y 3 * hi
  · dsimp [field, inc]; linear_combination -hv
  · dsimp [field, inc]
    field_simp [hm, hxden] at hz ⊢
    linear_combination -(1 + P.α * m) * hz

-- At equilibria the total and prevalence differences have opposite signs.
private lemma abs_inc_sum {P : Params} (hP : P.Admissible) {x y : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) (hy : IsEndemicEquilibrium P y) :
    |inc x y 3| ≤ |inc x y 1| + |inc x y 2| ∧
      |nDiff x y| ≤ |inc x y 1| + |inc x y 2| := by
  obtain ⟨ht, hi, -, -⟩ := balances hx
  obtain ⟨ht', hi', -, -⟩ := balances hy
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hσ := hP.σ_nonneg
  have hσ' := hP.σ_lt_one
  have hS : inc x y 0 = -P.σ * inc x y 2 := by
    rw [← mul_right_inj' hP.β_pos.ne']; dsimp [inc]; linear_combination hi' - hi
  have hid : nDiff x y - inc x y 3 = inc x y 1 + (1 - P.σ) * inc x y 2 := by
    dsimp [nDiff, inc, total] at *; linarith
  have hrel : P.μ * nDiff x y = -P.γ * inc x y 3 := by dsimp [nDiff, inc]; linarith
  have hab : |nDiff x y - inc x y 3| ≤ |inc x y 1| + |inc x y 2| := by
    rw [hid]; grw [abs_add_le, abs_mul, abs_of_nonneg (sub_nonneg.mpr hσ'.le)]
    nlinarith only [mul_nonneg hσ (abs_nonneg (inc x y 2))]
  rcases le_total 0 (inc x y 3) with h | h
  · have g : nDiff x y ≤ 0 := nonpos_of_mul_nonpos_right
      (hrel.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) h)) hμ
    rw [abs_of_nonpos (sub_nonpos.mpr (g.trans h))] at hab
    rw [abs_of_nonpos g, abs_of_nonneg h]; constructor <;> linarith
  · have g : 0 ≤ nDiff x y := nonneg_of_mul_nonneg_right
      (hrel.symm ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hγ.le) h) hμ
    rw [abs_of_nonneg (sub_nonneg.mpr (h.trans g))] at hab
    rw [abs_of_nonneg g, abs_of_nonpos h]; constructor <;> linarith

-- The two slow balance equations bound all equilibrium differences by the V and Q differences.
private lemma singleton_of_large {P : Params} (hP : P.Admissible) (hR : 1 < reproductionNumber P) :
    ∃ d₀ > 0, ∃ η > 0, ∀ d q : ℝ, d₀ < d → 0 < q → q < η →
      ∃ x, {y | IsEndemicEquilibrium (rates P d q) y} = {x} := by
  obtain ⟨B, hB, a, _, hb⟩ := equilibrium_bounds hP hR
  obtain ⟨L, hL, hu⟩ := input_bounds hP hB (le_refl 1)
  let H := P.ρ + P.μ
  let M := 1 + P.α * B
  have hH : 0 < H := add_pos hP.ρ_pos hP.μ_pos
  have hM : 0 < M := by dsimp [M]; positivity [hP.α_pos, show 0 < B by linarith]
  have hl := hP.lam_pos
  let J := 4 * (1 + P.lam / H) * L
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J * M, mul_pos hJ hM, min 1 (H / (4 * L)), lt_min zero_lt_one (by positivity), ?_⟩
  intro d q hd hq hη
  have hd₀ := (mul_pos hJ hM).trans hd
  have hp := admissible hP hd₀ hq
  have hq₁ := (lt_min_iff.mp hη).1.le
  obtain ⟨x, hx⟩ := exists_isEndemicEquilibrium_of_one_lt hp hR
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩⟩
  intro y hy
  change IsEndemicEquilibrium _ y at hy
  obtain ⟨bx, bq, _⟩ := hb d q hd₀ hq hq₁ x hx
  obtain ⟨by', _, _⟩ := hb d q hd₀ hq hq₁ y hy
  let r := |inc x y 1| + |inc x y 2|
  have hr : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h₁ : |inc x y 1| ≤ r := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : |inc x y 2| ≤ r := le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨h₃, hn⟩ := abs_inc_sum hp hx hy
  have h₃' : |inc x y 3| ≤ 1 * r := by simpa using h₃
  have h₃'' : |y 3 - x 3| ≤ 2 * 1 * r := by change |inc x y 3| ≤ _; linarith
  obtain ⟨hU, hZ⟩ := hu hr bx bq hd₀ (by' 3).1.le (by linarith [(by' 3).2]) hn h₃' h₁ h₂ h₃''
  have hα := hP.α_pos
  have hβ := hP.β_pos
  have hσ := hP.σ_nonneg
  have hden (i : ℝ) (hi : 0 < i) : 0 < 1 + P.α * i := by positivity
  obtain ⟨-, -, hv, hz⟩ := difference_field hx (y 3) y (hden _ (by' 3).1).ne' (hden _ (bx 3).1).ne'
  rw [show field _ (y 3) y = 0 from hy.1] at hv hz
  let U := y 3 * inc x y 0 + (y 3 - x 3) * x 0
  let D := d / (1 + P.α * y 3) + P.σ * P.β * y 3 + P.lam + P.μ
  have hJD : J ≤ D := by
    have hm : 1 + P.α * y 3 ≤ M := by dsimp [M]; gcongr; exact (by' 3).2
    have hjd : J ≤ d / (1 + P.α * y 3) := (le_div_iff₀ (hden _ (by' 3).1)).mpr
      ((mul_le_mul_of_nonneg_left hm hJ.le).trans hd.le)
    dsimp [D]; linarith [mul_nonneg (mul_nonneg hσ hβ.le) (by' 3).1.le, hP.μ_pos]
  have hz' : J * |inc x y 2| ≤ L * r := by
    change (0 : ℝ) = _ - D * inc x y 2 at hz
    rw [sub_eq_zero.mp hz.symm, abs_mul, abs_of_nonneg (hJ.le.trans hJD)] at hZ
    exact (mul_le_mul_of_nonneg_right hJD (abs_nonneg _)).trans hZ
  have hv' : H * |inc x y 1| ≤ q * (L * r) + P.lam * |inc x y 2| := by
    change (0 : ℝ) = q * U + P.lam * inc x y 2 - H * inc x y 1 at hv
    rw [← abs_of_pos hH, ← abs_mul, ← sub_eq_zero.mp hv.symm]
    grw [abs_add_le, abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hl]; gcongr
  have hqc : q * (4 * L) ≤ H := ((le_div_iff₀ (by positivity)).mp (lt_min_iff.mp hη).2.le)
  have hz'' : 4 * (H + P.lam) * |inc x y 2| ≤ H * r := by
    dsimp [J] at hz'; field_simp [hH.ne'] at hz'; linarith only [hz']
  have hr0 : r = 0 := by
    have hv'' := mul_le_mul_of_nonneg_right hqc hr
    have hh : H * r ≤ H * r / 2 := by
      nth_rw 1 [show r = |inc x y 1| + |inc x y 2| from rfl]
      linarith only [hv', hv'', hz'']
    by_contra h; nlinarith [mul_pos hH (lt_of_le_of_ne hr (Ne.symm h))]
  have hi0 (j) (h : |inc x y j| ≤ r) : y j = x j := by
    rw [hr0, abs_nonpos_iff] at h; exact sub_eq_zero.mp h
  have hn0 : total y = total x := by
    change |nDiff x y| ≤ r at hn; rw [hr0, abs_nonpos_iff] at hn; exact sub_eq_zero.mp hn
  have e₁ := hi0 1 h₁
  have e₂ := hi0 2 h₂
  have e₃ := hi0 3 h₃
  dsimp [total] at hn0; rw [e₁, e₂, e₃] at hn0
  have e₀ : y 0 = x 0 := by linarith only [hn0]
  funext j; fin_cases j <;> assumption

private lemma core_coords {w K r : ℝ} {x y : Fin 4 → ℝ} (hw : 0 < w) (hK : 0 < K)
    (hscale : 1 ≤ w * K ^ 2) (hr : 0 ≤ r) (h : core w x y ≤ r ^ 2) :
    |nDiff x y| ≤ r ∧ |inc x y 3| ≤ K * r := by
  have he : nDiff x y ^ 2 + w * inc x y 3 ^ 2 ≤ r ^ 2 := h
  constructor
  · apply abs_le.mpr (abs_le_of_sq_le_sq' _ hr)
    nlinarith only [he, mul_nonneg hw.le (sq_nonneg (inc x y 3))]
  apply abs_le.mpr (abs_le_of_sq_le_sq' _ (mul_nonneg hK.le hr))
  apply le_of_mul_le_mul_left (a := w) _ hw
  nlinarith only [he, sq_nonneg (nDiff x y), mul_le_mul_of_nonneg_right hscale (sq_nonneg r)]

-- A quadratic form for the (total, prevalence) pair cancels its off - diagonal terms.
private lemma core_drift {P : Params} {x y : Fin 4 → ℝ} {m w K B c e s r : ℝ}
    (hx : IsEndemicEquilibrium P x) (hm : 1 + P.α * m ≠ 0) (hxden : 1 + P.α * x 3 ≠ 0)
    (hw : 0 < w) (hwb : w ≤ K) (hwγ : w * P.β * x 3 = P.γ) (hβ : 0 < P.β)
    (hr : 0 < r) (hK : 1 ≤ K) (hscale : 1 ≤ w * K ^ 2) (hs : 0 < s)
    (hI : |inc x y 3| ≤ s) (hy : |y 3| ≤ B + 1) (hv : |inc x y 1| ≤ e * r)
    (hz : |inc x y 2| ≤ e * r) (hσ : |1 - P.σ| ≤ 1)
    (hcμ : 4 * c ≤ P.μ) (hcβ : 4 * c ≤ P.β * x 3)
    (hsl : K * P.β * K * (1 + K) * s ≤ c) (hel : K * P.β * (B + 1) * K * 2 * e ≤ c)
    (hcore : core w x y = r ^ 2) :
    nDiff x y * total (field P m y) + w * inc x y 3 * field P m y 3 ≤ -(2 * c) * r ^ 2 := by
  obtain ⟨hN, hi⟩ := core_coords hw (by linarith : 0 < K) hscale hr.le hcore.le
  obtain ⟨hn', hi', -, -⟩ := difference_field hx m y hm hxden
  let n := nDiff x y
  let i := inc x y 3; let v := inc x y 1; let z := inc x y 2
  have hni : |n - i| ≤ (1 + K) * r := by grw [abs_sub]; dsimp [n, i]; linarith
  have hvz : |v + (1 - P.σ) * z| ≤ 2 * e * r := by
    grw [abs_add_le, abs_mul, hσ, one_mul]; dsimp [v,z]; linarith
  have hrem : w * P.β * i * i * (n - i) ≤ c * r ^ 2 := by
    apply (le_abs_self _).trans
    simp only [abs_mul, abs_of_pos hw, abs_of_pos hβ]
    calc
      _ ≤ K * P.β * (K * r) * s * ((1 + K) * r) := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsl (sq_nonneg r)]
  have hpert : -(w * P.β * y 3 * i * (v + (1 - P.σ) * z)) ≤ c * r ^ 2 := by
    apply (neg_le_abs _).trans
    simp only [abs_mul, abs_of_pos hw, abs_of_pos hβ]
    calc
      _ ≤ K * P.β * (B + 1) * (K * r) * (2 * e * r) := by
        have := (abs_nonneg _).trans hy
        have : 0 < K := by linarith
        gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hel (sq_nonneg r)]
  have hdiss : 4 * c * r ^ 2 ≤ P.μ * n ^ 2 + P.γ * i ^ 2 := by
    change n ^ 2 + w * i ^ 2 = r ^ 2 at hcore; rw [← hcore, ← hwγ]
    nlinarith only [mul_le_mul_of_nonneg_right hcμ (sq_nonneg n),
      mul_le_mul_of_nonneg_right hcβ (mul_nonneg hw.le (sq_nonneg i))]
  rw [hn', hi']
  change n * (-P.μ * n - P.γ * i) + w * i * (P.β * y 3 * (n - i - v - (1 - P.σ) * z)) ≤ _
  have hcoord : y 3 = x 3 + i := by dsimp [i,inc]; ring
  rw [hcoord] at hpert ⊢
  nlinarith only [hrem, hpert, hdiss, congrArg (· * (n * i - i ^ 2)) hwγ]

-- The three faces are the slow ellipse and the two scalar compartments.
private noncomputable def sizeSq (w e j : ℝ) (x y : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![core w x y, (inc x y 1 / e) ^ 2, (inc x y 2 / j) ^ 2]

private noncomputable def drift (w e j : ℝ) (x y F : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![nDiff x y * total F + w * inc x y 3 * F 3,
    (inc x y 1 / e) * (F 1 / e), (inc x y 2 / j) * (F 2 / j)]

private lemma face_deriv {P : Params} {τ : ℝ} {f : ℝ → ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : IsSolution P f τ u) (w e j : ℝ) (x : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) (l : Fin 3) :
    HasDerivWithinAt (fun s => sizeSq w e j x (u s) l)
      (2 * drift w e j x (u t) (field P (memory f τ (fun s => u s 3) t) (u t)) l) (Ici t) t := by
  let F := field P (memory f τ (fun s => u s 3) t) (u t)
  have hd (i : Fin 4) : HasDerivWithinAt (fun s => inc x (u s) i) (F i) (Ici t) t :=
    (hu.hasDerivWithinAt_apply i ht).sub_const _
  have h01 := (hu.hasDerivWithinAt_apply 0 ht).add (hu.hasDerivWithinAt_apply 1 ht)
  have h23 := (h01.add (hu.hasDerivWithinAt_apply 2 ht)).add (hu.hasDerivWithinAt_apply 3 ht)
  have hN : HasDerivWithinAt (fun s => nDiff x (u s)) (total F) (Ici t) t := h23.sub_const _
  fin_cases l
  · convert ((hN.pow 2).add (((hd 3).pow 2).const_mul w)) using 1 <;>
      first | rfl | dsimp [sizeSq, core, drift, F]; ring
  · convert (((hd 1).div_const e).pow 2) using 1 <;> first | rfl | dsimp [sizeSq, drift, F]; ring
  · convert (((hd 2).div_const j).pow 2) using 1 <;> first | rfl | dsimp [sizeSq, drift, F]; ring

private lemma right_face {g g' : ℝ → ℝ} {t : ℝ} (hg : HasDerivWithinAt g (g' t) (Ici t) t)
    (hval : g t ≤ 0) (hd : g t = 0 → g' t < 0) : ∀ᶠ s in 𝓝[>] t, g s ≤ 0 := by
  rcases hval.lt_or_eq with h | h
  · have hlim := hg.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact (hlim.eventually (gt_mem_nhds h)).mono fun _ hh => hh.le
  · have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono t (show Ioi t ⊆ Ici t \ {t} from fun z (hs : t < z) => ⟨hs.le, ne_of_gt hs⟩))
    filter_upwards [hlim.eventually (gt_mem_nhds (hd h)), self_mem_nhdsWithin]
      with s hs (hts : t < s)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hts), h] at hs
    linarith

-- Extend the three inequalities together by continuous induction over solution time.
private lemma face_barrier {g dg : Fin 3 → ℝ → ℝ} {τ R k : ℝ}
    (hc : ∀ i, ContinuousOn (g i) (Ici 0))
    (hg : ∀ i t, 0 ≤ t → HasDerivWithinAt (g i) (2 * dg i t) (Ici t) t)
    (hist : ∀ s ≤ 0, ∀ i, g i s ≤ (R * exp (-k * s)) ^ 2)
    (hface : ∀ t, 0 ≤ t → (∀ s ∈ Icc (t - τ) t, ∀ i, g i s ≤ (R * exp (-k * s)) ^ 2) →
      ∀ i, g i t = (R * exp (-k * t)) ^ 2 → dg i t < -k * (R * exp (-k * t)) ^ 2) :
    ∀ t, 0 ≤ t → ∀ i, g i t ≤ (R * exp (-k * t)) ^ 2 := by
  let b := fun t : ℝ => (R * exp (-k * t)) ^ 2
  have hder (t) : HasDerivAt b (2 * (-k) * b t) t := by
    convert (((((hasDerivAt_id t).const_mul (-k)).exp).const_mul R).pow 2) using 1 <;>
      first | rfl | dsimp [b]; ring
  intro T hT
  let S := {t : ℝ | ∀ i, g i t ≤ b t}
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]; change IsClosed (Icc 0 T ∩ {t | ∀ i, g i t ≤ b t})
    rw [show Icc 0 T ∩ {t | ∀ i, g i t ≤ b t} = ⋂ i, Icc 0 T ∩ {t | g i t ≤ b t} by
      ext t; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]; exact
        ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h 0).1, fun i => (h i).2⟩⟩]
    exact isClosed_iInter fun i => isClosed_Icc.isClosed_le ((hc i).mono fun _ hs => hs.1)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
  apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (hist 0 le_rfl) _
    (right_mem_Icc.mpr hT)
  intro t ht hbefore
  have hh : ∀ s ∈ Icc (t - τ) t, ∀ i, g i s ≤ b s := by
    intro s hs; rcases le_total s 0 with h | h
    · exact hist s h
    · exact hbefore ⟨h, hs.2⟩
  have hnow : t ∈ S := hbefore ⟨ht.1, le_rfl⟩
  change ∀ᶠ s in 𝓝[>] t, ∀ i, g i s ≤ b s
  apply eventually_all.mpr
  intro i
  have hh' := right_face (g' := fun s => 2 * dg i s - 2 * (-k) * b s)
    ((hg i t ht.1).sub (hder t).hasDerivWithinAt) (sub_nonpos.mpr (hnow i)) (fun he => by
      have h := hface t ht.1 hh i (sub_eq_zero.mp he); linarith)
  exact hh'.mono fun _ hs => sub_nonpos.mp hs

private lemma face_coord {v e r : ℝ} (he : 0 < e) (hr : 0 ≤ r) (h : (v / e) ^ 2 ≤ r ^ 2) :
    |v| ≤ e * r := by
  have hh := abs_le.mpr (abs_le_of_sq_le_sq' h hr)
  rw [abs_div, abs_of_pos he, div_le_iff₀ he] at hh; linarith

private lemma scalar_face {v F U D e r c : ℝ} (he : 0 < e) (hr : 0 < r)
    (hF : F = U - D * v) (hU : |U| ≤ (D - 2 * c) * (e * r))
    (hface : (v / e) ^ 2 = r ^ 2) : (v / e) * (F / e) ≤ -(2 * c) * r ^ 2 := by
  have hh : |v / e| = r := by nlinarith only [hface, sq_abs (v / e), abs_nonneg (v / e), hr]
  rw [abs_div, abs_of_pos he, div_eq_iff he.ne'] at hh
  have hsq : v ^ 2 = (e * r) ^ 2 := by rw [← sq_abs, hh, mul_comm r e]
  have hb : v * U ≤ (D - 2 * c) * (e * r) ^ 2 := calc
    _ ≤ |v| * |U| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |v| * ((D - 2 * c) * (e * r)) := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
    _ = _ := by rw [hh]; ring
  rw [hF, div_mul_div_comm, div_le_iff₀ (mul_pos he he)]
  nlinarith only [hb, congrArg (D * ·) hsq]

private lemma mem_bound {f y : ℝ → ℝ} {τ t I M : ℝ} (hf : IsMemoryKernel f τ)
    (hc : ContinuousOn y (Icc (t - τ) t)) (h : ∀ s ∈ Icc (t - τ) t, |y s - I| ≤ M) :
    |memory f τ y t - I| ≤ M := by
  have hu := memory_le hf hc (M := I + M) (fun s hs => by linarith [(abs_le.mp (h s hs)).2])
  have hl := memory_le hf hc.neg (M := M - I) (fun s hs => by
    change -y s ≤ _; linarith [(abs_le.mp (h s hs)).1])
  have hneg : memory f τ (-y) t = -memory f τ y t := by
    simp [memory, intervalIntegral.integral_neg]
  rw [hneg] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Uniform constants for the shrinking box, chosen before the two rates.
private structure Box (P : Params) (x : Fin 4 → ℝ) where
  w : ℝ
  e : ℝ
  j : ℝ
  K : ℝ
  c : ℝ
  radius : ℝ
  hw : 0 < w
  he : 0 < e
  hj : 0 < j
  hK : 1 ≤ K
  hc : 0 < c
  hrad : 0 < radius
  hscale : 1 ≤ w * K ^ 2
  inward : ∀ r, 0 < r → r ≤ radius → ∀ y m, |m - x 3| ≤ 2 * K * r →
    (∀ l, sizeSq w e j x y l ≤ r ^ 2) → ∀ l, sizeSq w e j x y l = r ^ 2 →
      drift w e j x y (field P m y) l ≤ -(2 * c) * r ^ 2

-- Choose the widths before the rates: first bound the slow ellipse, then V, then Q.
private lemma exists_box {P : Params} (hP : P.Admissible) (hR : 1 < reproductionNumber P) :
    ∃ d₀ > 0, ∃ η > 0, ∀ d q : ℝ, d₀ < d → 0 < q → q < η →
      ∀ x, IsEndemicEquilibrium (rates P d q) x → Nonempty (Box (rates P d q) x) := by
  obtain ⟨B, hB, a, ha, hb⟩ := equilibrium_bounds hP hR
  have hB₀ : 0 < B := by linarith
  have hβ := hP.β_pos
  have hγ := hP.γ_pos
  have hμ := hP.μ_pos
  have hα := hP.α_pos
  have hρ := hP.ρ_pos
  have hl := hP.lam_pos
  let K := max 1 (max (P.γ / (P.β * a)) (P.β * B / P.γ))
  have hK : 1 ≤ K := le_max_left ..
  have hK₀ : 0 < K := by linarith
  let c := min P.μ (P.β * a) / 4
  have hc : 0 < c := div_pos (lt_min hμ (mul_pos hβ ha)) (by norm_num)
  have hcμ : 4 * c ≤ P.μ := by dsimp [c]; linarith [min_le_left P.μ (P.β * a)]
  have hca : 4 * c ≤ P.β * a := by dsimp [c]; linarith [min_le_right P.μ (P.β * a)]
  obtain ⟨L, hL, hInput⟩ := input_bounds hP hB hK
  let s := c / (K * P.β * K * (1 + K))
  let e := min 1 (c / (K * P.β * (B + 1) * K * 2))
  let j := min e (c * e / P.lam)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have hj : 0 < j := lt_min he (div_pos (mul_pos hc he) hl)
  have hje : j ≤ e := min_le_left ..
  have he₁ : e ≤ 1 := min_le_left ..
  have hjl : P.lam * j ≤ c * e := by
    have := (le_div_iff₀ hl).mp (min_le_right e (c * e / P.lam)); linarith
  let M := 1 + P.α * (B + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  let D := L / j + 4 * c
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * M, mul_pos hD hM, min 1 (c * e / L), lt_min zero_lt_one (by positivity), ?_⟩
  intro d q hd hq hη x hx
  have hd₀ := (mul_pos hD hM).trans hd
  obtain ⟨bx, bq, bx₃⟩ := hb d q hd₀ hq (lt_min_iff.mp hη).1.le x hx
  let w := P.γ / (P.β * x 3)
  have hw : 0 < w := div_pos hγ (mul_pos hβ (bx 3).1)
  have hwγ : w * P.β * x 3 = P.γ := by rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hβ (bx 3).1).ne']
  have hwK : w ≤ K := (div_le_div_of_nonneg_left hγ.le (mul_pos hβ ha)
    (mul_le_mul_of_nonneg_left bx₃ hβ.le)).trans ((le_max_left ..).trans (le_max_right ..))
  have hK' : P.β * x 3 ≤ K * P.γ := by
    apply le_trans (mul_le_mul_of_nonneg_left (bx 3).2 hβ.le)
    exact (div_le_iff₀ hγ).mp ((le_max_right ..).trans (le_max_right ..))
  have hscale : 1 ≤ w * K ^ 2 := by
    dsimp [w]; rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hβ (bx 3).1)]
    nlinarith only [hK', mul_le_mul_of_nonneg_right hK (mul_pos hγ hK₀).le]
  let rad := min s (min 1 a) / (2 * K)
  have hrad : 0 < rad := div_pos (lt_min hs (lt_min zero_lt_one ha)) (by positivity)
  refine ⟨⟨w, e, j, K, c, rad, hw, he, hj, hK, hc, hrad, hscale, ?_⟩⟩
  intro r hr hrad' y m hm hbox l hface
  have hrr : 2 * K * r ≤ min s (min 1 a) := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hrad'; linarith
  have hrs := hrr.trans (min_le_left ..)
  have hrb := (hrr.trans (min_le_right ..)).trans (min_le_left ..)
  have hra := (hrr.trans (min_le_right ..)).trans (min_le_right ..)
  obtain ⟨hn, hi⟩ := core_coords hw hK₀ hscale hr.le (hbox 0)
  have hv := face_coord he hr.le (hbox 1 : (inc x y 1 / e) ^ 2 ≤ r ^ 2)
  have hz := face_coord hj hr.le (hbox 2 : (inc x y 2 / j) ^ 2 ≤ r ^ 2)
  have hiy := abs_le.mp hi
  have hmy := abs_le.mp hm
  have hm₀ : 0 ≤ m := by linarith only [hmy.1, hra, bx₃]
  have hmB : m ≤ B + 1 := by linarith only [hmy.2, hrb, (bx 3).2]
  have hy₀ : 0 ≤ y 3 := by dsimp [inc] at hiy; linarith only [hiy.1, hra, bx₃, mul_pos hK₀ hr]
  have hyB : y 3 ≤ B + 1 := by
    dsimp [inc] at hiy
    linarith only [hiy.2, hrb, (bx 3).2, mul_pos hK₀ hr]
  have hden : 0 < 1 + P.α * m := by positivity
  have hxden : 0 < 1 + P.α * x 3 := by positivity [(bx 3).1]
  obtain ⟨hU, hZ⟩ := hInput hr.le bx bq hd₀ hm₀ hmB hn hi
    (hv.trans (mul_le_of_le_one_left hr.le he₁))
    (hz.trans (mul_le_of_le_one_left hr.le (hje.trans he₁))) hm
  obtain ⟨-, -, hv', hz'⟩ := difference_field hx m y hden.ne' hxden.ne'
  fin_cases l
  · apply core_drift hx hden.ne' hxden.ne' hw hwK hwγ hβ hr hK hscale hs
      (by nlinarith only [hi, hrs, mul_pos hK₀ hr]) (by rwa [abs_of_nonneg hy₀]) hv
      (hz.trans (mul_le_mul_of_nonneg_right hje hr.le)) _ hcμ
      (hca.trans (mul_le_mul_of_nonneg_left bx₃ hβ.le)) _ _ hface
    · rw [abs_of_nonneg (sub_nonneg.mpr hP.σ_lt_one.le)]; linarith [hP.σ_nonneg]
    · change K * P.β * K * (1 + K) * s ≤ c
      rw [mul_comm, show s * (K * P.β * K * (1 + K)) = c from div_mul_cancel₀ _ (by positivity)]
    · have := (le_div_iff₀ (by positivity)).mp (min_le_right 1 (c / (K * P.β * (B + 1) * K * 2)))
      linarith
  · apply scalar_face he hr hv' _ hface
    refine le_trans (b := 2 * c * (e * r)) ?_ (mul_le_mul_of_nonneg_right ?_ (mul_pos he hr).le)
    swap
    · change 2 * c ≤ P.ρ + P.μ - 2 * c
      linarith only [hcμ, hρ]
    grw [abs_add_le, abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hl, hU, hz]
    have hqL := (le_div_iff₀ hL).mp (lt_min_iff.mp hη).2.le
    nlinarith only [mul_le_mul_of_nonneg_right hqL hr.le, mul_le_mul_of_nonneg_right hjl hr.le]
  · let A := d / (1 + P.α * m) + P.σ * P.β * y 3 + P.lam + P.μ
    have hDA : D ≤ A := by
      have hDm : D ≤ d / (1 + P.α * m) := (le_div_iff₀ hden).mpr
        ((mul_le_mul_of_nonneg_left (by dsimp [M]; gcongr) hD.le).trans hd.le)
      dsimp [A]; linarith [mul_nonneg (mul_nonneg hP.σ_nonneg hβ.le) hy₀]
    -- The surplus damping on this face absorbs its input even though it is not small.
    have hZD := hZ.trans (show L * r ≤ (A - 2 * c) * (j * r) by
      have hh := mul_le_mul_of_nonneg_right hDA hj.le
      dsimp [D] at hh; rw [add_mul, div_mul_cancel₀ _ hj.ne'] at hh
      nlinarith only [mul_le_mul_of_nonneg_right hh hr.le, mul_nonneg (mul_pos hc hj).le hr.le])
    exact scalar_face hj hr hz' hZD hface

private lemma box_continuous (w e j : ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    Continuous (fun y => sizeSq w e j x y i) := by
  fin_cases i <;> dsimp [sizeSq, core, nDiff, total, inc] <;> fun_prop

private lemma box_initial {P : Params} {x : Fin 4 → ℝ} (b : Box P x) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ y, dist y x < δ → ∀ i, sizeSq b.w b.e b.j x y i ≤ R ^ 2 := by
  have h0 (i : Fin 3) : sizeSq b.w b.e b.j x x i = 0 := by
    fin_cases i <;> simp [sizeSq, core, nDiff, inc]
  have hball : ∀ᶠ y in 𝓝 x, ∀ i, sizeSq b.w b.e b.j x y i < R ^ 2 := by
    apply eventually_all.mpr
    intro i
    exact (box_continuous b.w b.e b.j x i).continuousAt.tendsto.eventually
      (gt_mem_nhds (by rw [h0]; positivity))
  rcases Metric.mem_nhds_iff.mp hball with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, fun y hy i => (hsub (show y ∈ Metric.ball x δ from hy) i).le⟩

private lemma box_dist {P : Params} {x : Fin 4 → ℝ} (b : Box P x) {r : ℝ} (hr : 0 ≤ r)
    {y : Fin 4 → ℝ} (hb : ∀ i, sizeSq b.w b.e b.j x y i ≤ r ^ 2) :
    dist y x ≤ (1 + b.K + b.e + b.j) * r := by
  obtain ⟨hn, hi⟩ := core_coords b.hw (zero_lt_one.trans_le b.hK) b.hscale hr (hb 0)
  have hv := face_coord b.he hr (hb 1 : (inc x y 1 / b.e) ^ 2 ≤ r ^ 2)
  have hz := face_coord b.hj hr (hb 2 : (inc x y 2 / b.j) ^ 2 ≤ r ^ 2)
  have hK := b.hK
  have he := b.he
  have hj := b.hj
  rw [dist_pi_le_iff (by positivity)]
  intro l
  rw [Real.dist_eq]; change |inc x y l| ≤ _
  have hs : inc x y 0 = nDiff x y - inc x y 3 - inc x y 1 - inc x y 2 := by
    dsimp [inc, nDiff, total]
    ring
  fin_cases l
  · change |inc x y 0| ≤ _; rw [hs]; grw [abs_sub, abs_sub, abs_sub]; linarith
  · change |inc x y 1| ≤ _
    grw [hv]
    nlinarith only [hr, mul_nonneg (zero_le_one.trans hK) hr, mul_nonneg hj.le hr]
  · change |inc x y 2| ≤ _
    grw [hz]
    nlinarith only [hr, mul_nonneg (zero_le_one.trans hK) hr, mul_nonneg he.le hr]
  · change |inc x y 3| ≤ _
    grw [hi]
    nlinarith only [hr, mul_nonneg he.le hr, mul_nonneg hj.le hr]

private lemma box_stability {P : Params} {f : ℝ → ℝ} {τ : ℝ} (hf : IsMemoryKernel f τ)
    {x : Fin 4 → ℝ} (b : Box P x) : IsLocallyAsymptoticallyStable (IsSolution P f τ) x := by
  -- The exponential envelope changes by at most a factor of two across one memory window.
  let k := min b.c (log 2 / τ)
  have hk : 0 < k := lt_min b.hc (div_pos (log_pos (by norm_num)) hf.pos)
  have hkτ : k * τ ≤ log 2 := (le_div_iff₀ hf.pos).mp (min_le_right ..)
  let C := 1 + b.K + b.e + b.j
  have hC : 0 < C := by dsimp [C]; linarith [b.hK, b.he, b.hj]
  have estimate (R : ℝ) (hR : 0 < R) (hrb : R ≤ b.radius) : ∃ δ > 0,
      ∀ u, IsSolution P f τ u → (∀ s ≤ 0, dist (u s) x < δ) →
        ∀ t, 0 ≤ t → dist (u t) x ≤ C * (R * exp (-k * t)) := by
    obtain ⟨δ, hδ, hinit⟩ := box_initial b hR
    refine ⟨δ, hδ, ?_⟩
    intro u hu hh
    let g := fun i t => sizeSq b.w b.e b.j x (u t) i
    let dg := fun i t => drift b.w b.e b.j x (u t) (field P (memory f τ (fun s => u s 3) t) (u t)) i
    have gc (i) : ContinuousOn (g i) (Ici 0) := (box_continuous _ _ _ _ i).comp_continuousOn
      (hu.continuousOn.mono (Ici_subset_Ici.mpr (by linarith [hf.pos])))
    have gd (i t) (ht : 0 ≤ t) : HasDerivWithinAt (g i) (2 * dg i t) (Ici t) t :=
      face_deriv hu _ _ _ _ ht i
    have hist (s : ℝ) (hs : s ≤ 0) (i) : g i s ≤ (R * exp (-k * s)) ^ 2 := by
      refine (hinit _ (hh s hs) i).trans ?_
      apply pow_le_pow_left₀ hR.le _
      exact le_mul_of_one_le_right hR.le
        (one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk.le) hs))
    have hface (t) (ht : 0 ≤ t) (hbox : ∀ s ∈ Icc (t - τ) t, ∀ i, g i s ≤ (R * exp (-k * s)) ^ 2)
        (i) (hi : g i t = (R * exp (-k * t)) ^ 2) : dg i t < -k * (R * exp (-k * t)) ^ 2 := by
      let r := R * exp (-k * t)
      have hr : 0 < r := mul_pos hR (exp_pos _)
      have hrad : r ≤ b.radius := (mul_le_of_le_one_right hR.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht))).trans hrb
      have hm : |memory f τ (fun s => u s 3) t - x 3| ≤ 2 * b.K * r := by
        apply mem_bound hf ((hu.continuousOn_apply 3).mono (fun s hs => by
          change -τ ≤ s; linarith [hs.1]))
        intro s hs
        have hcoord := (core_coords b.hw (zero_lt_one.trans_le b.hK) b.hscale
          (mul_pos hR (exp_pos (-k * s))).le (hbox s hs 0)).2
        have hexp : exp (-k * s) ≤ 2 * exp (-k * t) := by
          rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, exp_le_exp]
          nlinarith only [hkτ, mul_le_mul_of_nonneg_left hs.1 hk.le]
        apply hcoord.trans; dsimp [r]
        nlinarith only [mul_le_mul_of_nonneg_left hexp (mul_nonneg (zero_le_one.trans b.hK) hR.le)]
      have h := b.inward r hr hrad (u t) _ hm (hbox t ⟨by linarith [hf.pos], le_rfl⟩) i hi
      have hkc : k < 2 * b.c := lt_of_le_of_lt (min_le_left ..) (by linarith [b.hc])
      exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hr))
    intro t ht; exact box_dist b (mul_pos hR (exp_pos _)).le
      (face_barrier gc gd hist hface t ht)
  constructor
  · intro ε hε
    let R := min b.radius (ε / (2 * C))
    have hR : 0 < R := lt_min b.hrad (by positivity)
    obtain ⟨δ, hδ, hh⟩ := estimate R hR (min_le_left ..)
    refine ⟨δ, hδ, fun u hu hh' t ht => (hh u hu hh' t ht).trans_lt ?_⟩
    have hlim : R * (2 * C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have hsmall : exp (-k * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht)
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (mul_pos hC hR).le, hlim, hε]
  · obtain ⟨δ, hδ, hh⟩ := estimate b.radius b.hrad le_rfl
    refine ⟨δ, hδ, fun u hu hh' => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hexp : Tendsto (fun t : ℝ => exp (-k * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop 0).mono fun t ht => hh u hu hh' t ht)
    simpa using (hexp.const_mul b.radius).const_mul C

/-- **Stability of the endemic equilibrium for fast return from isolation.** For admissible
parameters with `R₀ > 1` and a memory kernel `f` with window `τ`, there are `δ₀ > 0` and `η > 0`
such that for all `δ > δ₀` and `q₂ ∈ (0, η)` the model with these rates has exactly one endemic
equilibrium, and it is locally asymptotically stable for the solutions of that model.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 5, Theorem 6. -/
public theorem exists_isLocallyAsymptoticallyStable_endemic_of_large_δ {P : Params}
    (hP : P.Admissible) (hR : 1 < reproductionNumber P) {f : ℝ → ℝ} {τ : ℝ}
    (hf : IsMemoryKernel f τ) :
    ∃ δ₀ > 0, ∃ η > 0, ∀ δ q₂ : ℝ, δ₀ < δ → 0 < q₂ → q₂ < η →
      ∃ x, {y | IsEndemicEquilibrium { P with δ := δ, q₂ := q₂ } y} = {x} ∧
        IsLocallyAsymptoticallyStable (IsSolution { P with δ := δ, q₂ := q₂ } f τ) x := by
  obtain ⟨d₁, hd₁, η₁, hη₁, unique⟩ := singleton_of_large hP hR
  obtain ⟨d₂, hd₂, η₂, hη₂, boxes⟩ := exists_box hP hR
  refine ⟨max d₁ d₂, hd₁.trans_le (le_max_left ..), min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro δ q₂ hδ hq₂ hη
  obtain ⟨x, hx⟩ := unique δ q₂ (max_lt_iff.mp hδ).1 hq₂ (lt_min_iff.mp hη).1
  obtain ⟨b⟩ := boxes δ q₂ (max_lt_iff.mp hδ).2 hq₂ (lt_min_iff.mp hη).2 x
    (Set.eq_singleton_iff_unique_mem.mp hx).1
  exact ⟨x, hx, box_stability hf b⟩

end WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted
