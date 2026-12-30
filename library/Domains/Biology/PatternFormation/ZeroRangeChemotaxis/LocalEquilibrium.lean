/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Exchange

import Mathlib.Tactic

/-!
# Local equilibrium for zero-range configurations

In the mean over sites, the occupation number of a site can be replaced by the equilibrium mean at
the fugacity given by the Fejér average of the exit rates around the site.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {d : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- The quantity `N e / √K + 2 Kᵈ (b gs) (b gs + 1) (Q + 1) / Nᵈ`, where `e = exch g p m Q`. -/
noncomputable def exchError {N : ℕ} [NeZero N] (K : ℕ) (g : ℕ → ℝ) (p : Site d N → ℝ)
    (m : Config d N → ℝ) (Q : ℕ) (b gs : ℝ) : ℝ :=
  N * exch g p m Q / √K + 2 * (K : ℝ) ^ d * (b * gs) * (b * gs + 1) * (Q + 1) / (N : ℝ) ^ d

/-- Sum over the configurations `η` with at most `Q + 1` particles, with the weights `m`, of the sum
of `B x (fluxAvg K g p η (x / N))` over the sites `x` with `η x = n`. -/
private noncomputable def occMean {N : ℕ} (K : ℕ) (g : ℕ → ℝ) (p : Site d N → ℝ)
    (m : Config d N → ℝ) (Q : ℕ) (n : ℕ) (B : Site d N → ℝ → ℝ) : ℝ :=
  secAvg m (Q + 1) fun η => ∑ x, (if η x = n then 1 else 0) * B x (fluxAvg K g p η (siteEmbed x))

/-- The sum `secAvg m Q F` depends only on the values of `F` on the sector. -/
theorem secAvg_congr {N Q : ℕ} {m F F' : Config d N → ℝ}
    (h : ∀ η ∈ sector d N Q, F η = F' η) : secAvg m Q F = secAvg m Q F' :=
  Finset.sum_congr rfl fun η hη => by rw [h η hη]

/-- The sum `secAvg` is additive in the function. -/
theorem secAvg_add {N Q : ℕ} (m F F' : Config d N → ℝ) :
    secAvg m Q (fun η => F η + F' η) = secAvg m Q F + secAvg m Q F' := by
  simp only [secAvg, mul_add, Finset.sum_add_distrib]

/-- The sum `secAvg` commutes with subtraction of functions. -/
theorem secAvg_sub {N Q : ℕ} (m F F' : Config d N → ℝ) :
    secAvg m Q (fun η => F η - F' η) = secAvg m Q F - secAvg m Q F' := by
  simp only [secAvg, mul_sub, Finset.sum_sub_distrib]

/-- Constant factors come out of the sum `secAvg`. -/
theorem secAvg_const_mul {N Q : ℕ} (m : Config d N → ℝ) (c : ℝ) (F : Config d N → ℝ) :
    secAvg m Q (fun η => c * F η) = c * secAvg m Q F := by
  simp only [secAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The sum `secAvg` commutes with finite sums of functions. -/
theorem secAvg_sum {N Q : ℕ} {ι : Type*} (s : Finset ι) (m : Config d N → ℝ)
    (F : ι → Config d N → ℝ) :
    secAvg m Q (fun η => ∑ i ∈ s, F i η) = ∑ i ∈ s, secAvg m Q (F i) := by
  simp only [secAvg, Finset.mul_sum]
  exact Finset.sum_comm

/-- For nonnegative weights, `secAvg` is monotone in the function on the sector. -/
theorem secAvg_mono {N Q : ℕ} {m F F' : Config d N → ℝ} (hm : ∀ η, 0 ≤ m η)
    (h : ∀ η ∈ sector d N Q, F η ≤ F' η) : secAvg m Q F ≤ secAvg m Q F' :=
  Finset.sum_le_sum fun η hη => mul_le_mul_of_nonneg_left (h η hη) (hm η)

/-- For nonnegative weights, `secAvg` of a function nonnegative on the sector is nonnegative. -/
theorem secAvg_nonneg {N Q : ℕ} {m F : Config d N → ℝ} (hm : ∀ η, 0 ≤ m η)
    (h : ∀ η ∈ sector d N Q, 0 ≤ F η) : 0 ≤ secAvg m Q F :=
  Finset.sum_nonneg fun η hη => mul_nonneg (hm η) (h η hη)

/-- For nonnegative weights, a bound `|F| ≤ F'` on the sector passes to the sums `secAvg`. -/
theorem abs_secAvg_le {N Q : ℕ} {m F F' : Config d N → ℝ} (hm : ∀ η, 0 ≤ m η)
    (h : ∀ η ∈ sector d N Q, |F η| ≤ F' η) : |secAvg m Q F| ≤ secAvg m Q F' := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η hη => ?_)
  rw [abs_mul, abs_of_nonneg (hm η)]
  exact mul_le_mul_of_nonneg_left (h η hη) (hm η)

/-- For weights of total at most `1`, `secAvg` of a constant `c ≥ 0` is at most `c`. -/
theorem secAvg_const_le {N Q : ℕ} {m : Config d N → ℝ} (hm1 : ∑ η ∈ sector d N Q, m η ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) : secAvg m Q (fun _ => c) ≤ c := by
  rw [secAvg, ← Finset.sum_mul]
  exact mul_le_of_le_one_left hc hm1

-- The occupation number `n` has the weight `siteWt g ψ n` relative to the occupation number `0`,
-- where `ψ` is the local fugacity.
private theorem exists_abs_occMean_sub_le (hg : IsRate g gs g0) {a : ℝ} (ha : 0 < a) (b : ℝ) {A : ℝ}
    (hA : 0 ≤ A) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N K Q : ℕ) [NeZero N], 0 < K → K ≤ N → ∀ (p : Site d N → ℝ),
      (∀ x, a ≤ p x) → (∀ x, p x ≤ b) → ∀ m : Config d N → ℝ, (∀ η, 0 ≤ m η) →
      ∑ η ∈ sector d N (Q + 1), m η ≤ 1 → ∀ (C : ℝ) (B : Site d N → ℝ → ℝ),
      (∀ x, IsTest A C (B x)) →
      |occMean K g p m Q n B - occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B x φ)| ≤
        D * C * exchError K g p m Q b gs := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun N K Q _ hK hKN p hpa hpb m hm hm1 C B hB => ?_⟩
    simp [siteWt_zero]
  | succ n ih =>
    obtain ⟨D, hD, ih⟩ := ih
    have hgn := hg.pos n.succ_ne_zero
    set c₁ : ℝ := 1 / (a * g (n + 1))
    set c₂ : ℝ := (A + 1) / (a * g (n + 1))
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    refine ⟨2 * c₁ + D * (2 * c₂), by positivity,
      fun N K Q _ hK hKN p hpa hpb m hm hm1 C B hB => ?_⟩
    have hp0 : ∀ x, 0 < p x := fun x => ha.trans_le (hpa x)
    set B₁ : Site d N → ℝ → ℝ := fun x φ => B x φ * (1 / (p x * g (n + 1)))
    set B₂ : Site d N → ℝ → ℝ := fun x φ => B x φ * (φ / (p x * g (n + 1)))
    have hle : ∀ x, 1 / (p x * g (n + 1)) ≤ c₁ := fun x =>
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (hpa x) hgn.le)
    have hinv : ∀ x, 0 ≤ 1 / (p x * g (n + 1)) := fun x => by have := hp0 x; positivity
    have hB₁ : ∀ x, IsTest A (2 * C * c₁) (B₁ x) := fun x =>
      (hB x).mul (h := fun _ => 1 / (p x * g (n + 1))) hc₁
        (fun φ _ => by rw [abs_of_nonneg (hinv x)]; exact hle x)
        (fun φ _ φ' _ => by rw [sub_self, abs_zero]; positivity)
    have hB₂ : ∀ x, IsTest A (2 * C * c₂) (B₂ x) := fun x => by
      have e1 : c₂ = A * c₁ + c₁ := by simp only [c₁, c₂]; ring
      refine (hB x).mul (h := fun φ => φ / (p x * g (n + 1))) hc₂ (fun φ hφ => ?_)
        fun φ _ φ' _ => ?_
      · rw [abs_of_nonneg (div_nonneg hφ.1 (by have := hp0 x; positivity)), div_eq_mul_one_div]
        have := mul_le_mul hφ.2 (hle x) (hinv x) hA
        linarith
      · rw [← sub_div, div_eq_mul_one_div, abs_mul, abs_of_nonneg (hinv x), mul_comm]
        refine mul_le_mul_of_nonneg_right ((hle x).trans ?_) (abs_nonneg _)
        have : 0 ≤ A * c₁ := by positivity
        linarith
    have h1 := abs_exchange_le hg (fun x => (hp0 x).le) hpb hm hm1 hK hKN hB₁ n
    have h2 := ih N K Q hK hKN p hpa hpb m hm hm1 _ B₂ hB₂
    have e1 : secAvg m (Q + 1) (fun η => ∑ x, flux g p η x *
        ((if η x = n + 1 then 1 else 0) * B₁ x (fluxAvg K g p η (siteEmbed x)))) =
        occMean K g p m Q (n + 1) B := by
      refine secAvg_congr fun η _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases h : η x = n + 1
      · have := (hp0 x).ne'
        have := hgn.ne'
        simp only [flux, h, B₁, ite_true, one_mul]
        field_simp
      · simp [h]
    have e2 : secAvg m (Q + 1) (fun η => ∑ x, fluxAvg K g p η (siteEmbed x) *
        ((if η x = n then 1 else 0) * B₁ x (fluxAvg K g p η (siteEmbed x)))) =
        occMean K g p m Q n B₂ := by
      refine secAvg_congr fun η _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [B₁, B₂]
      ring
    have e3 : (fun (x : Site d N) (φ : ℝ) => siteWt g (φ / p x) n * B₂ x φ) =
        fun x φ => siteWt g (φ / p x) (n + 1) * B x φ := by
      funext x φ
      have h3 := siteWt_succ hg (φ / p x) n
      have h4 := (hp0 x).ne'
      have h5 := hgn.ne'
      have h6 : siteWt g (φ / p x) (n + 1) = φ / p x * siteWt g (φ / p x) n / g (n + 1) := by
        rw [← h3, mul_div_cancel_left₀ _ h5]
      rw [h6]
      simp only [B₂]
      field_simp
    rw [e1, e2] at h1
    rw [e3] at h2
    have h3 := abs_sub_le (occMean K g p m Q (n + 1) B) (occMean K g p m Q n B₂)
      (occMean K g p m Q 0 fun x φ => siteWt g (φ / p x) (n + 1) * B x φ)
    refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [exchError]
    ring

-- Truncated means are bounded and Lipschitz on bounded intervals.
private theorem exists_momTrunc_div_lip (hg : IsRate g gs g0) (n₀ : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ ψ ∈ Icc 0 r, |momTrunc g n₀ ψ / partTrunc g n₀ ψ| ≤ C) ∧
      ∀ ψ ∈ Icc 0 r, ∀ ψ' ∈ Icc 0 r,
        |momTrunc g n₀ ψ / partTrunc g n₀ ψ - momTrunc g n₀ ψ' / partTrunc g n₀ ψ'| ≤
          C * |ψ - ψ'| := by
  have key : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → ∃ C : ℝ, 0 ≤ C ∧ (∀ ψ ∈ Icc 0 r, |f ψ| ≤ C) ∧
      ∀ ψ ∈ Icc 0 r, ∀ ψ' ∈ Icc 0 r, |f ψ - f ψ'| ≤ C * |ψ - ψ'| := by
    intro f hf
    obtain ⟨L, hL⟩ := (hf.locallyLipschitz.locallyLipschitzOn (s := Icc 0 r)
      ).exists_lipschitzOnWith_of_compact isCompact_Icc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 r)
      hf.continuous.continuousOn
    refine ⟨max L (max C 0), (le_max_right _ _).trans' (le_max_right _ _), fun ψ hψ => ?_,
      fun ψ hψ ψ' hψ' => ?_⟩
    · exact (hC ψ hψ).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have := hL.dist_le_mul ψ hψ ψ' hψ'
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨Cs, hCs, hs1, hs2⟩ := key (momTrunc g n₀) (by unfold momTrunc siteWt; fun_prop)
  obtain ⟨Cz, hCz, _, hz2⟩ := key (partTrunc g n₀) (by unfold partTrunc siteWt; fun_prop)
  refine ⟨Cs + Cs * Cz, by positivity, fun ψ hψ => ?_, fun ψ hψ ψ' hψ' => ?_⟩
  · have h1 := one_le_partTrunc hg hψ.1 n₀
    rw [abs_div, abs_of_pos (one_pos.trans_le h1)]
    refine (div_le_self (abs_nonneg _) h1).trans ((hs1 ψ hψ).trans ?_)
    have : 0 ≤ Cs * Cz := by positivity
    linarith
  · have h1 := one_le_partTrunc hg hψ.1 n₀
    have h2 := one_le_partTrunc hg hψ'.1 n₀
    set S := momTrunc g n₀ ψ
    set S' := momTrunc g n₀ ψ'
    set Z := partTrunc g n₀ ψ
    set Z' := partTrunc g n₀ ψ'
    have hZ : 0 < Z := one_pos.trans_le h1
    have hZ' : 0 < Z' := one_pos.trans_le h2
    have e : S / Z - S' / Z' = (S - S') / Z + S' * (Z' - Z) / (Z * Z') := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hZ, abs_of_pos (mul_pos hZ hZ'), add_mul]
    refine add_le_add ?_ ?_
    · exact (div_le_self (abs_nonneg _) h1).trans (hs2 ψ hψ ψ' hψ')
    · refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)).trans ?_
      rw [mul_assoc, abs_sub_comm Z' Z]
      exact mul_le_mul (hs1 ψ' hψ') (hz2 ψ hψ ψ' hψ') (abs_nonneg _) hCs

/-- In the mean, `η x` may be replaced by the one-site mean at the local fugacity, up to errors. -/
theorem local_equilibrium (hg : IsRate g gs g0) {a : ℝ} (ha : 0 < a) (b : ℝ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (τ : ℝ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N K Q : ℕ) [NeZero N], 0 < K → K ≤ N → ∀ (p : Site d N → ℝ),
      (∀ x, a ≤ p x) → (∀ x, p x ≤ b) → ∀ m : Config d N → ℝ, (∀ η, 0 ≤ m η) →
      ∑ η ∈ sector d N (Q + 1), m η ≤ 1 →
      (∀ ε' > 0, secAvg m (Q + 1) (fun η => ∑ x, if τ ε' < η x then (η x : ℝ) else 0) ≤
        ε' * (N : ℝ) ^ d) →
      ∀ B : Site d N → ℝ → ℝ, (∀ x, IsTest A C (B x)) →
      |secAvg m (Q + 1)
        (fun η => ∑ x, ((η x : ℝ) - siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) *
          B x (fluxAvg K g p η (siteEmbed x)))| ≤
        D * exchError K g p m Q b gs + ε * (N : ℝ) ^ d := by
  have hg0 := hg.slope_pos
  set Mm : ℝ := A / a / g0
  have hMm : 0 ≤ Mm := by positivity
  set ε₁ : ℝ := ε / (2 * (C + 1))
  set ε₂ : ℝ := ε / (2 * (C + 1) * (1 + Mm))
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_abs_momTrunc_div_sub_siteMean_le hg (A := A / a) (by positivity) hε₁
  set n₀ : ℕ := max n₁ (τ ε₂)
  obtain ⟨C₂, hC₂, hC₂b, hC₂l⟩ := exists_momTrunc_div_lip hg n₀ (A / a)
  choose D hD hDocc using fun n => exists_abs_occMean_sub_le (d := d) hg ha b hA n
  set C₃ : ℝ := C₂ + C₂ / a
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨∑ n ∈ Finset.range (n₀ + 1), (n * (D n * C) + D n * (2 * C * C₃)),
    Finset.sum_nonneg fun n _ => by have := hD n; positivity,
    fun N K Q _ hK hKN p hpa hpb m hm hm1 htail B hB => ?_⟩
  have hp0 : ∀ x, 0 < p x := fun x => ha.trans_le (hpa x)
  have hdiv : ∀ (x : Site d N) (φ : ℝ), φ ∈ Icc 0 A → φ / p x ∈ Icc 0 (A / a) := fun x φ hφ =>
    ⟨div_nonneg hφ.1 (hp0 x).le, div_le_div₀ hA hφ.2 ha (hpa x)⟩
  set Mt : ℝ → ℝ := fun ψ => momTrunc g n₀ ψ / partTrunc g n₀ ψ
  set B₂ : Site d N → ℝ → ℝ := fun x φ => B x φ * Mt (φ / p x)
  have hB₂ : ∀ x, IsTest A (2 * C * C₃) (B₂ x) := fun x => by
    refine (hB x).mul (h := fun φ => Mt (φ / p x)) hC₃ (fun φ hφ => ?_) fun φ hφ φ' hφ' => ?_
    · refine (hC₂b _ (hdiv x φ hφ)).trans ?_
      have : 0 ≤ C₂ / a := by positivity
      linarith
    · refine (hC₂l _ (hdiv x φ hφ) _ (hdiv x φ' hφ')).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (hp0 x), ← mul_div_assoc, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := div_le_div_of_nonneg_left hC₂ ha (hpa x)
      linarith
  -- the truncated identity
  have hmain : |∑ n ∈ Finset.range (n₀ + 1), (n * occMean K g p m Q n B - occMean K g p m Q n B₂)| ≤
      (∑ n ∈ Finset.range (n₀ + 1), (n * (D n * C) + D n * (2 * C * C₃))) *
        exchError K g p m Q b gs := by
    have e0 : ∑ n ∈ Finset.range (n₀ + 1),
        (n * occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B x φ) -
          occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B₂ x φ)) = 0 := by
      simp only [occMean, ← secAvg_const_mul, ← secAvg_sub, ← secAvg_sum]
      have : ∀ η : Config d N, ∑ n ∈ Finset.range (n₀ + 1),
          ((n : ℝ) * ∑ x, (if η x = 0 then 1 else 0) *
            (siteWt g (fluxAvg K g p η (siteEmbed x) / p x) n *
              B x (fluxAvg K g p η (siteEmbed x))) -
          ∑ x, (if η x = 0 then 1 else 0) *
            (siteWt g (fluxAvg K g p η (siteEmbed x) / p x) n *
              B₂ x (fluxAvg K g p η (siteEmbed x)))) =
          0 := by
        intro η
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : fluxAvg K g p η (siteEmbed x) ≤ A
        · set φ := fluxAvg K g p η (siteEmbed x)
          have hφ0 : 0 ≤ φ := fluxAvg_nonneg hg (fun x => (hp0 x).le) _ _
          have hZ := one_pos.trans_le (one_le_partTrunc hg (div_nonneg hφ0 (hp0 x).le) n₀)
          have e : ∀ n : ℕ,
              (n : ℝ) * ((if η x = 0 then 1 else 0) * (siteWt g (φ / p x) n * B x φ)) -
              (if η x = 0 then 1 else 0) * (siteWt g (φ / p x) n * B₂ x φ) =
              ((n : ℝ) * siteWt g (φ / p x) n) * ((if η x = 0 then 1 else 0) * B x φ) -
              siteWt g (φ / p x) n * ((if η x = 0 then 1 else 0) * B₂ x φ) := fun n => by ring
          simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul]
          change momTrunc g n₀ (φ / p x) * ((if η x = 0 then 1 else 0) * B x φ) -
            partTrunc g n₀ (φ / p x) * ((if η x = 0 then 1 else 0) * B₂ x φ) = 0
          simp only [B₂, Mt]
          field_simp
          ring
        · have h0 := (hB x).supp _ (le_of_not_ge hx)
          simp [B₂, h0]
      simp only [secAvg, this, mul_zero, Finset.sum_const_zero]
    rw [← sub_zero (∑ n ∈ Finset.range (n₀ + 1), _), ← e0, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have h1 := hDocc n N K Q hK hKN p hpa hpb m hm hm1 C B hB
    have h2 := hDocc n N K Q hK hKN p hpa hpb m hm hm1 _ B₂ hB₂
    have e : (n : ℝ) * occMean K g p m Q n B - occMean K g p m Q n B₂ -
        (n * occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B x φ) -
          occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B₂ x φ)) =
        n * (occMean K g p m Q n B -
          occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B x φ)) -
        (occMean K g p m Q n B₂ -
          occMean K g p m Q 0 (fun x φ => siteWt g (φ / p x) n * B₂ x φ)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  -- rewriting of the full sum
  have hsplit : ∀ η : Config d N, ∑ x, ((η x : ℝ) -
      siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) * B x (fluxAvg K g p η (siteEmbed x)) =
      ∑ n ∈ Finset.range (n₀ + 1), (n * ∑ x, (if η x = n then 1 else 0) *
        B x (fluxAvg K g p η (siteEmbed x)) - ∑ x, (if η x = n then 1 else 0) *
        B₂ x (fluxAvg K g p η (siteEmbed x))) +
      ∑ x, ((if η x ≤ n₀ then Mt (fluxAvg K g p η (siteEmbed x) / p x) else (η x : ℝ)) -
        siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) *
          B x (fluxAvg K g p η (siteEmbed x)) := by
    intro η
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    set φ := fluxAvg K g p η (siteEmbed x)
    have e : ∀ n : ℕ, (n : ℝ) * ((if η x = n then 1 else 0) * B x φ) -
        (if η x = n then 1 else 0) * B₂ x φ =
        if η x = n then ((n : ℝ) * B x φ - B₂ x φ) else 0 := fun n => by split_ifs <;> ring
    simp only [e, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs
    · simp only [B₂]; ring
    · ring
  have hrest : ∀ η : Config d N, |∑ x, ((if η x ≤ n₀ then Mt (fluxAvg K g p η (siteEmbed x) / p x)
      else (η x : ℝ)) - siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) *
        B x (fluxAvg K g p η (siteEmbed x))| ≤
      ε₁ * C * (N : ℝ) ^ d + C * (1 + Mm) * ∑ x, if τ ε₂ < η x then (η x : ℝ) else 0 := by
    intro η
    have hcard : ∑ _x : Site d N, ε₁ * C = ε₁ * C * (N : ℝ) ^ d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
        Finset.prod_const, nsmul_eq_mul]
      push_cast
      ring
    rw [← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    set φ := fluxAvg K g p η (siteEmbed x)
    have hφ0 : 0 ≤ φ := fluxAvg_nonneg hg (fun x => (hp0 x).le) _ _
    have hR : 0 ≤ C * (1 + Mm) * (if τ ε₂ < η x then (η x : ℝ) else 0) := by
      split_ifs <;> positivity
    by_cases hx : φ ≤ A
    · have hψ := hdiv x φ ⟨hφ0, hx⟩
      have hBx := (hB x).bound φ hφ0
      rw [abs_mul]
      split_ifs with h1 h2 h2
      · have := mul_le_mul (hn₁ n₀ (le_max_left _ _) _ hψ) hBx (abs_nonneg _) hε₁.le
        have h3 : 0 ≤ C * (1 + Mm) * (η x : ℝ) := by positivity
        linarith
      · have := mul_le_mul (hn₁ n₀ (le_max_left _ _) _ hψ) hBx (abs_nonneg _) hε₁.le
        linarith
      · have h3 : (1 : ℝ) ≤ η x := by
          have : 1 ≤ η x := by omega
          exact_mod_cast this
        have h4 := siteMean_nonneg hg hψ.1
        have h5 : siteMean g (φ / p x) ≤ Mm :=
          (siteMean_le hg hψ.1).trans (div_le_div_of_nonneg_right hψ.2 hg0.le)
        have h6 : |(η x : ℝ) - siteMean g (φ / p x)| ≤ (1 + Mm) * η x := by
          rw [abs_le]
          constructor <;> nlinarith
        have := mul_le_mul h6 hBx (abs_nonneg _) (by positivity)
        have h7 : 0 ≤ ε₁ * C := by positivity
        linarith
      · exact absurd ((le_max_right n₁ (τ ε₂)).trans (le_of_not_ge h1)) (by
          have h8 : τ ε₂ ≤ n₀ := le_max_right _ _
          omega)
    · have h0 := (hB x).supp φ (le_of_not_ge hx)
      rw [h0, mul_zero, abs_zero]
      have h7 : 0 ≤ ε₁ * C := by positivity
      linarith
  have e1 : secAvg m (Q + 1) (fun η => ∑ x, ((η x : ℝ) -
      siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) * B x (fluxAvg K g p η (siteEmbed x))) =
      ∑ n ∈ Finset.range (n₀ + 1), (n * occMean K g p m Q n B - occMean K g p m Q n B₂) +
      secAvg m (Q + 1) (fun η => ∑ x, ((if η x ≤ n₀ then Mt (fluxAvg K g p η (siteEmbed x) / p x)
        else (η x : ℝ)) - siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) *
          B x (fluxAvg K g p η (siteEmbed x))) := by
    rw [secAvg_congr fun η _ => hsplit η, secAvg_add]
    congr 1
    rw [secAvg_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [secAvg_sub, secAvg_const_mul]
    rfl
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add hmain ?_)
  refine (abs_secAvg_le hm fun η _ => hrest η).trans ?_
  rw [secAvg_add]
  have h1 := secAvg_const_le hm1 (show 0 ≤ ε₁ * C * (N : ℝ) ^ d by positivity)
  have h2 := mul_le_mul_of_nonneg_left (htail ε₂ hε₂) (show 0 ≤ C * (1 + Mm) by positivity)
  have hCC : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h3 : ε₁ * C ≤ ε / 2 := by
    have : ε₁ * C = ε / 2 * (C / (C + 1)) := by simp only [ε₁]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hCC
  have h4 : C * (1 + Mm) * ε₂ ≤ ε / 2 := by
    have : C * (1 + Mm) * ε₂ = ε / 2 * (C / (C + 1)) := by simp only [ε₂]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hCC
  have hn : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 hn
  have h6 := mul_le_mul_of_nonneg_right h4 hn
  refine (add_le_add h1 ((secAvg_const_mul m _ _).trans_le h2)).trans ?_
  linarith

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
