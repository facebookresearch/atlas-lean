/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Uniform

import Mathlib.Tactic

/-!
# Mean square of the smoothed exit rates

Sums over frequencies of the energy identities of the Fourier modes, with errors that vanish as the
lattice is refined, and a bound, uniform in the lattice, for the mean square of the smoothed exit
rates.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus InformationTheory
open scoped ENNReal Real

variable {d K : ℕ}

/-- The weighted sum `fejerSum` commutes with limits of its terms. -/
theorem tendsto_fejerSum {l : Filter ℕ} {f : ℕ → (Fin d → ℤ) → Bool → ℝ}
    {c : (Fin d → ℤ) → Bool → ℝ} (h : ∀ k σ, Tendsto (fun n => f n k σ) l (𝓝 (c k σ))) :
    Tendsto (fun n => fejerSum d K (f n)) l (𝓝 (fejerSum d K c)) :=
  (tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => h _ _).const_mul _

/-- The weighted sum `fejerSum` of zero terms is `0`. -/
theorem fejerSum_zero : fejerSum d K (fun _ _ => 0) = 0 := by simp [fejerSum]

/-- The weighted sum `fejerSum` of interval integrable terms is interval integrable. -/
theorem intervalIntegrable_fejerSum {T : ℝ} {f : (Fin d → ℤ) → Bool → ℝ → ℝ}
    (h : ∀ k σ, IntervalIntegrable (f k σ) volume 0 T) :
    IntervalIntegrable (fun s => fejerSum d K fun k σ => f k σ s) volume 0 T := by
  have h1 := IntervalIntegrable.sum (Finset.univ : Finset ((Fin d → Fin K × Fin K) × Bool))
    (f := fun P s => f (freq P.1) P.2 s) fun P _ => h (freq P.1) P.2
  refine (h1.const_mul ((1 / K : ℝ) ^ d)).congr fun s _ => ?_
  simp only [fejerSum, Finset.sum_apply]
  rw [Fintype.sum_prod_type]

/-- The weighted sum `fejerSum` of interval integrable terms commutes with the time integral. -/
theorem integral_fejerSum {T : ℝ} {f : (Fin d → ℤ) → Bool → ℝ → ℝ}
    (h : ∀ k σ, IntervalIntegrable (f k σ) volume 0 T) :
    ∫ s in (0)..T, fejerSum d K (fun k σ => f k σ s) = fejerSum d K fun k σ =>
      ∫ s in (0)..T, f k σ s := by
  have h1 : ∀ s, fejerSum d K (fun k σ => f k σ s) = (1 / K : ℝ) ^ d *
      ∑ P : (Fin d → Fin K × Fin K) × Bool, f (freq P.1) P.2 s := fun s => by
    rw [fejerSum, Fintype.sum_prod_type]
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun P _ => h _ _,
    fejerSum, Fintype.sum_prod_type]

/-- The weighted sum `fejerSum` commutes with `sectorMean`. -/
theorem sectorMean_fejerSum (μ : (N : ℕ) → ℝ → Measure (Config d N)) (L n : ℕ) (t : ℝ)
    (F : (Fin d → ℤ) → Bool → Config d (n + 1) → ℝ) :
    sectorMean μ L n t (fun η => fejerSum d K fun k σ => F k σ η) =
      fejerSum d K fun k σ => sectorMean μ L n t (F k σ) := by
  simp only [sectorMean, fejerSum]
  rw [secAvg_const_mul, secAvg_sum]
  congr 1
  exact Finset.sum_congr rfl fun P _ => secAvg_sum _ _ _

private theorem sum_flux_mul_trigSum {N : ℕ} (g : ℕ → ℝ) (p : Site d N → ℝ)
    (c : (Fin d → ℤ) → Bool → ℝ) (η : Config d N) :
    (∑ x : Site d N, flux g p η x * trigSum K c (siteEmbed x)) / (N : ℝ) ^ d =
      fejerSum d K fun k σ => fluxMode g p k σ η * c k σ := by
  simp only [trigSum, fejerSum, fluxMode, div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc']
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ => by ring

-- The square mean of the smoothed exit rates is controlled by their pairing with the configuration.
private theorem integral_sq_fluxAvg_le {N : ℕ} [NeZero N] {g : ℕ → ℝ} {gs g0 b : ℝ}
    (hg : IsRate g gs g0) {p : Site d N → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b) (hK : 0 < K)
    (η : Config d N) :
    ∫ u, fluxAvg K g p η u ^ 2 ∂torusVolume d ≤
      b * gs * fejerSum d K fun k σ => densityMode k σ η * fluxMode g p k σ η := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have hb : 0 ≤ b := (hp0 (fun _ => 0)).trans (hpb _)
  have h1 := integral_sq_sum_modes_le hK fun k σ => fluxMode g p k σ η
  have h2 : ∀ u, fluxAvg K g p η u = (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      mode (freq P) σ u * fluxMode g p (freq P) σ η := fun u => fluxAvg_eq_trigSum p η u
  simp only [h2]
  refine h1.trans ?_
  have h3 := sum_flux_mul_trigSum (K := K) g p (fun k σ => fluxMode g p k σ η) η
  have h4 := sum_mul_trigSum (K := K) (fun k σ => fluxMode g p k σ η) η
  rw [← h4]
  have h5 : (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ, fluxMode g p (freq P) σ η ^ 2 =
      (∑ x : Site d N, flux g p η x * trigSum K (fun k σ => fluxMode g p k σ η) (siteEmbed x)) /
        (N : ℝ) ^ d := by
    rw [h3, fejerSum]
    simp only [sq]
  rw [h5, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hn.le
  rw [← fluxAvg_eq_trigSum, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (fluxAvg_nonneg hg hp0 η _)
  rw [flux, mul_assoc]
  exact mul_le_mul (hpb x) (hg.le_mul _) (hg.nonneg _) hb

namespace LimitSol

variable {a b gs g0 : ℝ} {ρ Ψ : ℝ → Torus d → ℝ}

/-- The modes of the density of a `LimitSol` are continuous in time on `[0, T]`. -/
theorem continuousOn_coef_ρ (h : LimitSol d a b gs g0 ρ Ψ) (k : Fin d → ℤ) (σ : Bool) {T : ℝ}
    (hT : 0 ≤ T) :
    ContinuousOn (fun s => ∫ u, mode k σ u * ρ s u ∂torusVolume d) (uIcc 0 T) := by
  have h1 : ContinuousOn (fun t => ∫ u, mode k σ u * ρ 0 u ∂torusVolume d -
      symb k * ∫ s in (0)..t, ∫ u, mode k σ u * Ψ s u ∂torusVolume d) (uIcc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' (h.intervalIntegrable_coef_Ψ k σ hT)
        (by simp)))
  refine h1.congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  exact h.weak k σ t ht.1

-- The Fejér energy of the initial density is bounded uniformly in the number of frequencies.
private theorem exists_fejerSum_sq_init_le (h : LimitSol d a b gs g0 ρ Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K →
      fejerSum d K (fun k σ => (∫ u, mode k σ u * ρ 0 u ∂torusVolume d) ^ 2) ≤ C := by
  obtain ⟨M, hM⟩ := h.bdd 0
  set m₀ := ∫ u, ρ 0 u ∂torusVolume d
  have hm₀ : 0 ≤ m₀ := h.mass_nonneg'
  have hM0 : 0 ≤ M := by
    obtain ⟨u, hu⟩ := hM.exists
    exact (h.ρ_nonneg 0 u).trans hu
  refine ⟨M * m₀, by positivity, fun K hK => ?_⟩
  have h1 := integral_mul_trigSum (K := K) (fun k σ => ∫ w, mode k σ w * ρ 0 w ∂torusVolume d)
    (h.int_ρ 0)
  simp only [← smooth_eq_trigSum (h.int_ρ 0)] at h1
  simp only [sq]
  rw [← h1]
  have h2 : ∫ u, ρ 0 u * smooth K (ρ 0) u ∂torusVolume d ≤ ∫ u, M * ρ 0 u ∂torusVolume d := by
    refine integral_mono (integrable_mul_continuous (h.int_ρ 0) (continuous_smooth K (h.int_ρ 0)))
      ((h.int_ρ 0).const_mul M) fun u => ?_
    simp only
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (smooth_le_of_ae hK (h.int_ρ 0) hM u) (h.ρ_nonneg 0 u)
  rwa [integral_const_mul] at h2

end LimitSol

/-- The quantity `T (2 |λ - λ_n| (L + R') b gs L + 2 λ b gs L / (n + 1)ᵈ)`, where `λ = symb k` and
`λ_n = symbN (n + 1) k`. -/
noncomputable def modeError (b gs L R' T : ℝ) (n : ℕ) (k : Fin d → ℤ) : ℝ :=
  T * (2 * |symb k - symbN (n + 1) k| * ((L + R') * (b * gs * L)) +
    2 * symb k * (b * gs * L) / ((n + 1 : ℕ) : ℝ) ^ d)

/-- For `d ≥ 1`, the error `modeError` tends to `0` as the lattice is refined. -/
theorem tendsto_modeError (hd : 1 ≤ d) (b gs L R' T : ℝ) (k : Fin d → ℤ) :
    Tendsto (fun n => modeError b gs L R' T n k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => |symb k - symbN (n + 1) k|) atTop (𝓝 0) := by
    have := ((tendsto_symbN k).comp (tendsto_add_atTop_nat 1)).const_sub (symb k)
    rw [sub_self] at this
    simpa using this.abs
  have h2 : Tendsto (fun n : ℕ => 2 * symb k * (b * gs * L) / ((n + 1 : ℕ) : ℝ) ^ d) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact h3.const_div_atTop _
  have h4 := (((h1.const_mul 2).mul_const ((L + R') * (b * gs * L))).add h2).const_mul T
  simpa [modeError] using h4

namespace Setup

variable {g : ℕ → ℝ} {gs g0 a b φ0 C0 : ℝ} {p : (N : ℕ) → Site d N → ℝ}
  {μ0 : (N : ℕ) → Measure (Config d N)} {μ : (N : ℕ) → ℝ → Measure (Config d N)}

/-- The `sectorMean` of a nonnegative function is nonnegative. -/
theorem sectorMean_nonneg {L n : ℕ} {t : ℝ} {F : Config d (n + 1) → ℝ} (h : ∀ η, 0 ≤ F η) :
    0 ≤ sectorMean μ L n t F := secAvg_nonneg (mass_nonneg _) fun η _ => h η

/-- In a `Setup`, the error `modeError` is nonnegative for nonnegative `L`, `R'` and `T`. -/
theorem modeError_nonneg (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) {L R' T : ℝ} (hL : 0 ≤ L)
    (hR : 0 ≤ R') (hT : 0 ≤ T) (n : ℕ) (k : Fin d → ℤ) : 0 ≤ modeError b gs L R' T n k := by
  have h1 := S.bgs_nonneg
  have h2 := symb_nonneg k
  unfold modeError
  positivity

/-- Energy inequality for one mode, on the lattice of size `n + 1 ≥ 3`. -/
theorem mode_energy (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (k : Fin d → ℤ) (σ : Bool) {T : ℝ} (hT : 0 ≤ T) {r ψ : ℝ → ℝ} {R' : ℝ}
    (hr : ∀ t ∈ Icc 0 T, r t = r 0 - symb k * ∫ s in (0)..t, ψ s)
    (hψ : IntervalIntegrable ψ volume 0 T) (hR : ∀ t ∈ Icc 0 T, |r t| ≤ R') :
    |sectorMean μ L n T (fun η => (densityMode k σ η - r T) ^ 2) -
      sectorMean μ L n 0 (fun η => (densityMode k σ η - r 0) ^ 2) +
      2 * symb k * ∫ s in (0)..T, sectorMean μ L n s
        (fun η => (densityMode k σ η - r s) * (fluxMode g (p (n + 1)) k σ η - ψ s))| ≤
      modeError b gs L R' T n k := by
  have := S.prob (n + 1)
  exact IsZeroRangeEvolution.abs_mode_energy_le (by omega) S.rate
    (fun x => (S.p_pos (n + 1) x).le) (S.p_le (n + 1)) (S.evol (n + 1)) (Nat.cast_nonneg L)
    (by push_cast; exact le_rfl) k σ hT hr hψ hR

/-- The `sectorMean` of a function is integrable in time on `[0, T]`. -/
theorem intervalIntegrable_sectorMean (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L n : ℕ)
    (F : Config d (n + 1) → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => sectorMean μ L n s F) volume 0 T := by
  have := S.prob (n + 1)
  exact IsZeroRangeEvolution.intervalIntegrable_secAvg (S.evol (n + 1)) _ F hT

-- Bound for the time-integrated pairing of one mode of the density and of the exit rates.
private theorem integral_mode_pair_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L : ℕ) {T : ℝ}
    (hT : 0 ≤ T) {n : ℕ} (hn2 : 2 ≤ n) (k : Fin d → ℤ) (σ : Bool) (c : ℝ) :
    ∫ s in (0)..T, sectorMean μ L n s (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η) ≤
      (2 * sectorMean μ L n 0 (fun η => (densityMode k σ η - c) ^ 2) + modeError b gs L 0 T n k) +
        (2 * c ^ 2 + if k = 0 then T * (L * (b * gs * L)) else 0) := by
  have := S.prob (n + 1)
  have hbg := S.bgs_nonneg
  have hp0 : ∀ x, 0 ≤ p (n + 1) x := fun x => (S.p_pos (n + 1) x).le
  have hE0 : 0 ≤ sectorMean μ L n 0 (fun η => (densityMode k σ η - c) ^ 2) :=
      sectorMean_nonneg fun η => sq_nonneg _
  have he0 : 0 ≤ modeError b gs L 0 T n k := S.modeError_nonneg (Nat.cast_nonneg L) le_rfl hT n k
  split_ifs with hk
  · have h1 : ∫ s in (0)..T,
    sectorMean μ L n s (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η) ≤
        ∫ _s in (0)..T, (L : ℝ) * (b * gs * L) := by
      refine intervalIntegral.integral_mono_on hT (S.intervalIntegrable_sectorMean L n _ hT)
        intervalIntegrable_const fun s _ => ?_
      refine (secAvg_mono (mass_nonneg _) fun η hη => ?_).trans
        (secAvg_const_le (S.sum_mass_le (n + 1) s _) (by positivity))
      have hQ : ((L * (n + 1) ^ d : ℕ) : ℝ) ≤ (L : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by
        push_cast; exact le_rfl
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_densityMode_le k σ hQ hη)
        (abs_fluxMode_le S.rate hp0 (S.p_le (n + 1)) k σ hQ hη)
        (abs_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith [sq_nonneg c]
  · have h1 := S.mode_energy L hn2 k σ hT (r := fun _ => 0) (ψ := fun _ => 0) (R' := 0)
      (by simp) (by simp) (by simp)
    simp only [sub_zero] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : 0 ≤ sectorMean μ L n T (fun η => densityMode k σ η ^ 2) := sectorMean_nonneg fun η =>
        sq_nonneg _
    have h4 : sectorMean μ L n 0 (fun η => densityMode k σ η ^ 2) ≤
        2 * sectorMean μ L n 0 (fun η => (densityMode k σ η - c) ^ 2) + 2 * c ^ 2 := by
      have h5 : sectorMean μ L n 0 (fun η => densityMode k σ η ^ 2) ≤
          sectorMean μ L n 0 (fun η => 2 * (densityMode k σ η - c) ^ 2 + 2 * c ^ 2) :=
        secAvg_mono (mass_nonneg _) fun η _ => by nlinarith [sq_nonneg (densityMode k σ η - 2 * c)]
      refine h5.trans ?_
      rw [sectorMean, secAvg_add, secAvg_const_mul]
      exact add_le_add_right (secAvg_const_le (S.sum_mass_le (n + 1) 0 _) (by positivity)) _
    have h6 := one_le_symb hk
    set I := ∫ s in (0)..T,
        sectorMean μ L n s (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η)
    have h7 : 0 ≤ c ^ 2 := sq_nonneg c
    rcases le_or_gt I 0 with hI | hI
    · linarith
    · have h8 : I ≤ 2 * symb k * I := le_mul_of_one_le_left hI.le (by linarith)
      linarith

/-- The time-integrated square mean of `fluxAvg K` is bounded for large `n`, uniformly in `K`. -/
theorem exists_sq_fluxAvg_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (hd : 1 ≤ d) (L : ℕ) {T : ℝ}
    (hT : 0 ≤ T) {ρ Ψ : ℝ → Torus d → ℝ} (h : LimitSol d a b gs g0 ρ Ψ)
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → ∀ᶠ n in atTop,
      ∫ s in (0)..T, sectorMean μ L n s
        (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d) ≤ C := by
  obtain ⟨C₁, hC₁, hC₁K⟩ := h.exists_fejerSum_sq_init_le
  have hbg := S.bgs_nonneg
  set Z : ℝ := T * (L * (b * gs * L))
  have hZ : 0 ≤ Z := by positivity
  refine ⟨b * gs * (2 * C₁ + 2 * Z + 1), by positivity, fun K hK => ?_⟩
  set c : (Fin d → ℤ) → Bool → ℝ := fun k σ => ∫ u, mode k σ u * ρ 0 u ∂torusVolume d
  have hlim : Tendsto (fun n => fejerSum d K fun k σ =>
      2 * sectorMean μ L n 0 (fun η => (densityMode k σ η - c k σ) ^ 2) + modeError b gs L 0 T n k)
        atTop (𝓝 0) := by
    have := tendsto_fejerSum (d := d) (K := K) (c := fun _ _ => 0) (l := atTop)
      (f := fun n k σ =>
        2 * sectorMean μ L n 0 (fun η => (densityMode k σ η - c k σ) ^ 2) +
          modeError b gs L 0 T n k)
      fun k σ => by
        simpa using ((S.tendsto_init L hprof k σ).const_mul 2).add
          (tendsto_modeError hd b gs L 0 T k)
    rwa [fejerSum_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 2] with n hn1 hn2
  have hp0 : ∀ x, 0 ≤ p (n + 1) x := fun x => (S.p_pos (n + 1) x).le
  have hint : ∀ k σ, IntervalIntegrable (fun s => sectorMean μ L n s
      (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η)) volume 0 T := fun k σ =>
    S.intervalIntegrable_sectorMean L n _ hT
  have hsum : ∀ s, sectorMean μ L n s
      (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d) ≤
      b * gs * fejerSum d K fun k σ =>
        sectorMean μ L n s (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η) := by
    intro s
    refine (secAvg_mono (mass_nonneg _) fun η _ =>
      integral_sq_fluxAvg_le S.rate hp0 (S.p_le (n + 1)) hK η).trans (le_of_eq ?_)
    rw [secAvg_const_mul]
    congr 1
    exact sectorMean_fejerSum μ L n s _
  have h1 : ∫ s in (0)..T, sectorMean μ L n s
      (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d) ≤
      ∫ s in (0)..T, b * gs * fejerSum d K fun k σ =>
        sectorMean μ L n s (fun η => densityMode k σ η * fluxMode g (p (n + 1)) k σ η) :=
    intervalIntegral.integral_mono_on hT (S.intervalIntegrable_sectorMean L n _ hT)
      ((intervalIntegrable_fejerSum hint).const_mul _) fun s _ => hsum s
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_fejerSum hint]
  refine mul_le_mul_of_nonneg_left ((fejerSum_mono fun k σ =>
    S.integral_mode_pair_le L hT hn2 k σ (c k σ)).trans ?_) hbg
  rw [fejerSum_add, fejerSum_add (c := fun k σ => 2 * c k σ ^ 2), fejerSum_const_mul,
    fejerSum_ite_eq_zero hK]
  have h2 := hC₁K K hK
  linarith

end Setup

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
