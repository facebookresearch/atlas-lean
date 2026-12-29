/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.TimeLimits

import Mathlib.Tactic

/-!
# Estimates uniform in the lattice

Zero-range evolutions on all lattices, started with relative entropy of the order of the number of
sites: a bound for the discrepancy of the hole weights, uniform integrability, and convergence of
the initial Fourier modes.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus InformationTheory
open scoped ENNReal Real

variable {d : ℕ}

/-- Zero-range evolutions `μ N` on all the lattices, with a jump rate as in `IsRate`, environments
`p N` with values in `[a, b]`, where `a > 0`, and initial laws `μ0 N` whose relative entropy with
respect to the grand-canonical measure of fugacity `φ0 > 0` is at most `C0 Nᵈ`. -/
structure Setup (d : ℕ) (g : ℕ → ℝ) (gs g0 a b φ0 C0 : ℝ) (p : (N : ℕ) → Site d N → ℝ)
    (μ0 : (N : ℕ) → Measure (Config d N)) (μ : (N : ℕ) → ℝ → Measure (Config d N)) : Prop where
  /-- The jump rate is as in `IsRate`. -/
  rate : IsRate g gs g0
  /-- The lower bound `a` of the environments is positive. -/
  a_pos : 0 < a
  /-- The environments are at least `a`. -/
  p_ge : ∀ N x, a ≤ p N x
  /-- The environments are at most `b`. -/
  p_le : ∀ N x, p N x ≤ b
  /-- The reference fugacity is positive. -/
  φ_pos : 0 < φ0
  /-- The entropy constant is nonnegative. -/
  C_nonneg : 0 ≤ C0
  /-- The laws at all times are probability measures. -/
  prob : ∀ N t, IsProbabilityMeasure (μ N t)
  /-- The laws are zero-range evolutions started from the initial laws. -/
  evol : ∀ N, IsZeroRangeEvolution g (p N) (μ0 N) (μ N)
  /-- The initial laws have relative entropy at most `C0 Nᵈ` to the grand-canonical measures. -/
  ent : ∀ N, klDiv (μ0 N) (grandCan g (p N) φ0) ≤ ENNReal.ofReal (C0 * (N : ℝ) ^ d)

/-- Sum of `F` times the probability at time `t`, on the lattice of size `n + 1`, over the
configurations with at most `L (n + 1)ᵈ` particles. -/
noncomputable def sectorMean (μ : (N : ℕ) → ℝ → Measure (Config d N)) (L n : ℕ) (t : ℝ)
    (F : Config d (n + 1) → ℝ) : ℝ :=
  secAvg (mass (μ (n + 1) t)) (L * (n + 1) ^ d) F

private theorem secAvg_indicator_le {N : ℕ} (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (Q : ℕ) (A : Set (Config d N)) :
    secAvg (mass μ) Q (A.indicator fun _ => 1) ≤ μ.real A := by
  rw [← integral_indicator_sector, Set.indicator_indicator, integral_indicator_const]
  · simp only [smul_eq_mul, mul_one]
    exact measureReal_mono Set.inter_subset_right
  · exact (Set.to_countable _).measurableSet

namespace Setup

variable {g : ℕ → ℝ} {gs g0 a b φ0 C0 : ℝ} {p : (N : ℕ) → Site d N → ℝ}
  {μ0 : (N : ℕ) → Measure (Config d N)} {μ : (N : ℕ) → ℝ → Measure (Config d N)}

/-- The environments of a `Setup` are positive. -/
theorem p_pos (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (N : ℕ) (x : Site d N) : 0 < p N x :=
  S.a_pos.trans_le (S.p_ge N x)

private theorem b_pos (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) : 0 < b :=
  (S.p_pos 1 fun _ => 0).trans_le (S.p_le 1 _)

/-- The constant `b * gs` of a `Setup` is nonnegative. -/
theorem bgs_nonneg (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) : 0 ≤ b * gs :=
  mul_nonneg S.b_pos.le S.rate.lip_pos.le

/-- The initial laws of a `Setup` are probability measures. -/
theorem prob0 (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (N : ℕ) : IsProbabilityMeasure (μ0 N) := by
  rw [← (S.evol N).1]; exact S.prob N 0

private theorem ent_init_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (N : ℕ)
    (A : Finset (Config d N)) :
    Internal.ent (gcWeight g (p N) φ0) (mass (μ0 N)) A ≤ C0 * (N : ℝ) ^ d + 2 := by
  have := S.prob0 N
  have h1 : ∀ x, IsProbabilityMeasure (siteLaw g ((p N x)⁻¹ * φ0)) := fun x =>
    isProbabilityMeasure_siteLaw S.rate (mul_pos (inv_pos.2 (S.p_pos N x)) S.φ_pos).le
  have h2 : IsProbabilityMeasure (grandCan g (p N) φ0) := by unfold grandCan; infer_instance
  have h3 : mass (grandCan g (p N) φ0) = gcWeight g (p N) φ0 :=
    funext fun η => mass_grandCan S.rate (S.p_pos N) S.φ_pos η
  have h4 := ent_le_of_klDiv_le (μ := μ0 N) (ν := grandCan g (p N) φ0) (fun η => by
    rw [h3]; exact gcWeight_pos S.rate (S.p_pos N) S.φ_pos η)
    (mul_nonneg S.C_nonneg (by positivity)) (S.ent N) A
  rwa [h3] at h4

/-- In a `Setup`, the masses of the configurations of a sector add up to at most `1`. -/
theorem sum_mass_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (N : ℕ) (t : ℝ) (Q : ℕ) :
    ∑ η ∈ sector d N Q, mass (μ N t) η ≤ 1 := by
  have := S.prob N t
  rw [sum_mass_sector]; exact measureReal_le_one

/-- The time integral of `N * exch` is at most `C * N ^ d`, with the same `C` for every `N ≥ 3`. -/
theorem exists_exch_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 2, ∀ Q, L * (n + 1) ^ d = Q + 1 →
      ∫ s in (0)..T, ((n + 1 : ℕ) : ℝ) * exch g (p (n + 1)) (mass (μ (n + 1) s)) Q ≤
        C * ((n + 1 : ℕ) : ℝ) ^ d := by
  have hbg := S.bgs_nonneg
  have hφ := S.φ_pos.le
  have hC := S.C_nonneg
  refine ⟨C0 + 2 + 2 * d * (b * gs * L + φ0) * T, by positivity, fun n hn Q hQ => ?_⟩
  have := S.prob (n + 1)
  have h1 := IsZeroRangeEvolution.two_mul_integral_exch_le (by omega) S.rate (S.p_pos (n + 1))
    (S.p_le (n + 1)) S.φ_pos (S.evol (n + 1)) Q hT
  have h2 := S.ent_init_le (n + 1) (sector d (n + 1) (Q + 1))
  have hN1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ d :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.succ_le_succ (Nat.zero_le n)))
  have hQ' : (Q : ℝ) + 1 = L * ((n + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hQ.symm
  rw [hQ'] at h1
  rw [intervalIntegral.integral_const_mul]
  have h3 : 0 ≤ ∫ s in (0)..T, exch g (p (n + 1)) (mass (μ (n + 1) s)) Q :=
    intervalIntegral.integral_nonneg hT fun s _ => exch_nonneg _ _
  have h4 : 0 ≤ ((n + 1 : ℕ) : ℝ) * ∫ s in (0)..T, exch g (p (n + 1)) (mass (μ (n + 1) s)) Q :=
    mul_nonneg (Nat.cast_nonneg _) h3
  nlinarith

/-- The occupation numbers are uniformly integrable, uniformly in the lattice and in time. -/
theorem exists_tail (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) {L : ℕ} (hL : 0 < L) :
    ∃ τ : ℝ → ℕ, ∀ ε' > 0, ∀ n ≥ 2, ∀ s ≥ 0,
      sectorMean μ L n s (fun η => ∑ x, if τ ε' < η x then (η x : ℝ) else 0) ≤
        ε' * ((n + 1 : ℕ) : ℝ) ^ d := by
  have h1 : ∀ ε' : ℝ, ∃ n₁ : ℕ, 0 < ε' → ∀ n ≥ 2, ∀ s ≥ 0,
      sectorMean μ L n s (fun η => ∑ x, if n₁ < η x then (η x : ℝ) else 0) ≤
        ε' * ((n + 1 : ℕ) : ℝ) ^ d := by
    intro ε'
    by_cases hε : 0 < ε'
    · obtain ⟨n₁, hn₁⟩ := exists_tail_le (d := d) S.rate S.a_pos S.φ_pos S.C_nonneg hε
      refine ⟨n₁, fun _ n hn s hs => ?_⟩
      have := S.prob (n + 1)
      obtain ⟨Q, hQ⟩ : ∃ Q, L * (n + 1) ^ d = Q + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by positivity)
      refine hn₁ (n + 1) (p (n + 1)) (S.p_ge (n + 1)) _ _ (mass_nonneg _)
        (S.sum_mass_le (n + 1) s _) ?_
      rw [hQ]
      exact (IsZeroRangeEvolution.ent_le (by omega) S.rate (S.p_pos (n + 1)) S.φ_pos
        (S.evol (n + 1)) Q hs).trans (S.ent_init_le (n + 1) _)
    · exact ⟨0, fun h => absurd h hε⟩
  choose τ hτ using h1
  exact ⟨τ, fun ε' hε' => hτ ε' hε'⟩

/-- The `sectorMean` of the squared error of each initial Fourier mode tends to `0`. -/
theorem tendsto_init (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L : ℕ) {r₀ : Torus d → ℝ}
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G r₀|}) atTop (𝓝 0))
    (k : Fin d → ℤ) (σ : Bool) :
    Tendsto (fun n => sectorMean μ L n 0 fun η =>
      (densityMode k σ η - ∫ u, mode k σ u * r₀ u ∂torusVolume d) ^ 2)
      atTop (𝓝 0) := by
  set c := ∫ u, mode k σ u * r₀ u ∂torusVolume d
  set B : ℝ := (L + |c|) ^ 2
  have hX : ∀ (n : ℕ) (η : Config d (n + 1)), empiricalMean (mode k σ) η - macroMean (mode k σ) r₀ =
      densityMode k σ η - c := by
    intro n η
    simp only [empiricalMean, macroMean, densityMode, c]
    congr 2
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hnn : ∀ n, 0 ≤ sectorMean μ L n 0 fun η => (densityMode k σ η - c) ^ 2 := fun n =>
    secAvg_nonneg (mass_nonneg _) fun η _ => sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := √(ε / 2)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
  have h1 : Tendsto (fun n : ℕ => B * (μ0 (n + 1)).real
      {η | δ ≤ |empiricalMean (mode k σ) η - macroMean (mode k σ) r₀|}) atTop (𝓝 0) := by
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((hprof (mode k σ) δ hδ).comp (tendsto_add_atTop_nat 1))).const_mul B
    rw [ENNReal.toReal_zero, mul_zero] at h2
    exact h2
  obtain ⟨n₀, hn₀⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
  have := S.prob (n + 1)
  have := S.prob0 (n + 1)
  have h3 := hn₀ n hn
  set A : Set (Config d (n + 1)) :=
    {η | δ ≤ |empiricalMean (mode k σ) η - macroMean (mode k σ) r₀|}
  have h4 : sectorMean μ L n 0 (fun η => (densityMode k σ η - c) ^ 2) ≤
      ε / 2 + B * (μ0 (n + 1)).real A := by
    rw [sectorMean, (S.evol (n + 1)).1]
    have h5 : secAvg (mass (μ0 (n + 1))) (L * (n + 1) ^ d) (fun η => (densityMode k σ η - c) ^ 2) ≤
        secAvg (mass (μ0 (n + 1))) (L * (n + 1) ^ d)
          (fun η => ε / 2 + B * A.indicator (fun _ => 1) η) := by
      refine secAvg_mono (mass_nonneg _) fun η hη => ?_
      by_cases hA : η ∈ A
      · rw [Set.indicator_of_mem hA, mul_one]
        have h6 : |densityMode k σ η - c| ≤ L + |c| :=
          (abs_sub _ _).trans
            (add_le_add_left (abs_densityMode_le k σ (by push_cast; exact le_rfl) hη) _)
        have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
        rw [sq_abs] at h7
        linarith
      · rw [Set.indicator_of_notMem hA, mul_zero, add_zero, ← hδ2]
        have h6 : |densityMode k σ η - c| ≤ δ := by
          rw [← hX]
          exact (not_le.1 hA).le
        have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
        rwa [sq_abs] at h7
    refine h5.trans ?_
    rw [secAvg_add, secAvg_const_mul]
    refine add_le_add (secAvg_const_le ?_ (by positivity)) (mul_le_mul_of_nonneg_left
      (secAvg_indicator_le _ _ _) (by positivity))
    rw [sum_mass_sector]; exact measureReal_le_one
  linarith

end Setup

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
