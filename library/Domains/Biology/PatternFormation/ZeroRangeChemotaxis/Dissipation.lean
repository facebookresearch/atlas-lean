/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Entropy

import Mathlib.Tactic

/-!
# Entropy dissipation along a zero-range evolution

Monotonicity in time of the regularised relative entropy, a bound for the time integral of the
discrepancy `exch` of the hole weights, and uniform integrability of the occupation numbers.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal

variable {d N : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

section Evolution

variable {p : Site d N → ℝ} {μ0 : Measure (Config d N)} {μ : ℝ → Measure (Config d N)}
  [∀ t, IsProbabilityMeasure (μ t)]

private theorem secAvg_single (m : Config d N → ℝ) {Q : ℕ} {η : Config d N}
    (hη : η ∈ sector d N Q) : secAvg m Q (Pi.single η 1) = m η := by
  classical
  rw [secAvg, Finset.sum_eq_single η]
  · simp
  · intro ζ _ hζ
    simp [Pi.single_eq_of_ne hζ]
  · exact fun h => absurd hη h

/-- Along a zero-range evolution, the mass of a configuration is continuous in time on `[0, ∞)`. -/
theorem IsZeroRangeEvolution.continuousOn_mass (h : IsZeroRangeEvolution g p μ0 μ)
    (η : Config d N) : ContinuousOn (fun s => mass (μ s) η) (Ici 0) := by
  have h1 := IsZeroRangeEvolution.continuousOn_secAvg h (∑ x, η x) (Pi.single η 1)
  simpa only [secAvg_single _ (mem_sector.2 le_rfl)] using h1

private theorem IsZeroRangeEvolution.hasDerivAt_mass (hg : g 0 = 0)
    (h : IsZeroRangeEvolution g p μ0 μ) {Q : ℕ} {η : Config d N} (hη : η ∈ sector d N Q) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s => mass (μ s) η)
      (secAvg (mass (μ t)) Q (zeroRangeGen g p (Pi.single η 1))) t := by
  have h1 := IsZeroRangeEvolution.hasDerivAt_secAvg hg h Q (Pi.single η 1) ht
  simpa only [secAvg_single _ hη] using h1

private theorem IsZeroRangeEvolution.sum_mul_secAvg_single (hg : g 0 = 0)
    (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ) (F : Config d N → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ η ∈ sector d N Q, F η * secAvg (mass (μ t)) Q (zeroRangeGen g p (Pi.single η 1)) =
      secAvg (mass (μ t)) Q (zeroRangeGen g p F) := by
  have h1 : HasDerivAt (fun s => ∑ η ∈ sector d N Q, F η * mass (μ s) η)
      (∑ η ∈ sector d N Q, F η * secAvg (mass (μ t)) Q (zeroRangeGen g p (Pi.single η 1))) t :=
    HasDerivAt.fun_sum fun η hη => (IsZeroRangeEvolution.hasDerivAt_mass hg h hη ht).const_mul _
  refine h1.unique ?_
  have h2 := IsZeroRangeEvolution.hasDerivAt_secAvg hg h Q F ht
  simpa only [secAvg, mul_comm] using h2

variable [NeZero N]

/-- Under `IsRate`, for `0 ≤ p ≤ b` and `m ≥ 0` of total `≤ 1`, `hole` sums to `≤ b gs (Q + 1)`. -/
theorem sum_sum_hole_le (hg : IsRate g gs g0) {b : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b)
    {m : Config d N → ℝ} (hm : ∀ η, 0 ≤ m η) {Q : ℕ} (hm1 : ∑ η ∈ sector d N (Q + 1), m η ≤ 1) :
    ∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ ≤ b * gs * (Q + 1) := by
  have h1 : ∀ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ =
      ∑ η ∈ sector d N (Q + 1), m η * flux g p η x := by
    intro x
    have := sum_sector_flux hg.zero p m x Q fun _ => 1
    simpa using this.symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hb : 0 ≤ b := (hp0 (fun _ => 0)).trans (hpb _)
  have hgs := hg.lip_pos.le
  calc ∑ η ∈ sector d N (Q + 1), ∑ x, m η * flux g p η x
      ≤ ∑ η ∈ sector d N (Q + 1), m η * (b * gs * (Q + 1)) := by
        refine Finset.sum_le_sum fun η hη => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hm η)
        have h2 : ((∑ x, η x : ℕ) : ℝ) ≤ (Q + 1 : ℕ) := Nat.cast_le.2 (mem_sector.1 hη)
        push_cast at h2
        calc ∑ x, flux g p η x ≤ ∑ x, b * gs * (η x : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [flux, mul_assoc]
              exact mul_le_mul (hpb x) (hg.le_mul _) (hg.nonneg _) hb
          _ = b * gs * ∑ x, (η x : ℝ) := by rw [Finset.mul_sum]
          _ ≤ b * gs * (Q + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (∑ η ∈ sector d N (Q + 1), m η) * (b * gs * (Q + 1)) := by rw [Finset.sum_mul]
    _ ≤ b * gs * (Q + 1) := mul_le_of_le_one_left (by positivity) hm1

omit [NeZero N] in
/-- Under `IsRate`, the `hole` weights of nonnegative `p` and `m` are nonnegative. -/
theorem hole_nonneg (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x)
    {m : Config d N → ℝ} (hm : ∀ η, 0 ≤ m η) (x : Site d N) (ξ : Config d N) :
    0 ≤ hole g p m x ξ :=
  mul_nonneg (mul_nonneg (hp0 x) (hg.nonneg _)) (hm _)

/-- The discrepancy `exch` is nonnegative. -/
theorem exch_nonneg (m : Config d N → ℝ) (Q : ℕ) : 0 ≤ exch g p m Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _

-- Entropy production bound: the regularised entropy is nonincreasing, and its dissipation controls
-- the discrepancy of the hole weights.
private theorem IsZeroRangeEvolution.exists_hasDerivAt_ent (hN : 3 ≤ N) (hg : IsRate g gs g0)
    {b φ : ℝ} (hp0 : ∀ x, 0 < p x) (hpb : ∀ x, p x ≤ b) (hφ : 0 < φ)
    (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ e' : ℝ, HasDerivAt
      (fun s => ent (gcWeight g p φ) (mass (μ s)) (sector d N (Q + 1))) e' t ∧ e' ≤ 0 ∧
      e' ≤ -(2 * N * exch g p (mass (μ t)) Q) +
        2 * d * (b * gs * (Q + 1) + φ * (N : ℝ) ^ d) := by
  set ν := gcWeight g p φ
  have hν : ∀ η, 0 < ν η := gcWeight_pos hg hp0 hφ
  set m := mass (μ t)
  have hm : ∀ η, 0 ≤ m η := mass_nonneg _
  have hm1 : ∑ η ∈ sector d N (Q + 1), m η ≤ 1 := by
    rw [sum_mass_sector]; exact measureReal_le_one
  set F : Config d N → ℝ := fun η => Real.log (1 + m η / ν η) + 1
  have hd : HasDerivAt (fun s => ent ν (mass (μ s)) (sector d N (Q + 1)))
      (secAvg m (Q + 1) (zeroRangeGen g p F)) t := by
    rw [← IsZeroRangeEvolution.sum_mul_secAvg_single hg.zero h (Q + 1) F ht]
    refine HasDerivAt.fun_sum fun η hη => ?_
    have h1 := (hasDerivAt_entDensity (div_nonneg (hm η) (hν η).le)).comp t
      ((IsZeroRangeEvolution.hasDerivAt_mass hg.zero h hη ht).div_const (ν η))
    refine (h1.const_mul (ν η)).congr_deriv ?_
    have := (hν η).ne'
    simp only [F]
    field_simp
  refine ⟨_, hd, ?_⟩
  rw [secAvg_zeroRangeGen hN hg.zero]
  -- pointwise production on each bond
  have key : ∀ (l : ℝ) (x y : Site d N) (ξ : Config d N),
      2 * l * |hole g p m x ξ - hole g p m y ξ| -
        l ^ 2 * (hole g p m x ξ + hole g p m y ξ + 2 * (φ * ν ξ)) ≤
      (hole g p m x ξ - hole g p m y ξ) * (F (ξ + Pi.single x 1) - F (ξ + Pi.single y 1)) := by
    intro l x y ξ
    have h1 : ∀ z, hole g p m z ξ = φ * ν ξ * (m (ξ + Pi.single z 1) / ν (ξ + Pi.single z 1)) := by
      intro z
      rw [← gcWeight_add_single hg hp0 φ ξ z, hole]
      have := (hν (ξ + Pi.single z 1)).ne'
      simp only [ν] at this ⊢
      field_simp
    rw [h1 x, h1 y]
    simp only [F, add_sub_add_right_eq_sub]
    exact two_mul_abs_sub_le (div_nonneg (hm _) (hν _).le) (div_nonneg (hm _) (hν _).le)
      (mul_nonneg hφ.le (hν ξ).le) l
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  constructor
  · rw [neg_nonpos]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun ξ _ => ?_)
    have := key 0 x (x + Pi.single i 1) ξ
    simpa using this
  · have h2 : ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
        (2 * (N : ℝ)⁻¹ * |hole g p m x ξ - hole g p m (x + Pi.single i 1) ξ| -
        ((N : ℝ)⁻¹) ^ 2 * (hole g p m x ξ + hole g p m (x + Pi.single i 1) ξ + 2 * (φ * ν ξ))) ≤
        ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
        (hole g p m x ξ - hole g p m (x + Pi.single i 1) ξ) *
          (F (ξ + Pi.single x 1) - F (ξ + Pi.single (x + Pi.single i 1) 1)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ξ _ =>
        key _ _ _ _
    have h3 : ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
        (2 * (N : ℝ)⁻¹ * |hole g p m x ξ - hole g p m (x + Pi.single i 1) ξ| -
        ((N : ℝ)⁻¹) ^ 2 * (hole g p m x ξ + hole g p m (x + Pi.single i 1) ξ + 2 * (φ * ν ξ))) =
        2 * (N : ℝ)⁻¹ * exch g p m Q - ((N : ℝ)⁻¹) ^ 2 *
          (2 * d * (∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ) +
            2 * d * (φ * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ))) := by
      have e1 : ∀ i : Fin d, ∑ x : Site d N, ∑ ξ ∈ sector d N Q,
          hole g p m (x + Pi.single i 1) ξ = ∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ := fun i =>
        Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site d N))
          fun x => ∑ ξ ∈ sector d N Q, hole g p m x ξ
      have e2 : ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
          hole g p m (x + Pi.single i 1) ξ = d * ∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ := by
        rw [Finset.sum_comm]
        simp [e1]
      have e3 : ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
          hole g p m x ξ = d * ∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ := by
        rw [Finset.sum_comm]
        simp
      have e4 : ∑ _x : Site d N, ∑ _i : Fin d, ∑ ξ ∈ sector d N Q, ν ξ =
          d * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
          Finset.prod_const, nsmul_eq_mul]
        push_cast
        ring
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, exch, e2, e3,
        e4]
      ring
    rw [h3] at h2
    have h4 := sum_sum_hole_le hg (fun x => (hp0 x).le) hpb hm hm1
    have h5 := sum_sector_gcWeight_le_one hg hp0 hφ Q
    have h6 : 2 * (d : ℝ) * (∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ) +
        2 * d * (φ * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ)) ≤
        2 * d * (b * gs * (Q + 1) + φ * (N : ℝ) ^ d) := by
      have h7 : φ * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ) ≤ φ * (N : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h5) hφ.le
      rw [mul_add]
      gcongr
    have h8 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity)
    have h9 : (N : ℝ) ^ 2 * (2 * (N : ℝ)⁻¹ * exch g p m Q - ((N : ℝ)⁻¹) ^ 2 *
          (2 * d * (∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ) +
            2 * d * (φ * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ)))) =
        2 * N * exch g p m Q - (2 * d * (∑ x, ∑ ξ ∈ sector d N Q, hole g p m x ξ) +
            2 * d * (φ * ((N : ℝ) ^ d * ∑ ξ ∈ sector d N Q, ν ξ))) := by
      field_simp
    rw [h9] at h8
    linarith

omit [NeZero N] in
private theorem IsZeroRangeEvolution.continuousOn_ent (hg : IsRate g gs g0) {φ : ℝ}
    (hp0 : ∀ x, 0 < p x) (hφ : 0 < φ) (h : IsZeroRangeEvolution g p μ0 μ)
    (S : Finset (Config d N)) :
    ContinuousOn (fun s => ent (gcWeight g p φ) (mass (μ s)) S) (Ici 0) := by
  refine continuousOn_finsetSum _ fun η _ => continuousOn_const.mul ?_
  have h1 : ContinuousOn entDensity (Ici 0) := fun t ht =>
    (hasDerivAt_entDensity ht).continuousAt.continuousWithinAt
  exact h1.comp ((IsZeroRangeEvolution.continuousOn_mass h η).div_const _) fun s _ =>
    div_nonneg (mass_nonneg _ _) (gcWeight_pos hg hp0 hφ η).le

/-- Along a zero-range evolution, the discrepancy `exch` is continuous in time on `[0, ∞)`. -/
theorem IsZeroRangeEvolution.continuousOn_exch (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ) :
    ContinuousOn (fun s => exch g p (mass (μ s)) Q) (Ici 0) := by
  refine continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun ξ _ => ContinuousOn.abs (ContinuousOn.sub ?_ ?_)
  · exact continuousOn_const.mul (IsZeroRangeEvolution.continuousOn_mass h _)
  · exact continuousOn_const.mul (IsZeroRangeEvolution.continuousOn_mass h _)

/-- For `N ≥ 3`, the regularised entropy on a sector never exceeds its initial value. -/
theorem IsZeroRangeEvolution.ent_le (hN : 3 ≤ N) (hg : IsRate g gs g0) {φ : ℝ}
    (hp0 : ∀ x, 0 < p x) (hφ : 0 < φ) (h : IsZeroRangeEvolution g p μ0 μ)
    (Q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ent (gcWeight g p φ) (mass (μ t)) (sector d N (Q + 1)) ≤
      ent (gcWeight g p φ) (mass μ0) (sector d N (Q + 1)) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, p x ≤ b :=
    ⟨∑ x, p x, fun x => Finset.single_le_sum (fun z _ => (hp0 z).le) (Finset.mem_univ x)⟩
  have h1 : AntitoneOn (fun s => ent (gcWeight g p φ) (mass (μ s)) (sector d N (Q + 1)))
      (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (IsZeroRangeEvolution.continuousOn_ent hg hp0 hφ h _) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨e', he, _⟩ := IsZeroRangeEvolution.exists_hasDerivAt_ent hN hg hp0 hb hφ h Q hs
      exact he.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨e', he, he0, _⟩ := IsZeroRangeEvolution.exists_hasDerivAt_ent hN hg hp0 hb hφ h Q hs
      rwa [he.deriv]
  have h2 := h1 self_mem_Ici ht ht
  simpa only [h.1] using h2

/-- For `N ≥ 3`, the initial entropy and a term linear in `T` bound the time integral of `exch`. -/
theorem IsZeroRangeEvolution.two_mul_integral_exch_le (hN : 3 ≤ N) (hg : IsRate g gs g0) {b φ : ℝ}
    (hp0 : ∀ x, 0 < p x) (hpb : ∀ x, p x ≤ b) (hφ : 0 < φ) (h : IsZeroRangeEvolution g p μ0 μ)
    (Q : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    2 * N * ∫ s in (0)..T, exch g p (mass (μ s)) Q ≤
      ent (gcWeight g p φ) (mass μ0) (sector d N (Q + 1)) +
        2 * d * (b * gs * (Q + 1) + φ * (N : ℝ) ^ d) * T := by
  set C : ℝ := 2 * d * (b * gs * (Q + 1) + φ * (N : ℝ) ^ d)
  set f : ℝ → ℝ := fun s => exch g p (mass (μ (max s 0))) Q
  have hf : Continuous f := (IsZeroRangeEvolution.continuousOn_exch h Q).comp_continuous
    (continuous_id.max continuous_const) fun s => le_max_right _ _
  have hff : ∀ s, 0 ≤ s → f s = exch g p (mass (μ s)) Q := fun s hs => by
    simp only [f, max_eq_left hs]
  set G : ℝ → ℝ := fun t => ent (gcWeight g p φ) (mass (μ t)) (sector d N (Q + 1)) +
    2 * N * (∫ s in (0)..t, f s) - C * t
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in (0)..t, f s) (f t) t := fun t =>
    (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG : AntitoneOn G (Ici 0) := by
    have hder : ∀ t, 0 < t → ∃ e', HasDerivAt G e' t ∧ e' ≤ 0 := by
      intro t ht
      obtain ⟨e', he, _, he2⟩ :=
        IsZeroRangeEvolution.exists_hasDerivAt_ent hN hg hp0 hpb hφ h Q ht
      refine ⟨_, (he.add ((hI t).const_mul (2 * (N : ℝ)))).sub ((hasDerivAt_id t).const_mul C), ?_⟩
      rw [hff t ht.le]
      simp only [C, mul_one]
      linarith
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · refine ((IsZeroRangeEvolution.continuousOn_ent hg hp0 hφ h _).add
        (Continuous.continuousOn ?_)).sub (Continuous.continuousOn (by fun_prop))
      exact continuous_const.mul (continuous_iff_continuousAt.2 fun t => (hI t).continuousAt)
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨e', he, _⟩ := hder s hs
      exact he.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨e', he, he0⟩ := hder s hs
      rwa [he.deriv]
  have h1 := hG self_mem_Ici hT hT
  have h2 : 0 ≤ ent (gcWeight g p φ) (mass (μ T)) (sector d N (Q + 1)) :=
    ent_nonneg (fun η => (gcWeight_pos hg hp0 hφ η).le) (mass_nonneg _) _
  have h3 : ∫ s in (0)..T, f s = ∫ s in (0)..T, exch g p (mass (μ s)) Q := by
    refine intervalIntegral.integral_congr fun s hs => hff s ?_
    rw [uIcc_of_le hT] at hs
    exact hs.1
  simp only [G, intervalIntegral.integral_same, mul_zero, sub_zero, add_zero, h3, h.1] at h1
  linarith

end Evolution

/-- An entropy bound of order `N ^ d` makes the occupation numbers uniformly integrable. -/
theorem exists_tail_le (hg : IsRate g gs g0) {a φ C0 : ℝ} (ha : 0 < a) (hφ : 0 < φ) (hC0 : 0 ≤ C0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ (N : ℕ) [NeZero N] (p : Site d N → ℝ), (∀ x, a ≤ p x) →
      ∀ (m : Config d N → ℝ) (Q : ℕ), (∀ η, 0 ≤ m η) → ∑ η ∈ sector d N Q, m η ≤ 1 →
      ent (gcWeight g p φ) m (sector d N Q) ≤ C0 * (N : ℝ) ^ d + 2 →
      secAvg m Q (fun η => ∑ x, if n₁ < η x then (η x : ℝ) else 0) ≤ ε * (N : ℝ) ^ d := by
  set γ : ℝ := (C0 + 4) / ε
  have hγ : 0 < γ := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_sum_siteWt_mul_exp_le hg γ (A := a⁻¹ * φ) (by positivity) one_pos
  refine ⟨n₁, fun N _ p hp m Q hm hm1 entDensity => ?_⟩
  have hp0 : ∀ x, 0 < p x := fun x => ha.trans_le (hp x)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ d :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)))
  have h1 := sum_mul_le_ent (gcWeight_pos hg hp0 hφ) hm hm1
    (fun η => γ * ∑ x, if n₁ < η x then (η x : ℝ) else 0) (c := (N : ℝ) ^ d) (by positivity) ?_
  · have h2 : γ * secAvg m Q (fun η => ∑ x, if n₁ < η x then (η x : ℝ) else 0) ≤
        (C0 + 4) * (N : ℝ) ^ d := by
      have e : γ * secAvg m Q (fun η => ∑ x, if n₁ < η x then (η x : ℝ) else 0) =
          ∑ η ∈ sector d N Q, m η * (γ * ∑ x, if n₁ < η x then (η x : ℝ) else 0) := by
        rw [secAvg, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      linarith
    have h3 : (C0 + 4) * (N : ℝ) ^ d = γ * (ε * (N : ℝ) ^ d) := by
      simp only [γ]; field_simp
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 hγ
  · have h2 := sum_sector_gcWeight_mul_prod_le hg hp0 hφ Q
      (fun n => Real.exp (γ * if n₁ < n then (n : ℝ) else 0)) fun n => (Real.exp_pos _).le
    simp_rw [Finset.mul_sum, Real.exp_sum]
    refine h2.trans ?_
    have h3 : ∏ x : Site d N, ∑ n ∈ Finset.range (Q + 1),
        siteWt g ((p x)⁻¹ * φ) n / partFun g ((p x)⁻¹ * φ) *
          Real.exp (γ * if n₁ < n then (n : ℝ) else 0) ≤ ∏ _x : Site d N, Real.exp 1 := by
      refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun n _ => ?_) fun x _ => ?_
      · have h4 := (mul_pos (inv_pos.2 (hp0 x)) hφ).le
        exact mul_nonneg (div_nonneg (siteWt_nonneg hg h4 _) (partFun_pos hg h4).le)
          (Real.exp_pos _).le
      · refine (hn₁ _ ⟨(mul_pos (inv_pos.2 (hp0 x)) hφ).le, ?_⟩ Q).trans ?_
        · exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (hp x)) hφ.le
        · exact Real.add_one_le_exp 1
    refine h3.trans (le_of_eq ?_)
    rw [Finset.prod_const, ← Real.exp_nat_mul]
    simp

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
