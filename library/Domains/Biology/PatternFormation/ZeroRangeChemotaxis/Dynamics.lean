/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Lattice

import Mathlib.Tactic

/-!
# The zero-range forward equation on finite sectors

The forward equation of a zero-range evolution for functions of the configurations with at most `Q`
particles, and the generator as a sum over nearest neighbours of differences of hole weights.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d N : ℕ}

/-- A particle added at `x` that then jumps to `y` is a particle added at `y`. -/
theorem jumpConfig_add_single (ξ : Config d N) (x y : Site d N) :
    jumpConfig (ξ + Pi.single x 1) x y = ξ + Pi.single y 1 := by
  funext z
  simp only [jumpConfig, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

/-- Taking one particle from an occupied site and putting it back changes nothing. -/
theorem sub_single_add_single {η : Config d N} {x : Site d N} (h : η x ≠ 0) :
    η - Pi.single x 1 + Pi.single x 1 = η := by
  funext z
  by_cases hz : z = x
  · subst hz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne hz]

/-- A jump from an occupied site preserves the number of particles. -/
theorem sum_jumpConfig {η : Config d N} {x : Site d N} (h : η x ≠ 0) (y : Site d N) :
    ∑ z, jumpConfig η x y z = ∑ z, η z := by
  conv_lhs => rw [← sub_single_add_single h, jumpConfig_add_single, sum_add_single]
  conv_rhs => rw [← sub_single_add_single h, sum_add_single]

-- The generator commutes with restriction to a sector.
private theorem zeroRangeGen_indicator {g : ℕ → ℝ} (hg : g 0 = 0) (p : Site d N → ℝ) (Q : ℕ)
    (F : Config d N → ℝ) (η : Config d N) :
    zeroRangeGen g p ((sector d N Q : Set (Config d N)).indicator F) η =
      (sector d N Q : Set (Config d N)).indicator (zeroRangeGen g p F) η := by
  classical
  by_cases hη : η ∈ sector d N Q
  · rw [Set.indicator_of_mem (by simpa using hη)]
    unfold zeroRangeGen
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : η x = 0
    · simp [hx, hg]
    · have h1 : jumpConfig η x y ∈ sector d N Q := by
        rw [mem_sector, sum_jumpConfig hx]
        exact mem_sector.1 hη
      rw [Set.indicator_of_mem (Finset.mem_coe.2 hη), Set.indicator_of_mem (Finset.mem_coe.2 h1)]
  · rw [Set.indicator_of_notMem (by simpa using hη)]
    unfold zeroRangeGen
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : η x = 0
    · simp [hx, hg]
    · have h1 : jumpConfig η x y ∉ sector d N Q := by
        rw [mem_sector, sum_jumpConfig hx]
        exact fun h => hη (mem_sector.2 h)
      rw [Set.indicator_of_notMem fun h => hη (Finset.mem_coe.1 h),
        Set.indicator_of_notMem fun h => h1 (Finset.mem_coe.1 h)]
      simp

/-- Probability of a single configuration, as a real number. -/
noncomputable def mass (μ : Measure (Config d N)) (η : Config d N) : ℝ := μ.real {η}

/-- The mass of a configuration is nonnegative. -/
theorem mass_nonneg (μ : Measure (Config d N)) (η : Config d N) : 0 ≤ mass μ η :=
  measureReal_nonneg

/-- The integral of `F` over a sector is `secAvg` of `F` with the weights `mass μ`. -/
theorem integral_indicator_sector (μ : Measure (Config d N)) [IsProbabilityMeasure μ] (Q : ℕ)
    (F : Config d N → ℝ) :
    ∫ η, (sector d N Q : Set (Config d N)).indicator F η ∂μ = secAvg (mass μ) Q F := by
  rw [integral_indicator (Finset.measurableSet _),
    setIntegral_finset _ (IntegrableOn.finset)]
  simp [secAvg, mass]

/-- The masses of the configurations of a sector add up to the probability of the sector. -/
theorem sum_mass_sector (μ : Measure (Config d N)) [IsProbabilityMeasure μ] (Q : ℕ) :
    ∑ η ∈ sector d N Q, mass μ η = μ.real (sector d N Q : Set (Config d N)) := by
  simp only [mass]
  rw [sum_measureReal_singleton]

/-- Along a zero-range evolution, sums over a sector are continuous in time on `[0, ∞)`. -/
theorem IsZeroRangeEvolution.continuousOn_secAvg {g : ℕ → ℝ}
    {p : Site d N → ℝ} {μ0 : Measure (Config d N)} {μ : ℝ → Measure (Config d N)}
    [∀ t, IsProbabilityMeasure (μ t)] (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ)
    (F : Config d N → ℝ) :
    ContinuousOn (fun s => secAvg (mass (μ s)) Q F) (Ici 0) := by
  have h1 := (h.2 ((sector d N Q : Set (Config d N)).indicator F) (measurable_of_countable _)
    ((sector d N Q).finite_toSet.subset fun η hη => by
      by_contra hc
      exact hη (Set.indicator_of_notMem hc _))).2.1
  simpa only [integral_indicator_sector] using h1

/-- If `g 0 = 0`, the forward equation holds at positive times for sums over a sector. -/
theorem IsZeroRangeEvolution.hasDerivAt_secAvg {g : ℕ → ℝ} (hg : g 0 = 0)
    {p : Site d N → ℝ} {μ0 : Measure (Config d N)} {μ : ℝ → Measure (Config d N)}
    [∀ t, IsProbabilityMeasure (μ t)] (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ)
    (F : Config d N → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => secAvg (mass (μ s)) Q F)
      (secAvg (mass (μ t)) Q (zeroRangeGen g p F)) t := by
  have h1 := (h.2 ((sector d N Q : Set (Config d N)).indicator F) (measurable_of_countable _)
    ((sector d N Q).finite_toSet.subset fun η hη => by
      by_contra hc
      exact hη (Set.indicator_of_notMem hc _))).2.2 t ht
  have h2 : zeroRangeGen g p ((sector d N Q : Set (Config d N)).indicator F) =
      (sector d N Q : Set (Config d N)).indicator (zeroRangeGen g p F) :=
    funext fun η => zeroRangeGen_indicator hg p Q F η
  rw [h2] at h1
  simpa only [integral_indicator_sector] using h1

section Neighbours

variable [NeZero N]

private theorem plusCoord_eq (a : Fin N) : plusCoord a = a + 1 := by
  apply Fin.ext
  simp [plusCoord, Fin.val_add]

private theorem minusCoord_eq (a : Fin N) : minusCoord a = a - 1 := by
  rw [eq_sub_iff_add_eq, ← plusCoord_eq]
  apply Fin.ext
  have ha := a.isLt
  simp only [plusCoord, minusCoord, Nat.mod_add_mod]
  rw [show a.val + N - 1 + 1 = a.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem isNeighbour_iff {x y : Site d N} :
    IsNeighbour x y ↔ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  refine exists_congr fun i => ?_
  rw [plusCoord_eq, minusCoord_eq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · left
      funext j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Pi.single_eq_of_ne hj] using ((h1 j).resolve_left hj).symm
    · right
      funext j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Pi.single_eq_of_ne hj] using ((h1 j).resolve_left hj).symm
  · rintro (h | h)
    · refine ⟨fun j => ?_, Or.inl (by simp [h])⟩
      by_cases hj : j = i
      · exact Or.inl hj
      · right; simp [h, Pi.single_eq_of_ne hj]
    · refine ⟨fun j => ?_, Or.inr (by simp [h])⟩
      by_cases hj : j = i
      · exact Or.inl hj
      · right; simp [h, Pi.single_eq_of_ne hj]

open Classical in
/-- For `N ≥ 3`, a sum over the neighbours of `x` is a sum over the `2 d` unit steps from `x`. -/
theorem sum_neighbour (hN : 3 ≤ N) (x : Site d N) (H : Site d N → ℝ) :
    ∑ y, (if IsNeighbour x y then (1 : ℝ) else 0) * H y =
      ∑ i : Fin d, (H (x + Pi.single i 1) + H (x - Pi.single i 1)) := by
  have hone : (1 : Fin N) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have htwo : (1 : Fin N) ≠ -1 := by
    intro h
    have h2 : (1 : Fin N) + 1 = 0 := by
      nth_rw 1 [h]; simp
    have := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < N by omega)] at this
    simp at this
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h1 : (Finset.univ.filter fun y => IsNeighbour x y) =
      (Finset.univ : Finset (Fin d)).image (fun i => x + Pi.single i 1) ∪
        (Finset.univ : Finset (Fin d)).image (fun i => x - Pi.single i 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNeighbour_iff, Finset.mem_union,
      Finset.mem_image, exists_or]
    simp only [eq_comm]
  have hdis : Disjoint ((Finset.univ : Finset (Fin d)).image (fun i => x + Pi.single i 1))
      ((Finset.univ : Finset (Fin d)).image (fun i => x - Pi.single i 1)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hy'
    have h3 := congrFun hj i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.add_apply, sub_eq_add_neg,
        add_right_inj] at h3
      exact htwo h3.symm
    · simp only [Pi.sub_apply, Pi.single_eq_same, Pi.add_apply, Pi.single_eq_of_ne hij,
        sub_zero, left_eq_add] at h3
      exact hone h3
  have hinj1 : Function.Injective fun i : Fin d => x + (Pi.single i 1 : Site d N) := by
    intro i j hij
    by_contra hne
    have := congrFun (add_left_cancel hij) i
    simp [Pi.single_eq_of_ne hne, hone] at this
  have hinj2 : Function.Injective fun i : Fin d => x - (Pi.single i 1 : Site d N) := by
    intro i j hij
    by_contra hne
    have := congrFun (sub_right_injective hij) i
    simp [Pi.single_eq_of_ne hne, hone] at this
  rw [h1, Finset.sum_union hdis, Finset.sum_image fun a _ b _ h => hinj1 h,
    Finset.sum_image fun a _ b _ h => hinj2 h, Finset.sum_add_distrib]

/-- For `N ≥ 3` and `g 0 = 0`, the increments of `hole` and `F` give `secAvg` of the generator. -/
theorem secAvg_zeroRangeGen (hN : 3 ≤ N) {g : ℕ → ℝ} (hg : g 0 = 0) (p : Site d N → ℝ)
    (m : Config d N → ℝ) (Q : ℕ) (F : Config d N → ℝ) :
    secAvg m (Q + 1) (zeroRangeGen g p F) =
      -((N : ℝ) ^ 2 * ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
        (hole g p m x ξ - hole g p m (x + Pi.single i 1) ξ) *
          (F (ξ + Pi.single x 1) - F (ξ + Pi.single (x + Pi.single i 1) 1))) := by
  classical
  have h1 : secAvg m (Q + 1) (zeroRangeGen g p F) = (N : ℝ) ^ 2 * ∑ x : Site d N,
      ∑ y : Site d N, (if IsNeighbour x y then (1 : ℝ) else 0) *
        ∑ ξ ∈ sector d N Q, hole g p m x ξ * (F (ξ + Pi.single y 1) - F (ξ + Pi.single x 1)) := by
    unfold secAvg zeroRangeGen
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 := sum_sector_flux hg p m x Q fun η => F (jumpConfig η x y) - F η
    simp only [jumpConfig_add_single] at h2
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← h2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [flux]
    ring
  rw [h1, ← mul_neg]
  congr 1
  simp_rw [sum_neighbour hN]
  have h3 : ∀ i : Fin d, ∑ x : Site d N, ∑ ξ ∈ sector d N Q,
      hole g p m x ξ * (F (ξ + Pi.single (x - Pi.single i 1) 1) - F (ξ + Pi.single x 1)) =
      ∑ x : Site d N, ∑ ξ ∈ sector d N Q, hole g p m (x + Pi.single i 1) ξ *
        (F (ξ + Pi.single x 1) - F (ξ + Pi.single (x + Pi.single i 1) 1)) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site d N))]
    simp
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [h3]
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  ring

end Neighbours

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
