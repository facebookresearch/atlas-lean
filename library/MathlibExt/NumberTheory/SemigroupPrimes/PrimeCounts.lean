/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.TriangleLimit

/-!
# Removing the logarithmic weight

For an arbitrary subset of the primes up to the cutoff, the increase in
replacing every `log p` by the logarithm of the cutoff is nonnegative and
bounded by the same increase for the full set. This gives an estimate
uniform in the changing predicate on primes.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Real Chebyshev Finset Filter Topology

private theorem change_weight {N : ℕ} {s : Finset ℕ} (hs : s ⊆ N.primesLE) :
    0 ≤ s.card * log N - mass s ∧
      s.card * log N - mass s ≤ N.primeCounting * log N - theta N := by
  have h (p : ℕ) (hp : p ∈ N.primesLE) : 0 ≤ log N - log p := by
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hp
    exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle))
  have he (t : Finset ℕ) : (t.card : ℝ) * log N - mass t = ∑ p ∈ t, (log N - log p) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mass]
  rw [← Nat.primesLE_card_eq_primeCounting, theta_eq_sum_primesLE_log, he,
    ← show mass N.primesLE = ∑ p ∈ N.primesLE, log p from rfl, he]
  exact ⟨sum_nonneg fun p hp => h p (hs hp),
    sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => h p hp)⟩

variable (ℓ : ℕ)

private theorem weight_error :
    Tendsto (fun g : Generators => ((g.cutoff ℓ).primeCounting * log (g.cutoff ℓ) -
      theta (g.cutoff ℓ)) / g.area) large (𝓝 0) := by
  have h := (isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp
    (tendsto_cutoff ℓ)).mul (tendsto_cutoff_ratio ℓ)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_cutoff ℓ).eventually (eventually_gt_atTop 0)] with g hg
  simp only [Function.comp_def, Nat.floor_natCast, id_eq]
  rw [div_mul_div_cancel₀ hg.ne']

/-- Fix a natural `ℓ` and let `g = (ℓ+1)cd - c - d`. The number of primes up to `g` with more than
`ℓ` representations as `cx + dy` for natural `x,y`, multiplied by `log g / (cd)`, tends to one
half as `c` tends to infinity over coprime generators `1 < c < d`. -/
theorem selected_count_limit :
    Tendsto (fun g : Generators =>
      (g.selected ℓ).card * log (g.cutoff ℓ) / g.area) large (𝓝 (1 / 2 : ℝ)) := by
  have he (g : Generators) : g.selected ℓ ⊆ (g.cutoff ℓ).primesLE := by
    intro n hn
    obtain ⟨hp, hle, _⟩ := (g.mem_selected ℓ).mp hn
    exact Nat.mem_primesLE.mpr ⟨hle, hp⟩
  have h := (triangle_limit ℓ).add (weight_error ℓ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (triangle_limit ℓ) h ?_ ?_
  · exact fun g => div_le_div_of_nonneg_right
      (sub_nonneg.mp (change_weight (he g)).1) g.area_pos.le
  · intro g
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp (change_weight (he g)).2)
      g.area_pos.le

/-- Fix a natural `ℓ` and let `g = (ℓ+1)cd - c - d`. The number of primes up to `g` multiplied by
`log g / (cd)` tends to `ℓ + 1` as `c` tends to infinity over coprime generators `1 < c < d`. -/
theorem full_count_limit :
    Tendsto (fun g : Generators =>
      (g.cutoff ℓ).primeCounting * log (g.cutoff ℓ) / g.area) large (𝓝 (ℓ + 1 : ℝ)) := by
  have h := ((tendsto_theta_div_atTop.comp (tendsto_cutoff ℓ)).mul
    (tendsto_cutoff_ratio ℓ)).add (weight_error ℓ)
  rw [one_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_cutoff ℓ).eventually (eventually_gt_atTop 0)] with g hg
  simp only [Function.comp_def]
  rw [div_mul_div_cancel₀ hg.ne', ← add_div]; ring

end MetaMathlibExt.SemigroupPrimes.Generators
