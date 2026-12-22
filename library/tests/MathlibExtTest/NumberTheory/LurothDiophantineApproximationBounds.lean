/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothDiophantineApproximationBounds

/-!
All three examples assume $0 < \psi(q) \le 1$ for every natural $q$; on even $q$ they assume,
respectively, $\psi(q) = 1$, $\psi(q) = \exp(-q \log q)$, and $-\log \psi(q) / \log q \le 1/2$.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal Topology

private def levelFilter (k : ℕ) : Filter ℕ :=
  atTop ⊓ 𝓟 {q | ∃ d : ℕ → ℕ, (∀ n, 2 ≤ d n) ∧ lurothDenominator d k = q}

private theorem eventually_even_at_level {k : ℕ} (hk : 0 < k) : ∀ᶠ q in levelFilter k, Even q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply eventually_inf_principal.mpr
  refine .of_forall fun q ⟨d, _, he⟩ => ?_
  rw [← he, even_iff_two_dvd, lurothDenominator, Finset.prod_range_succ]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.two_dvd_mul_sub_one _) _) _

-- The restricted upper order vanishes, regardless of how small ψ is on the odd numbers.
example (ψ : ℕ → ℝ) (hpos : ∀ q, 0 < ψ q) (hle : ∀ q, ψ q ≤ 1)
    (he : ∀ q, Even q → ψ q = 1) : dimH (lurothWellApproximableSet ψ) = 1 := by
  let f (q : ℕ) := ENNReal.ofReal (-Real.log (ψ q) / Real.log q)
  have hzero : ∀ᶠ k : ℕ in atTop, limsup f (levelFilter k) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hf : f =ᶠ[levelFilter k] fun _ => 0 := by
      filter_upwards [eventually_even_at_level hk] with q hq
      simp [f, he q hq]
    rw [limsup_congr hf]
    exact limsup_const_bot
  have h := (dimH_lurothWellApproximableSet_bounds_denominators ψ hpos hle).2.2.1
  change (1 + liminf (fun k => limsup f (levelFilter k)) atTop)⁻¹ ≤ _ at h
  rw [liminf_congr hzero, liminf_const] at h
  exact le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ) (by simpa using h)

-- The restricted lower order is infinite, even if ψ is identically one on odd numbers.
example (ψ : ℕ → ℝ) (hpos : ∀ q, 0 < ψ q) (hle : ∀ q, ψ q ≤ 1)
    (he : ∀ q, Even q → ψ q = Real.exp (-((q : ℝ) * Real.log q))) :
    dimH (lurothWellApproximableSet ψ) = 0 := by
  let f (q : ℕ) := ENNReal.ofReal (-Real.log (ψ q) / Real.log q)
  have htop : ∀ᶠ k : ℕ in atTop, liminf f (levelFilter k) = ∞ := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hf : f =ᶠ[levelFilter k] fun q => (q : ℝ≥0∞) := by
      filter_upwards [eventually_even_at_level hk,
        (eventually_gt_atTop 1).filter_mono (inf_le_left : levelFilter k ≤ atTop)] with q hq hq₁
      have hlog : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq₁)).ne'
      simp [f, he q hq, hlog]
    rw [liminf_congr hf]
    exact top_unique (ENNReal.tendsto_nat_nhds_top.liminf_eq.symm.le.trans
      (liminf_le_liminf_of_le (inf_le_left : levelFilter k ≤ atTop)))
  have h := (dimH_lurothWellApproximableSet_bounds_denominators ψ hpos hle).2.2.2
  change _ ≤ (1 + liminf (fun k => liminf f (levelFilter k)) atTop)⁻¹ at h
  rw [liminf_congr htop, liminf_const] at h
  exact bot_unique (by simpa using h)

-- The exponent can oscillate on the even numbers and still give a subunit upper order.
example (ψ : ℕ → ℝ) (hpos : ∀ q, 0 < ψ q) (hle : ∀ q, ψ q ≤ 1)
    (he : ∀ q, Even q → -Real.log (ψ q) / Real.log q ≤ 1 / 2) :
    (1 + ENNReal.ofReal (1 / 2))⁻¹ ≤ dimH (lurothWellApproximableSet ψ) := by
  let f (q : ℕ) := ENNReal.ofReal (-Real.log (ψ q) / Real.log q)
  have h := (dimH_lurothWellApproximableSet_bounds_denominators ψ hpos hle).2.2.1
  change (1 + liminf (fun k => limsup f (levelFilter k)) atTop)⁻¹ ≤ _ at h
  refine (ENNReal.inv_le_inv.mpr (add_le_add_right ?_ 1)).trans h
  apply liminf_le_of_frequently_le' ∘ Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with k hk
  apply limsup_le_of_le (by isBoundedDefault)
  exact (eventually_even_at_level hk).mono fun q hq => ENNReal.ofReal_le_ofReal (he q hq)

end MetaMathlibExt
