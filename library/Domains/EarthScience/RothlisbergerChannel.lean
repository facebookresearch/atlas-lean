/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Röthlisberger subglacial channel equilibrium

The resistance law fixes the area before the balance of melting and creep fixes the
pressure. We derive the equilibrium directly from the two laws on the ATLAS page
*Röthlisberger Subglacial Channel Equilibrium*.
-/

namespace Domains.EarthScience

/-- **Röthlisberger subglacial channel equilibrium.** For positive ice density $ρ$, latent
heat $L$, rate factor $A$, resistance coefficient $k$, discharge $Q$ and potential gradient
$Ψ$, take real exponents $n ≥ 1$, $α > 1$ and melting fraction $0 < η ≤ 1$. The positive
area $S$ and effective pressure $N$ satisfy $η Q Ψ/(ρ L) = 2 A (N/n)^n S$ and
$Q = k S^α Ψ^{1/2}$ exactly when $S = (Q/(k Ψ^{1/2}))^{1/α}$ and $N = P(Q)$, where
$P(q) = (n^n η k^{1/α}/(2 A ρ L))^{1/n} q^{(α-1)/(n α)} Ψ^{(2 α+1)/(2 n α)}$.
With all other parameters fixed, $P$ is strictly increasing on positive discharges and
$P'(Q) > 0$. These conclusions are derived here from the model equations. -/
public theorem rothlisberger_subglacial_channel_equilibrium
    {ρ L A k n α η Q Ψ : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 < A) (hk : 0 < k)
    (hn : 1 ≤ n) (hα : 1 < α) (hη : η ∈ Set.Ioc 0 1) (hQ : 0 < Q) (hΨ : 0 < Ψ) :
    let S₀ := (Q / (k * Ψ ^ (1 / 2 : ℝ))) ^ α⁻¹
    let P := fun q : ℝ => (n ^ n * η * k ^ α⁻¹ / (2 * A * ρ * L)) ^ n⁻¹ *
      q ^ ((α - 1) / (n * α)) * Ψ ^ ((2 * α + 1) / (2 * n * α))
    (∀ S N : ℝ, (0 < S ∧ 0 < N ∧ η * Q * Ψ / (ρ * L) = 2 * A * (N / n) ^ n * S ∧
      Q = k * S ^ α * Ψ ^ (1 / 2 : ℝ)) ↔ S = S₀ ∧ N = P Q) ∧
      0 < deriv P Q ∧ StrictMonoOn P (Set.Ioi 0) := by
  intro S₀ P
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hα' : 0 < α := zero_lt_one.trans hα
  have hη' : 0 < η := hη.1
  have hS₀ : 0 < S₀ := by unfold S₀; positivity
  have hP : 0 < P Q := by unfold P; positivity
  have hflow : Q = k * S₀ ^ α * Ψ ^ (1 / 2 : ℝ) := by
    unfold S₀
    rw [Real.rpow_inv_rpow (by positivity) hα'.ne']
    field_simp
  -- Raising the pressure to the creep exponent separates the discharge and gradient.
  have hpow : P Q ^ n = n ^ n * η * k ^ α⁻¹ / (2 * A * ρ * L) *
      (Q / Q ^ α⁻¹) * (Ψ * (Ψ ^ (1 / 2 : ℝ)) ^ α⁻¹) := by
    unfold P
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hn'.ne',
      ← Real.rpow_mul hQ.le, ← Real.rpow_mul hΨ.le,
      show (α - 1) / (n * α) * n = 1 - α⁻¹ by field_simp,
      show (2 * α + 1) / (2 * n * α) * n = 1 + 1 / 2 * α⁻¹ by field_simp,
      Real.rpow_sub hQ, Real.rpow_add hΨ, Real.rpow_mul hΨ.le, Real.rpow_one, Real.rpow_one]
  have hbalance : η * Q * Ψ / (ρ * L) = 2 * A * (P Q / n) ^ n * S₀ := by
    unfold S₀
    rw [Real.div_rpow hP.le hn'.le, hpow, Real.div_rpow hQ.le (by positivity),
      Real.mul_rpow hk.le (by positivity)]
    field_simp
  have he : 0 < (α - 1) / (n * α) := div_pos (sub_pos.mpr hα) (mul_pos hn' hα')
  refine ⟨fun S N => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨hS, hN, hb, hf⟩
    have hs : S = S₀ := Real.rpow_left_injOn hα'.ne' hS.le hS₀.le
      (mul_left_cancel₀ hk.ne' (mul_right_cancel₀ (by positivity) (hf.symm.trans hflow)))
    subst S
    have heq : (N / n) ^ n = (P Q / n) ^ n :=
      mul_left_cancel₀ (by positivity) (mul_right_cancel₀ hS₀.ne' (hb.symm.trans hbalance))
    exact ⟨rfl, (div_left_inj₀ hn'.ne').mp
      (Real.rpow_left_injOn hn'.ne' (div_pos hN hn').le (div_pos hP hn').le heq)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hS₀, hP, hbalance, hflow⟩
  · have hd := Real.hasDerivAt_rpow_const (p := (α - 1) / (n * α)) (Or.inl hQ.ne')
    unfold P
    rw [((hd.const_mul ((n ^ n * η * k ^ α⁻¹ / (2 * A * ρ * L)) ^ n⁻¹)).mul_const
      (Ψ ^ ((2 * α + 1) / (2 * n * α)))).deriv]
    positivity
  · intro q hq r _ hqr
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (le_of_lt hq) hqr he) (by positivity)) (by positivity)

end Domains.EarthScience
