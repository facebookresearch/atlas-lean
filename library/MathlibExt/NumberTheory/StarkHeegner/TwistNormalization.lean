/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.EpsteinBlock
public import MathlibExt.NumberTheory.StarkHeegner.NegativeTwist

/-!
# Normalizing the two conductor estimates

This module separates two identifications from the row error bound: the real quadratic
special value and agreement of the block limit with the right-hand Dirichlet product at one.
The imaginary quadratic class-number factor is a conclusion of the residue calculation, not
an input here.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Real
open scoped Topology

private theorem euler_factors {k : ℕ} (hk : k = 21 ∨ k = 33) :
    (∏ q ∈ k.primeFactors, (1 - ((q : ℝ) ^ 2)⁻¹)) = if k = 21 then 128 / 147 else 320 / 363 := by
  rcases hk with rfl | rfl
  · rw [show Nat.primeFactors 21 = {3, 7} by decide +kernel]
    norm_num
  · rw [show Nat.primeFactors 33 = {3, 11} by decide +kernel]
    norm_num

/-- **Normalization of a twisted block limit.** Let $p>33$ be prime with $p\equiv19\pmod{24}$.
Put $c=(p+1)/4$, $s=\sqrt p$, $k=21$ or $33$, and $r=e^{-\pi s/k}$. Suppose the positive
character series tends to $2U/\sqrt{k}$ at one from above, and the complete blocks at exponent
one agree in the limit with the real part of the product of the two character series at
$t_N=1+1/(N+1)$. Then $|h(-kp)U-C_k\pi s|\le2kr/(1-r)^2$, where $C_{21}=32/21$ and
$C_{33}=80/33$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§2, Proposition 18.2)][openmaths2026classnumbersii]. -/
public theorem twist_estimate_of_boundary_agreement {k p : ℕ} (hk : k = 21 ∨ k = 33)
    (hp : p.Prime) (hl : 33 < p) (hr : p % 24 = 19) (U : ℝ) :
    let c := (p + 1) / 4
    let f := fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)
    let g := fun n ↦ (kroneckerSym (-((k * p : ℕ) : ℤ)) n : ℂ)
    let t := fun N : ℕ ↦ (1 : ℝ) + 1 / (N + 1)
    let r := exp (-π * sqrt p / k)
    Tendsto (fun u : ℝ ↦ LSeries f u) (𝓝[>] 1) (𝓝 ((2 * U / sqrt k : ℝ) : ℂ)) →
    Tendsto (fun N ↦ principalEpsteinBlock c k N - (LSeries f (t N) * LSeries g (t N)).re)
      atTop (𝓝 0) →
    |gaussClassNumber (-((k * p : ℕ) : ℤ)) * U -
      (if k = 21 then (32 / 21 : ℝ) else 80 / 33) * π * sqrt p| ≤
        2 * k * r / (1 - r) ^ 2 := by
  intro c f g t r hplus hdiff
  let m := k / 3
  have hm : m = 7 ∨ m = 11 := by rcases hk with rfl | rfl <;> decide
  have he : 3 * m = k := by rcases hk with rfl | rfl <;> decide
  have hkpos : 0 < (k : ℝ) := by rcases hk with rfl | rfl <;> norm_num
  have hsp : 0 < sqrt p := sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hsk : 0 < sqrt k := sqrt_pos.mpr hkpos
  have hc : 4 * c = p + 1 := by dsimp [c]; omega
  have h3 : 4 * c % 3 ≠ 1 := by omega
  have hm' : 4 * c % m ≠ 1 := by
    have hnd : ¬m ∣ p := fun h ↦ by rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
    by_contra h
    rw [hc, Nat.add_mod] at h
    rcases hm with hm | hm <;> rw [hm] at h hnd <;> omega
  have hd : (sqrt p) ^ 2 = 4 * c - 1 := by
    rw [sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (show (p : ℤ) = 4 * c - 1 by omega)
  obtain ⟨F, hF, hb⟩ := principal_epstein_block_bound hm h3 hm' hsp hd
  rw [he] at hF hb
  have ht : Tendsto t atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun N ↦ ?_⟩
    · simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    · exact lt_add_of_pos_right _ (by positivity : 0 < 1 / ((N : ℝ) + 1))
  have hminus := negative_twist_limit hk hp hl hr
  have hprod := Complex.continuous_re.continuousAt.tendsto.comp ((hplus.mul hminus).comp ht)
  have hid := tendsto_nhds_unique hdiff (hF.sub hprod)
  let A := (gaussClassNumber (-((k * p : ℕ) : ℤ)) : ℝ)
  have hvalue : F = 2 * π * (A * U) / (k * sqrt p) := by
    have hreal : 0 = F - (2 * U / sqrt k) * (π * A / (sqrt k * sqrt p)) := by
      simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using hid
    have hFr := sub_eq_zero.mp hreal.symm
    rw [hFr]
    field_simp
    linear_combination A * U * (sq_sqrt hkpos.le).symm
  rw [hvalue, euler_factors hk] at hb
  have hmain : (k : ℝ) / 12 * (if k = 21 then (128 / 147 : ℝ) else 320 / 363) =
      (if k = 21 then (32 / 21 : ℝ) else 80 / 33) := by
    rcases hk with rfl | rfl <;> norm_num
  have hbound := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k : ℝ) * sqrt p / (2 * π))
  rw [← abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * sqrt p / (2 * π)), ← abs_mul] at hbound
  change |A * U - _| ≤ _
  convert hbound using 1
  · congr 1
    rw [← hmain]
    field_simp
    ring
  · rw [abs_of_pos (by positivity)]
    dsimp only [r]
    field_simp
    ring

end MetaMathlibExt.StarkHeegner
