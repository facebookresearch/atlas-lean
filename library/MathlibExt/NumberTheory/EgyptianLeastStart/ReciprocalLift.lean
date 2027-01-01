/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.SmallTargets
import Mathlib.Data.Nat.Cast.Field

/-!
# Lifting a residue cover through the rational interval

For `t ≥ 10000`, a bound `U` adequate through `100t`, and a prime `p` above `height t U`,
suppose the lcm through `t` is at least `2000p`. For each residue choose a numerator
giving that residue after division by the lcm and a rational in the target interval.
To return to the prime field, clear the identity by a product prime to `p`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

variable {p t U D a : ℕ}

/-- With denominators nonzero modulo the prime, use `clear_sum` and `Nat.cast_div`
to reduce an equality between a sum of unit fractions and a rational quotient. -/
private lemma reduce_sum [Fact p.Prime] (hD : (D : ZMod p) ≠ 0) {s : Finset ℕ}
    (hs : ∀ n ∈ s, (n : ZMod p) ≠ 0) (he : ∑ n ∈ s, (1 : ℚ) / n = a / (D : ℚ)) :
    ∑ n ∈ s, (n : ZMod p)⁻¹ = a / (D : ZMod p) := by
  let A := D * ∏ n ∈ s, n
  have hA : (A : ZMod p) ≠ 0 := by
    unfold A
    rw [Nat.cast_mul, Nat.cast_prod]
    exact mul_ne_zero hD (prod_ne_zero_iff.mpr hs)
  have hdiv (n : ℕ) (hn : n ∈ s) : n ∣ A :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem id hn) _
  have hd : D ∣ A := dvd_mul_right _ _
  have hnat : ∑ n ∈ s, A / n = A / D * a := by
    apply Nat.cast_injective (R := ℚ)
    have h := clear_sum hdiv
    rw [← Nat.cast_sum, Int.cast_natCast, he] at h
    rw [← h, Nat.cast_mul (A / D) a, Nat.cast_div_charZero hd]
    ring
  apply mul_left_cancel₀ hA
  rw [mul_sum]
  calc
    _ = (↑(∑ n ∈ s, A / n) : ZMod p) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_div (hdiv n hn) (hs n hn), div_eq_mul_inv]
    _ = _ := by rw [hnat, Nat.cast_mul, Nat.cast_div hd hD]; ring

private lemma choose_numerator [Fact p.Prime] (hD : 2000 * p ≤ D)
    (z : ZMod p) :
    ∃ a : ℕ, 1 / 2000 ≤ a / (D : ℚ) ∧ a / (D : ℚ) ≤ 1 / 1000 ∧
      (a : ZMod p) = (D : ZMod p) * z := by
  let b := (D + 1999) / 2000
  let r := (D : ZMod p) * z - b
  have hr := ZMod.val_lt r
  have hh : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  refine ⟨b + r.val, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hh, one_mul, mul_comm]
    exact_mod_cast (show D ≤ 2000 * (b + r.val) by unfold b; omega)
  · rw [div_le_div_iff₀ hh (by norm_num), one_mul]
    exact_mod_cast (show (b + r.val) * 1000 ≤ D by unfold b; omega)
  · rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact add_sub_cancel _ _

/-- If `t ≥ 10000`, `U` is adequate through `100t`, and `p` is a prime above
`height t U` with `2000p ≤ lcm(1,…,t)`, then `height t U` gives a residue cover
modulo `p`. -/
theorem lift_cover (ht : 10000 ≤ t) (hU : Adequate (100 * t) U) (hp : p.Prime)
    (hN : height t U < p) (hD : 2000 * p ≤ Nat.lcmUpto t) : Covers p (height t U) := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (↑(Nat.lcmUpto t) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.lcmUpto_ne_zero t⟩
    rw [Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hmem
    have := le_height t hU.1
    omega
  intro z
  obtain ⟨a, hl, hh, ha⟩ := choose_numerator hD z
  let M := modulus (height t U) (100 * t)
  have hd : Nat.lcmUpto t ∣ M :=
    (Nat.lcmUpto_dvd_lcmUpto (by omega : t ≤ 100 * t)).trans (Nat.dvd_lcm_right _ _)
  have hclear : ∃ w : ℤ, (M : ℚ) * (a / (Nat.lcmUpto t : ℚ)) = w := by
    refine ⟨↑(M / Nat.lcmUpto t * a), ?_⟩
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_div_charZero hd]
    ring
  obtain ⟨s, hs, he⟩ := small_targets ht hU hl hh hclear
  have hb (d : ℕ) (hd : d ∈ s) : 0 < d ∧ d < p :=
    ⟨Nat.zero_lt_of_lt (hs d hd).1, (hs d hd).2.1.trans_lt hN⟩
  refine ⟨s, fun d hd => ⟨(hs d hd).2.1, 0, d, (hb d hd).1, (hb d hd).2, by simp⟩, ?_⟩
  have hsd (d : ℕ) (hd : d ∈ s) : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (hb d hd).1 (hb d hd).2
  rw [reduce_sum hne hsd he, ha, mul_div_cancel_left₀ _ hne]

end MathlibExt.NumberTheory.EgyptianLeastStart
