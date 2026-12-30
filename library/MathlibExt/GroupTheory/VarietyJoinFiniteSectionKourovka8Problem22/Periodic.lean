/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Jet

/-!
# Two observations of a translated pair

A four-periodic binary profile of sum zero controls which values of the slope
observation are retained. At every odd prime the difference of the selected
observations agrees with the difference of two linear observations at three.
-/

@[expose] public noncomputable section

namespace GroupLawSeparation

variable (l : K →ₗ[F] F)

/-- The first coordinate of each shift, measured by a binary functional. -/
def pulse (a : A) (i : ℤ) : F := l (shift i a).1

/-- The pulse repeats every four steps. -/
abbrev Repeats (a : A) : Prop := Function.Periodic (pulse l a) 4

/-- The sum of the four consecutive readings starting at zero. -/
def total (a : A) : F := pulse l a 0 + pulse l a 1 + pulse l a 2 + pulse l a 3

/-- Keep the slope observation with all prime bits set only where the first
two readings differ. -/
def selected (a : A) : F := (pulse l a 0 + pulse l a 1) * observe (fun _ => 1) a

variable {l} {a : A}

/-- A pulse with period four is determined by the index modulo four. -/
theorem pulse_mod (ha : Repeats l a) (i : ℤ) :
    pulse l a i = pulse l a (i % 4) := by
  have e := ha.int_mul (i / 4) (i % 4)
  rwa [Int.cast_id, show i % 4 + i / 4 * 4 = i by omega] at e

/-- Adding translation pairs adds their readings. -/
theorem pulse_add (l : K →ₗ[F] F) (a b : A) (i : ℤ) :
    pulse l (a + b) i = pulse l a i + pulse l b i := by
  simp only [pulse, shift_add, Prod.fst_add, map_add]

/-- The pulse of a shifted translation is the correspondingly shifted pulse. -/
theorem pulse_shift (l : K →ₗ[F] F) (a : A) (d i : ℤ) :
    pulse l (shift d a) i = pulse l a (i + d) := by simp only [pulse, shift_shift]

/-- The four-term sum is unchanged by shifting a pair whose pulse has period four. -/
theorem total_shift (ha : Repeats l a) (d : ℤ) : total l (shift d a) = total l a := by
  have step (n : ℤ) : total l (shift (n + 1) a) = total l (shift n a) := by
    have h : pulse l a (3 + (1 + n)) = pulse l a n := by
      rw [show 3 + (1 + n) = n + 4 by omega, ha]
    simp only [total, pulse_shift, h, zero_add, show n + 1 = 1 + n by omega,
      show 1 + (1 + n) = 2 + n by omega, show 2 + (1 + n) = 3 + n by omega]
    ac_rfl
  induction d using Int.induction_on with
  | zero => rw [shift_zero]
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← step (-(n : ℤ) - 1), sub_add_cancel, ih]

private theorem pulse_H (l : K →ₗ[F] F) (a : A) (d i : ℤ) :
    pulse l (H d a) i = pulse l a i + pulse l a (i + d) := by
  simp only [pulse, H, shift_add, Prod.fst_add, map_add, shift_shift]

private theorem selector (ha : Repeats l a) (hz : total l a = 0) (d : ℤ) :
    pulse l (H d a) 0 + pulse l (H d a) 1 =
      if Odd d then pulse l a 1 + pulse l a 3 else 0 := by
  simp only [pulse_H, zero_add, pulse_mod ha d, pulse_mod ha (1 + d)]
  have e : pulse l a 0 + pulse l a 2 = pulse l a 1 + pulse l a 3 := by
    apply add_right_cancel (b := pulse l a 1 + pulse l a 3)
    rw [add_twice, ← hz, total]
    ac_rfl
  simp only [Int.odd_iff]
  rcases (show d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 by omega) with h|h|h|h
  · rw [h, show (1 + d) % 4 = 1 by omega, ite_eq_right (by omega), add_twice, add_twice, add_zero]
  · rw [h, show (1 + d) % 4 = 2 by omega, ite_eq_left (by omega), ← e, add_assoc,
      ← add_assoc (pulse l a 1), add_twice, zero_add]
  · rw [h, show (1 + d) % 4 = 3 by omega, ite_eq_right (by omega), e, add_twice]
  · rw [h, show (1 + d) % 4 = 0 by omega, ite_eq_left (by omega), add_add_add_comm,
      add_comm (pulse l a 3), add_add_add_comm, add_twice, zero_add]

private theorem difference (ha : Repeats l a) (d : ℤ) :
    l (H (3 * d) a).1 + l (H d a).1 =
      if Odd d then pulse l a 1 + pulse l a 3 else 0 := by
  change (l (a.1 + (shift _ a).1) + l (a.1 + (shift _ a).1)) = _
  rw [map_add, map_add, add_add_add_comm, add_twice, zero_add]
  change pulse l a (3 * d) + pulse l a d = _
  rw [pulse_mod ha (3 * d), pulse_mod ha d]
  simp only [Int.odd_iff]
  rcases (show d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 by omega) with h|h|h|h
  · rw [h, show 3 * d % 4 = 0 by omega, ite_eq_right (by omega), add_twice]
  · rw [h, show 3 * d % 4 = 3 by omega, ite_eq_left (by omega), add_comm]
  · rw [h, show 3 * d % 4 = 2 by omega, ite_eq_right (by omega), add_twice]
  · rw [h, show 3 * d % 4 = 1 by omega, ite_eq_left (by omega)]

/-- For a pair with four-periodic pulse of sum zero and any integer shift,
the change in the selected observation at an odd prime equals the change
in the linear observation at three. -/
theorem selected_prime (ha : Repeats l a) (hz : total l a = 0) (d : ℤ)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    selected l (H (p * d) a) + selected l (H d a) =
      l (H (3 * d) a).1 + l (H d a).1 := by
  have hodd : Odd ((p : ℤ) * d) ↔ Odd d := by simp [Int.odd_mul, ho]
  simp only [selected, selector ha hz, hodd]
  rw [← mul_add, jet _ ho, χ_prime _ hp, one_mul, difference ha]
  by_cases hd : Odd d
  · by_cases h : a.1 = 0
    · have he (n : ℤ) : pulse l a n = 0 := by simp [pulse, shift_fst, h]
      simp [he]
    simp [gate, hd, h]
  simp [hd]

private theorem orbit_independent : LinearIndependent F (fun j : ℤ => (shift j (1, 0)).1) := by
  let inc := IsScalarTower.toAlgHom F (PowerSeries F) K
  let t := inc PowerSeries.X
  have hi : Function.Injective inc := IsFractionRing.injective (PowerSeries F) K
  have ht : t ≠ 0 := (hi.ne PowerSeries.X_ne_zero).trans_eq (map_zero inc)
  rw [linearIndependent_iff']
  intro s c h k hk
  let m := s.min' ⟨k, hk⟩
  have he (j : ℤ) (hj : j ∈ s) :
      t ^ (-m) * (shift j (1, 0)).1 = inc (PowerSeries.X ^ (j - m).toNat) := by
    have hm : m ≤ j := Finset.min'_le _ _ hj
    rw [shift_fst, mul_one, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hm)]
    change t ^ (-m) * t ^ j = t ^ (j - m)
    rw [← zpow_add₀ ht, sub_eq_neg_add]
  have hz : ∑ j ∈ s, c j • (PowerSeries.X ^ (j - m).toNat : PowerSeries F) = 0 := by
    apply hi
    rw [map_sum, map_zero, ← mul_zero (t ^ (-m)), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [map_smul, ← he j hj, mul_smul_comm]
  have e := congrArg (PowerSeries.coeff (k - m).toNat) hz
  rw [map_sum, Finset.sum_eq_single_of_mem k hk, map_smul, PowerSeries.coeff_X_pow_self,
    smul_eq_mul, mul_one, map_zero] at e
  · exact e
  · intro j hj hjk
    have hj' : m ≤ j := Finset.min'_le _ _ hj
    have hk' : m ≤ k := Finset.min'_le _ _ hk
    rw [map_smul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), smul_zero]

/-- A binary functional reading one exactly at shifts of `(1,0)` by multiples of four. -/
theorem exists_pulse : ∃ l : K →ₗ[F] F,
    ∀ j, pulse l (1, 0) j = if j % 4 = 0 then 1 else 0 := by
  let c : ℤ → F := fun j => if j % 4 = 0 then 1 else 0
  obtain ⟨l, hl⟩ := ((Finsupp.linearCombination F c).comp orbit_independent.repr).exists_extend
  refine ⟨l, fun j => ?_⟩
  let u : Submodule.span F (Set.range (fun i : ℤ => (shift i (1, 0)).1)) :=
    ⟨(shift j (1, 0)).1, Submodule.subset_span ⟨j, rfl⟩⟩
  have e := LinearMap.congr_fun hl u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, orbit_independent.repr_eq_single j u rfl,
    Finsupp.linearCombination_single, one_smul] at e
  exact e

end GroupLawSeparation
