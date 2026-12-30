/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathlibExt.NumberTheory.DirichletAbelSeries
import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesLattice

/-!
# The real nonprincipal character modulo four

The partial sums of the nonprincipal character modulo four are zero or one. Abel summation shows
that the Dirichlet beta function has no positive real zero and gives a constant bounding its
modulus by a multiple of `‖s‖` for `Re s ≥ 1/2`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex DirichletCharacter Finset

/-- The character modulo four taking the values $1,-1$ on $1,3$, respectively. -/
def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- For each natural number `n`, the character is zero on even inputs, one on inputs congruent
to one modulo four, and minus one on those congruent to three modulo four. -/
lemma chi_nat (n : ℕ) : chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- The character modulo four obtained from `ZMod.χ₄` takes only the values zero, one, and minus
one. -/
lemma chi_quadratic : chi.IsQuadratic := ZMod.isQuadratic_χ₄.comp _

/-- The character `chi` takes the value `-1` at `-1`. -/
lemma chi_odd : chi.Odd := by
  have h := chi_nat 3
  rw [show ((3 : ℕ) : ZMod 4) = -1 by decide] at h
  exact h

/-- The character `chi` differs from the principal character modulo four. -/
lemma chi_ne_one : chi ≠ 1 := by
  intro h
  apply chi_odd.not_even
  rw [h]
  exact MulChar.one_apply (isUnit_one.neg)

/-- The conductor of `chi` equals its modulus, four. -/
lemma chi_primitive : chi.IsPrimitive := by
  have hd := chi.conductor_dvd_level
  by_contra he
  have h2 : chi.conductor ∣ 2 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    have hne : chi.conductor ≠ 4 := he
    have hn : chi.conductor ≠ 3 := fun h => (by decide : ¬ 3 ∣ 4) (h ▸ hd)
    have hp := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 4)
    have : chi.conductor = 1 ∨ chi.conductor = 2 := by omega
    rcases this with h | h <;> simp [h]
  have hz : (-1 : ZMod chi.conductor) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff 2 _).mpr h2
    rw [neg_eq_iff_add_eq_zero]
    norm_num at h
    simpa [one_add_one_eq_two] using h
  have h := changeLevel_eq_cast_of_dvd' chi.primitiveCharacter hd
    (a := -1) ⟨-1, 0, by simp⟩
  rw [changeLevel_primitiveCharacter] at h
  simp only [Int.cast_neg, Int.cast_one, hz, map_one] at h
  have h' : chi (-1) = -1 := chi_odd
  exact (by norm_num : (-1 : ℂ) ≠ 1) (h'.symm.trans h)

/-- The Dirichlet beta function has no positive real zero. -/
theorem beta_ne_zero {x : ℝ} (hx : 0 < x) : chi.LFunction x ≠ 0 := by
  have h := hasSum_re (MathlibExt.NumberTheory.dirichlet_abel_series chi chi_ne_one x hx)
  suffices 0 < (chi.LFunction x).re by
    intro he
    simp [he] at this
  rw [← h.tsum_eq]
  have gap (n : ℕ) : 0 < ((((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ))) -
      ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))).re := by
    have r (m : ℕ) : (m : ℂ) ^ (-(x : ℂ)) = ((m : ℝ) ^ (-x) : ℝ) := by
      simp [ofReal_cpow (Nat.cast_nonneg m)]
    rw [r, r, ← ofReal_sub, ofReal_re]
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity) (by push_cast; linarith)
      (by linarith))
  apply h.summable.tsum_pos _ 0
  · simpa [chi_nat] using gap 0
  · intro n
    simp only [chi, MulChar.ringHomComp_apply, ← map_sum, MetaMathlibExt.chiFour_sum]
    split
    · simpa using (gap n).le
    · simp

/-- There is a real constant `C` such that the Dirichlet beta function has modulus at most
`‖s‖ * C` for every complex `s` with `Re s ≥ 1/2`. -/
theorem beta_bound : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖chi.LFunction s‖ ≤ ‖s‖ * C := by
  obtain ⟨C, _, hC⟩ := MathlibExt.NumberTheory.norm_LFunction_le_rpow_mul zero_lt_one le_rfl
  refine ⟨C * 4, fun s hs => ?_⟩
  rw [mul_comm ‖s‖]
  simpa using hC chi chi_ne_one s (by linarith)

end MathlibExt.NumberTheory.ChebyshevRace
