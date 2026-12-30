/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PrimeCancellation
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The residue coordinate of two coprime generators

Use the filter obtained by letting the smaller generator tend to infinity.
Its eventual statements hold uniformly over all larger coprime generators.
The multiplier defining the residue is a unit. At a nonzero frequency `h`
the denominator is therefore between `c / |h|` and `c`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Filter Topology Real

/-- Coprime generators with `1 < c < d`. -/
structure Generators where
  c : ℕ
  d : ℕ
  small : 1 < c
  lt : c < d
  cop : c.Coprime d

namespace Generators

/-- The filter on coprime natural pairs `1 < c < d` obtained by letting `c` tend to infinity. -/
def large : Filter Generators := comap c atTop

/-- As the smaller of two coprime natural generators `1 < c < d` tends to infinity, so does `d`.
-/
theorem tendsto_d : Tendsto d large atTop :=
  tendsto_atTop_mono (fun g => g.lt.le) (tendsto_comap (f := c) (x := atTop))

/-- If a predicate `p` holds eventually along `large`, there exists a natural threshold `C` such
that `p` holds for every coprime pair `1 < c < d` with `C ≤ c`. -/
theorem uniform {p : Generators → Prop} (h : ∀ᶠ g in large, p g) :
    ∃ C : ℕ, ∀ g : Generators, C ≤ g.c → p g := by
  obtain ⟨C, hC⟩ := eventually_atTop.1 (eventually_comap.mp h)
  exact ⟨C, fun g hg => hC _ hg _ rfl⟩

variable (g : Generators)

/-- For coprime natural generators `1 < c < d`, the smaller generator is positive. -/
theorem c_pos : 0 < g.c := Nat.zero_lt_of_lt g.small

/-- For coprime natural generators `1 < c < d`, the larger generator is positive. -/
theorem d_pos : 0 < g.d := g.c_pos.trans g.lt

/-- The smaller generator of a coprime pair with `1 < c < d` is nonzero. -/
instance instNeZeroC : NeZero g.c := ⟨g.c_pos.ne'⟩

/-- The real product of the coprime natural generators `1 < c < d`. -/
def area : ℝ := g.c * (g.d : ℝ)

/-- The product of coprime natural generators `1 < c < d` is strictly positive. -/
theorem area_pos : 0 < g.area := by
  have := g.c_pos
  have := g.d_pos
  unfold area
  positivity

private theorem area_eq : g.area = ↑(g.c * g.d) := (Nat.cast_mul _ _).symm

/-- For coprime natural generators `1 < c < d`, the real product `cd` tends to infinity as `c`
tends to infinity. -/
theorem tendsto_area : Tendsto area large atTop := by
  simp only [funext area_eq]
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono ?_ (tendsto_comap (f := c)))
  exact fun g => Nat.le_mul_of_pos_right _ g.d_pos

/-- For coprime generators `1 < c < d`, the inverse of `d` in the units modulo `c`. -/
def inverse : (ZMod g.c)ˣ := (ZMod.unitOfCoprime g.d g.cop.symm)⁻¹

/-- For coprime generators `1 < c < d`, the least nonnegative residue of `n` times the inverse of
`d` modulo `c`. -/
def residue (n : ℕ) := ((g.inverse : ZMod g.c) * n).val

/-- For coprime generators `1 < c < d`, divide the least nonnegative residue of `n` times the
modular inverse of `d` modulo `c` by `c` in the reals. -/
def position (n : ℕ) : ℝ := (g.residue n : ℝ) / g.c

/-- For coprime generators `1 < c < d` and any natural `n`, the residue of `n` times the inverse
of `d` modulo `c` is less than `c`. -/
theorem residue_lt (n : ℕ) : g.residue n < g.c := ZMod.val_lt _

/-- For coprime generators `1 < c < d` and any natural `n`, its normalized residue belongs to
`[0,1)`. -/
theorem position_mem (n : ℕ) : g.position n ∈ Set.Ico (0 : ℝ) 1 := by
  have := g.c_pos
  refine ⟨by unfold position; positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast g.residue_lt n

/-- For coprime generators `1 < c < d` and any natural `n`, multiplying its residue by `d` gives a
number congruent to `n` modulo `c`. -/
theorem residue_congr (n : ℕ) : g.d * g.residue n ≡ n [MOD g.c] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, residue, ZMod.natCast_zmod_val,
    ← mul_assoc, inverse, ← ZMod.coe_unitOfCoprime g.d g.cop.symm, Units.mul_inv, one_mul]

private def frequency (h : ℤ) : ZMod g.c := (h : ZMod g.c) * g.inverse

private def modulus (h : ℤ) := addOrderOf (g.frequency h)

private theorem modulus_le (h : ℤ) : g.modulus h ≤ g.c := by
  simpa [modulus, Nat.card_eq_fintype_card, ZMod.card] using
    (addOrderOf_le_card (x := g.frequency h))

private theorem le_modulus {h : ℤ} (hh : h ≠ 0) : g.c ≤ g.modulus h * h.natAbs := by
  have hp : 0 < g.modulus h := addOrderOf_pos _
  have he : ((↑(g.modulus h) * h : ℤ) : ZMod g.c) = 0 := by
    apply g.inverse.isUnit.mul_right_cancel
    rw [zero_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    simpa only [modulus, frequency, nsmul_eq_mul] using addOrderOf_nsmul_eq_zero (g.frequency h)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at he
  exact Nat.le_of_dvd (Nat.mul_pos hp (Int.natAbs_pos.mpr hh)) he

private theorem tendsto_modulus {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun g : Generators => g.modulus h) large atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [(tendsto_comap (f := c)).eventually
    (eventually_ge_atTop (N * h.natAbs))] with g hg
  exact Nat.le_of_mul_le_mul_right (hg.trans (g.le_modulus hh)) (Int.natAbs_pos.mpr hh)

private theorem realizes (h : ℤ) :
    ∃ χ : AddChar (ZMod (g.modulus h)) ℂ, χ.IsPrimitive ∧
      ∀ n : ℕ, fourier h (g.position n : UnitAddCircle) = χ n := by
  let x := g.frequency h
  let f : {f : ℤ →+ ZMod g.c // f (g.modulus h) = 0} :=
    ⟨zmultiplesHom _ x, by
      rw [zmultiplesHom_apply, natCast_zsmul]
      exact addOrderOf_nsmul_eq_zero x⟩
  let e := ZMod.lift (g.modulus h) f
  have hi : Function.Injective e := by
    refine (ZMod.lift_injective _).mpr fun m hm => ?_
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, modulus, addOrderOf_dvd_iff_zsmul_eq_zero]
    exact hm
  refine ⟨ZMod.stdAddChar.compAddMonoidHom e,
    AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_, ?_⟩
  · intro a ha
    rw [AddChar.compAddMonoidHom_apply, ← (ZMod.stdAddChar (N := g.c)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff] at ha
    exact hi (ha.trans (map_zero e).symm)
  · intro n
    have he : e n = (n : ZMod g.c) * x := by
      unfold e
      rw [← Int.cast_natCast n, ZMod.lift_coe]
      change (n : ℤ) • x = _
      rw [natCast_zsmul, nsmul_eq_mul]
    rw [AddChar.compAddMonoidHom_apply, he, position, residue, ← ZMod.toAddCircle_apply,
      fourier_apply, ← map_zsmul, zsmul_eq_mul]
    have hx : (h : ZMod g.c) * (g.inverse * (n : ZMod g.c)) = n * x := by
      unfold x frequency
      ring
    rw [hx]
    rfl

private theorem modulus_range (h : ℤ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ g : Generators in large, (g.modulus h : ℝ) ≤ exp (3 * log (t * g.area) / 4) := by
  have hc : Tendsto (fun g : Generators => (g.c : ℝ)) large atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := c))
  filter_upwards [(tendsto_log_atTop.comp hc).eventually (eventually_ge_atTop (-2 * log t)),
    hc.eventually (eventually_ge_atTop 1)] with g hg h1
  change -2 * log t ≤ log g.c at hg
  have hcp : (0 : ℝ) < g.c := by exact_mod_cast g.c_pos
  have hdp : (0 : ℝ) < g.d := by exact_mod_cast g.d_pos
  refine (show (g.modulus h : ℝ) ≤ g.c by exact_mod_cast g.modulus_le h).trans ?_
  rw [← log_le_iff_le_exp hcp, log_mul ht.ne' g.area_pos.ne', area, log_mul hcp.ne' hdp.ne']
  have hd := log_le_log hcp (show (g.c : ℝ) ≤ g.d by exact_mod_cast g.lt.le)
  linarith [log_nonneg h1]

/-- Fix a nonzero integer frequency `h` and `t > 0`. For coprime generators `1 < c < d`, sum the
Fourier character of frequency `h` at the normalized residues of primes up to `tcd` with weights
`log p / (tcd)`. This sum tends to zero as `c` tends to infinity. -/
theorem tendsto_frequency {h : ℤ} (hh : h ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun g : Generators =>
      primeSum (t * g.area) (fun n => fourier h (g.position n : UnitAddCircle)) /
        ↑(t * g.area)) large (𝓝 0) :=
  prime_phase (tendsto_area.const_mul_atTop ht) (tendsto_modulus hh)
    (modulus_range h ht) (Eventually.of_forall fun g => g.realizes h)

end Generators

end MetaMathlibExt.SemigroupPrimes
