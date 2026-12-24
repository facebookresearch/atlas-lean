/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ContinentIsland.Jacobian
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse eigenvalues and strict stability thresholds -/

open Matrix Polynomial

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ContinentIsland

/-- Discriminant of the transverse quadratic for the edge with selection advantage `s`.
At that polymorphism `m < s`, and this expression equals `(s−ρ)² + 4ρ(s−m)`.

Source: Bürger and Akerman, [PMC3257863, equations (3.6) and (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def discriminant (s m ρ : ℝ) : ℝ := (s + ρ) ^ 2 - 4 * m * ρ

/-- Ordered real roots (smaller first) of a monic quadratic with the stated trace and
nonnegative discriminant. For negative arguments this is the totalized square root.

Source: Bürger and Akerman, [PMC3257863, equations (3.6) and (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def roots (s Δ : ℝ) : ℝ × ℝ := ((s - Real.sqrt Δ) / 2, (s + Real.sqrt Δ) / 2)

/-- Smaller and larger transverse eigenvalue at the first marginal polymorphism.

Source: Bürger and Akerman, [PMC3257863, equation (3.6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def firstRoots (R : Rates) : ℝ × ℝ :=
  roots (2 * R.b - R.a - R.r) (discriminant R.a R.m R.r)

/-- Smaller and larger transverse eigenvalue at the second marginal polymorphism.

Source: Bürger and Akerman, [PMC3257863, equation (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def secondRoots (R : Rates) : ℝ × ℝ :=
  roots (2 * R.a - R.b - R.r) (discriminant R.b R.m R.r)

/-- The second marginal polymorphism's threshold `α(1+(β−α)/ρ)`. This expression has the
threshold interpretation only for positive recombination.

Source: Bürger and Akerman, [PMC3257863, equation (3.11)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def secondThreshold (R : Rates) : ℝ := R.a * (1 + (R.b - R.a) / R.r)

private theorem disc_nonneg {s m ρ : ℝ} (hm : m ≤ s) (hr : 0 ≤ ρ) :
    0 ≤ discriminant s m ρ := by
  unfold discriminant
  nlinarith only [sq_nonneg (s - ρ), mul_nonneg hr (sub_nonneg.mpr hm)]

private theorem roots_sum (s d : ℝ) : (roots s d).1 + (roots s d).2 = s := by
  unfold roots
  ring

private theorem roots_prod {s c d : ℝ} (hd : 0 ≤ d) (he : d = s ^ 2 - 4 * c) :
    (roots s d).1 * (roots s d).2 = c := by
  have h : (Real.sqrt d) ^ 2 = s ^ 2 - 4 * c := (Real.sq_sqrt hd).trans he
  unfold roots
  dsimp only
  linear_combination (-1 / 4 : ℝ) * h

private theorem between_roots {s c d x : ℝ} (hd : 0 ≤ d) (he : d = s ^ 2 - 4 * c)
    (hx : x ^ 2 - s * x + c < 0) : (roots s d).1 < x ∧ x < (roots s d).2 := by
  have horder : (roots s d).1 ≤ (roots s d).2 := by
    unfold roots
    dsimp only
    linarith only [Real.sqrt_nonneg d]
  have hs := roots_sum s d
  have hp := roots_prod hd he
  have hf : (x - (roots s d).1) * (x - (roots s d).2) = x ^ 2 - s * x + c := by
    linear_combination -x * hs + hp
  constructor
  · by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (h.trans horder)))) (hf ▸ hx)
  · by_contra! h
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (horder.trans h))
      (sub_nonneg.mpr h))) (hf ▸ hx)

private theorem quadratic_factor {s c d : ℝ} (hd : 0 ≤ d) (he : d = s ^ 2 - 4 * c) :
    X ^ 2 - C s * X + C c = (X - C (roots s d).1) * (X - C (roots s d).2) := by
  have hs := congrArg C (roots_sum s d)
  have hp := congrArg C (roots_prod hd he)
  simp only [map_add] at hs
  simp only [map_mul] at hp
  linear_combination X * hs - hp

private theorem first_disc_identity (R : Rates) : discriminant R.a R.m R.r =
    (2 * R.b - R.a - R.r) ^ 2 - 4 * (R.b * (R.b - R.a - R.r) + R.m * R.r) := by
  unfold discriminant
  ring

private theorem second_disc_identity (R : Rates) : discriminant R.b R.m R.r =
    (2 * R.a - R.b - R.r) ^ 2 - 4 * (R.a * (R.a - R.b - R.r) + R.m * R.r) := by
  unfold discriminant
  ring

/-- All the first marginal equilibrium's eigenvalues are real, counted by the three
linear factors here.

Source: Bürger and Akerman, [PMC3257863, equation (3.6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The real factorization follows from the nonnegative discriminant. -/
theorem charpoly_firstEdge_real (R : Rates) (ha : R.a ≠ 0)
    (hm : R.m ≤ R.a) (hr : 0 ≤ R.r) :
    (jacobian R (firstEdge R)).charpoly = (X - C (R.m - R.a)) *
      ((X - C (firstRoots R).1) * (X - C (firstRoots R).2)) := by
  rw [charpoly_firstEdge R ha, quadratic_factor (disc_nonneg hm hr) (first_disc_identity R)]
  rfl

/-- All the second marginal equilibrium's eigenvalues are real, counted by the three
linear factors here, including at zero recombination.

Source: Bürger and Akerman, [PMC3257863, equation (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The real factorization follows from the nonnegative discriminant. -/
theorem charpoly_secondEdge_real (R : Rates) (hb : R.b ≠ 0)
    (hm : R.m ≤ R.b) (hr : 0 ≤ R.r) :
    (jacobian R (secondEdge R)).charpoly = (X - C (R.m - R.b)) *
      ((X - C (secondRoots R).1) * (X - C (secondRoots R).2)) := by
  rw [charpoly_secondEdge R hb, quadratic_factor (disc_nonneg hm hr) (second_disc_identity R)]
  rfl

/-- The first marginal equilibrium always has a positive transverse eigenvalue at
`0 < m < α ≤ β`, including zero recombination.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, after equation (3.6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The transverse quadratic is negative at `β−m`, so its larger root exceeds that number. -/
theorem firstRoot_pos (R : Rates) (hab : R.a ≤ R.b) (hm : 0 < R.m) (hma : R.m < R.a)
    (hr : 0 ≤ R.r) : 0 < (firstRoots R).2 := by
  have he : (R.b - R.m) ^ 2 - (2 * R.b - R.a - R.r) * (R.b - R.m) +
      (R.b * (R.b - R.a - R.r) + R.m * R.r) = R.m * (R.m - R.a) := by ring
  have hz : R.b - R.m < (firstRoots R).2 :=
    (between_roots (disc_nonneg hma.le hr) (first_disc_identity R)
      (he ▸ mul_neg_of_pos_of_neg hm (sub_neg.mpr hma))).2
  linarith

/-- With positive recombination, the smaller transverse root at the second marginal
polymorphism lies below `α−β`. At zero recombination this strict inequality need not hold.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equation (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The strict bound is derived by evaluating the quadratic at `α−β`. -/
theorem secondSmall_lt (R : Rates) (hm : R.m < R.b) (hr : 0 < R.r) :
    (secondRoots R).1 < R.a - R.b := by
  have he : (R.a - R.b) ^ 2 - (2 * R.a - R.b - R.r) * (R.a - R.b) +
      (R.a * (R.a - R.b - R.r) + R.m * R.r) = (R.m - R.b) * R.r := by ring
  exact (between_roots (disc_nonneg hm.le hr.le) (second_disc_identity R)
    (he ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hm) hr)).1

/-- Under positive recombination and `m < β`, the larger transverse root is negative
exactly above the threshold `m_B` and positive exactly below it. At equality it is zero;
this result does not classify nonlinear stability at equality.

Source: Bürger and Akerman, [PMC3257863, equations (3.10)–(3.13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The sign test follows from the negative smaller root and the factor `ρ(m−m_B)`. -/
theorem secondRoot_sign (R : Rates) (hab : R.a ≤ R.b) (hm : R.m < R.b) (hr : 0 < R.r) :
    ((secondRoots R).2 < 0 ↔ secondThreshold R < R.m) ∧
    ((secondRoots R).2 = 0 ↔ R.m = secondThreshold R) ∧
    (0 < (secondRoots R).2 ↔ R.m < secondThreshold R) := by
  have hneg : (secondRoots R).1 < 0 :=
    (secondSmall_lt R hm hr).trans_le (sub_nonpos.mpr hab)
  have hp : (secondRoots R).1 * (secondRoots R).2 = R.r * (R.m - secondThreshold R) := by
    change (roots (2 * R.a - R.b - R.r) (discriminant R.b R.m R.r)).1 *
      (roots (2 * R.a - R.b - R.r) (discriminant R.b R.m R.r)).2 = _
    rw [roots_prod (disc_nonneg hm.le hr.le) (second_disc_identity R)]
    unfold secondThreshold
    field_simp [hr.ne']
    ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have ht := mul_pos_of_neg_of_neg hneg h
    rw [hp] at ht
    exact sub_pos.mp (pos_of_mul_pos_right ht hr.le)
  · by_contra! hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hneg.le hn
    rw [hp] at ht
    exact (not_le_of_gt (mul_pos hr (sub_pos.mpr h))) ht
  · rw [h, mul_zero] at hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left hr.ne')
  · rw [h, sub_self, mul_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hneg.ne
  · have ht := mul_neg_of_neg_of_pos hneg h
    rw [hp] at ht
    exact sub_neg.mp (neg_of_mul_neg_right ht hr.le)
  · by_contra! hn
    have ht := mul_nonneg_of_nonpos_of_nonpos hneg.le hn
    rw [hp] at ht
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hr (sub_neg.mpr h))) ht

/-- Without recombination the transverse roots at the second marginal polymorphism are
`α−β` and `α`. In particular its smaller root is zero when the selection rates are equal.

Source: Bürger and Akerman, [PMC3257863, equation (3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The degenerate case follows by evaluation without using the divided threshold `m_B`. -/
theorem secondRoots_zero_recombination (R : Rates) (hb : 0 ≤ R.b) (hr : R.r = 0) :
    secondRoots R = (R.a - R.b, R.a) := by
  unfold secondRoots roots discriminant
  simp only [hr, add_zero, mul_zero, sub_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg hb]
  congr 1 <;> ring

/-- With positive recombination there is room strictly between `m_B` and `β` exactly
when `α` is below both `β` and `ρ`.

Source: Bürger and Akerman, [PMC3257863, equations (3.11)–(3.12)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The interval condition is reduced here to a product of the two rate differences. -/
theorem second_window_iff (R : Rates) (hab : R.a ≤ R.b) (hr : 0 < R.r) :
    secondThreshold R < R.b ↔ R.a < min R.r R.b := by
  have he : R.r * (R.b - secondThreshold R) = (R.b - R.a) * (R.r - R.a) := by
    unfold secondThreshold
    field_simp [hr.ne']
    ring
  rw [lt_min_iff]
  constructor
  · intro h
    have hp : 0 < (R.b - R.a) * (R.r - R.a) := he ▸ mul_pos hr (sub_pos.mpr h)
    have hρ : 0 < R.r - R.a := pos_of_mul_pos_right hp (sub_nonneg.mpr hab)
    exact ⟨sub_pos.mp hρ, sub_pos.mp (pos_of_mul_pos_left hp hρ.le)⟩
  · rintro ⟨hρ, hb⟩
    have hp : 0 < R.r * (R.b - secondThreshold R) :=
      he.symm ▸ mul_pos (sub_pos.mpr hb) (sub_pos.mpr hρ)
    exact sub_pos.mp (pos_of_mul_pos_right hp hr.le)

private theorem hurwitz_three_real {J : Matrix (Fin 3) (Fin 3) ℝ} {x y z : ℝ}
    (h : J.charpoly = (X - C x) * ((X - C y) * (X - C z))) :
    J.IsHurwitz ↔ x < 0 ∧ y < 0 ∧ z < 0 := by
  have hs (w : ℂ) : w ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      w = (x : ℂ) ∨ w = (y : ℂ) ∨ w = (z : ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h,
      Polynomial.IsRoot, eval_map]
    simp [mul_eq_zero, sub_eq_zero, Complex.coe_algebraMap]
  constructor
  · intro hj
    refine ⟨?_, ?_, ?_⟩
    · simpa using hj (x : ℂ) ((hs _).2 (Or.inl rfl))
    · simpa using hj (y : ℂ) ((hs _).2 (Or.inr (Or.inl rfl)))
    · simpa using hj (z : ℂ) ((hs _).2 (Or.inr (Or.inr rfl)))
  · rintro ⟨hx, hy, hz⟩ w hw
    rcases (hs w).1 hw with hw | hw | hw
    · simpa [hw] using hx
    · simpa [hw] using hy
    · simpa [hw] using hz

/-- The continental equilibrium is strictly linearly stable exactly above the larger of
its two relevant thresholds. This is not an equivalence for nonlinear stability at equality.

Source: Bürger and Akerman, [PMC3257863, equations (3.3)–(3.4) and §3.4.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The equivalence concerns the real parts of all three eigenvalues. -/
theorem continent_hurwitz_iff (R : Rates) (hab : R.a ≤ R.b) :
    (jacobian R continent).IsHurwitz ↔ max R.b (continentThreshold R) < R.m := by
  rw [hurwitz_three_real (by simpa only [mul_assoc] using charpoly_continent R), max_lt_iff]
  constructor
  · rintro ⟨-, hb, hc⟩
    exact ⟨sub_neg.mp hb, sub_neg.mp hc⟩
  · rintro ⟨hb, hc⟩
    exact ⟨sub_neg.mpr (hab.trans_lt hb), sub_neg.mpr hb, sub_neg.mpr hc⟩

/-- The second marginal equilibrium is strictly linearly stable precisely beyond its
threshold, for positive recombination and while the polymorphism is admissible.

Source: Bürger and Akerman, [PMC3257863, equations (3.9)–(3.13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The strict equivalence is derived from the tangent and two transverse roots. -/
theorem secondEdge_hurwitz_iff (R : Rates) (hab : R.a ≤ R.b)
    (hm0 : 0 < R.m) (hm : R.m < R.b) (hr : 0 < R.r) :
    (jacobian R (secondEdge R)).IsHurwitz ↔ secondThreshold R < R.m := by
  rw [hurwitz_three_real (charpoly_secondEdge_real R (hm0.trans hm).ne' hm.le hr.le)]
  have hminus := (secondSmall_lt R hm hr).trans_le (sub_nonpos.mpr hab)
  exact ⟨fun h => (secondRoot_sign R hab hm hr).1.mp h.2.2,
    fun h => ⟨sub_neg.mpr hm, hminus, (secondRoot_sign R hab hm hr).1.mpr h⟩⟩

/-- The coupling polymorphism is strictly linearly stable for positive selection, no
recombination, and migration below the combined advantage.

Source: Bürger and Akerman, [PMC3257863, §3.1.3 after equation (3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The sign result is derived from the three linear factors of its characteristic polynomial. -/
theorem couplingEdge_hurwitz (R : Rates) (ha : 0 < R.a) (hb : 0 < R.b)
    (hm : R.m < R.a + R.b) (hr : R.r = 0) : (jacobian R (couplingEdge R)).IsHurwitz := by
  have hp := charpoly_couplingEdge R (add_pos ha hb).ne' hr
  rw [mul_assoc] at hp
  rw [hurwitz_three_real hp]
  exact ⟨neg_lt_zero.mpr ha, neg_lt_zero.mpr hb, sub_neg.mpr hm⟩

end Domains.Biology.PopulationGenetics.ContinentIsland
