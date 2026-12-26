/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodicInterpolation
import MathlibExt.Probability.BerryEsseen.VanBeek.RolleCount
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bound between the interpolation nodes

For a positive grid order, multiply the derivative of the difference
between the interpolant and the line by a power of the phase.
The result is an ordinary polynomial in the phase. By Rolle's theorem
the roots on the open arc exhaust its degree, so each is simple.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open scoped ComplexConjugate Real
open Polynomial

private theorem phase_inj : Set.InjOn phase (Set.Ioo (0 : ℝ) 1) := by
  have sep (x y : ℝ) (hx : 0 < x) (hy : y < 1) (h : x < y) (he : phase x = phase y) :
      False := by
    apply phase_ne_one (sub_pos.mpr h) (show y - x < 1 by linarith)
    apply mul_right_cancel₀ (show phase x ≠ 0 by rw [phase_eq]; exact Complex.exp_ne_zero _)
    rw [← phase_add, sub_add_cancel, one_mul, he]
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => sep y x hy.1 hx.2 h he.symm)
    (le_of_not_gt fun h => sep x y hx.1 hy.2 h he)

private theorem no_multiple_node {f : ℝ → ℝ} {p : Polynomial ℂ} {n : ℕ} {x : ℝ}
    (hp : p ≠ 0) (hs : p.roots.Nodup) (hd : DifferentiableAt ℝ (deriv f) x)
    (he : ∀ y, p.eval (phase y) = phase y ^ n * (↑(deriv f y) : ℂ))
    (hz : deriv f x = 0) : deriv (deriv f) x ≠ 0 := by
  intro hzz
  have hφ : HasDerivAt phase (2 * π * Complex.I * phase x) x := by
    simpa using hasDerivAt_phase 1 x
  have h₁ := (p.hasDerivAt _).comp x hφ
  have h₂ := (hφ.pow n).mul hd.hasDerivAt.ofReal_comp
  have heq : ((fun z => p.eval z) ∘ phase) = (phase ^ n) * fun y => (↑(deriv f y) : ℂ) :=
    funext he
  rw [heq] at h₁
  have hmul := h₁.unique h₂
  have hn : 2 * (π : ℂ) * Complex.I * phase x ≠ 0 := by
    simp [Real.pi_ne_zero, phase_eq, Complex.exp_ne_zero]
  have hr : p.IsRoot (phase x) := by rw [IsRoot.def, he, hz]; simp
  have hr' : p.derivative.IsRoot (phase x) := by
    rw [IsRoot.def]
    apply (mul_eq_zero.mp (show _ * _ = (0 : ℂ) from ?_)).resolve_right hn
    simpa only [hz, hzz, Complex.ofReal_zero, mul_zero, add_zero] using hmul
  have hcount := Multiset.nodup_iff_count_le_one.mp hs (phase x)
  rw [count_roots] at hcount
  exact hcount.not_gt ((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hr, hr'⟩)

private theorem nonneg_of_phase_deriv {f : ℝ → ℝ} {p : Polynomial ℂ} {s : Finset ℝ}
    (hf : Continuous f) (hd : Differentiable ℝ (deriv f))
    (h₀ : 0 < f 0) (h₁ : f 1 = 0)
    (hs : ∀ x ∈ s, x ∈ Set.Ioo (0 : ℝ) 1 ∧ f x = 0 ∧ deriv f x = 0)
    (hp : p ≠ 0) (hdg : p.natDegree ≤ 2 * s.card)
    (he : ∀ y, p.eval (phase y) = phase y ^ s.card * (↑(deriv f y) : ℂ)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
  classical
  let a := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ deriv f x = 0}
  have hi : Set.InjOn phase a := phase_inj.mono fun _ h => h.1
  have hm : Set.MapsTo phase a p.roots.toFinset := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, he, hx.2]
    simp
  have ha : a.Finite := Set.Finite.of_finite_image
    (p.roots.toFinset.finite_toSet.subset hm.image_subset) hi
  have ht : ha.toFinset.card ≤ p.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn phase
    · rwa [Set.Finite.coe_toFinset]
    rwa [Set.Finite.coe_toFinset]
  have ht' := p.roots.toFinset_card_le
  have ht'' := p.card_roots'
  refine nonneg_of_critical_count (t := ha.toFinset) hf h₀ h₁ hs
    (fun x hx hx' => ha.mem_toFinset.mpr ⟨hx, hx'⟩) (by omega) ?_
  intro hc x hx
  have hnd : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact no_multiple_node hp hnd (hd x) he (hs x hx).2.2

private def slope (N k : ℕ) : ℂ := 2 * π * Complex.I * k * coeff N k

private def shifted (N : ℕ) : Polynomial ℂ :=
  (∑ k ∈ Finset.Ico 1 N,
    (C (slope N k) * X ^ (N - 1 + k) + C (conj (slope N k)) * X ^ (N - 1 - k))) -
      X ^ (N - 1)

private theorem degree_shifted (N : ℕ) : (shifted N).natDegree ≤ 2 * (N - 1) := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    apply natDegree_add_le_of_degree_le <;> apply (natDegree_C_mul_le _ _).trans <;>
      rw [natDegree_X_pow] <;> omega
  rw [natDegree_X_pow]
  omega

private def gap (N : ℕ) (x : ℝ) : ℝ := upper N x - (x - 1 / 2)

private theorem deriv_gap (N : ℕ) (x : ℝ) : deriv (gap N) x = deriv (upper N) x - 1 := by
  have hu := hasDerivAt_upper N x
  rw [hu.deriv]
  exact (hu.sub ((hasDerivAt_id' x).sub_const (1 / 2 : ℝ))).deriv

private theorem differentiable_gap_deriv (N : ℕ) : Differentiable ℝ (deriv (gap N)) := by
  intro x
  have he : deriv (gap N) = fun y =>
      2 * (∑ k ∈ Finset.Ico 1 N, slope N k * phase (k * y)).re - 1 :=
    funext fun y => by rw [deriv_gap, (hasDerivAt_upper N y).deriv]; rfl
  rw [he]
  have hd := HasDerivAt.fun_sum (u := Finset.Ico 1 N)
    (fun k _ => (hasDerivAt_phase k x).const_mul (slope N k))
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  exact ((hr.const_mul (2 : ℝ)).sub_const (1 : ℝ)).differentiableAt

private theorem eval_shifted (N : ℕ) (x : ℝ) :
    (shifted N).eval (phase x) = phase x ^ (N - 1) * (↑(deriv (gap N) x) : ℂ) := by
  rw [shifted, eval_sub, eval_finsetSum, eval_pow, eval_X, deriv_gap,
    (hasDerivAt_upper N x).deriv, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.add_conj,
    map_sum, mul_sub, mul_one, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hi : conj (phase x) = (phase x)⁻¹ := by
    rw [← phase_neg, phase_eq, phase_eq, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  have hk' := (Finset.mem_Ico.mp hk).2
  have hn : phase x ≠ 0 := Complex.exp_ne_zero _
  rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X, pow_add,
    pow_sub₀ _ hn (by omega : k ≤ N - 1), phase_nat_mul, map_mul, map_pow, hi, inv_pow]
  unfold slope
  ring

private theorem shifted_ne_zero {N : ℕ} (hN : 0 < N) : shifted N ≠ 0 := by
  have h := upper_deriv_node hN
  simp only [Nat.cast_zero, zero_div, ↓reduceIte] at h
  intro hp
  have he := eval_shifted N 0
  rw [hp, eval_zero, phase_zero, one_pow, one_mul, deriv_gap, h.deriv] at he
  simp [hN.ne'] at he

/-- For a positive denominator the interpolant lies above the line
`x - 1/2` throughout the closed unit interval, including the endpoint
where the periodic extension of the line jumps. -/
theorem line_le_upper {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - 1 / 2 ≤ upper N x := by
  let s := (Finset.Ico 1 N).image fun j : ℕ => (j : ℝ) / N
  have hs : s.card = N - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i _ j _ he
    exact_mod_cast (div_left_inj₀ (by positivity : (N : ℝ) ≠ 0)).mp he
  have hc : Continuous (upper N) := continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_upper N y).continuousAt
  apply sub_nonneg.mp
  change 0 ≤ gap N x
  refine nonneg_of_phase_deriv (p := shifted N) (s := s) (f := gap N)
    (hc.sub (continuous_id.sub continuous_const)) (differentiable_gap_deriv N) ?_ ?_ ?_
    (shifted_ne_zero hN) (by rw [hs]; exact degree_shifted N)
    (by rw [hs]; exact eval_shifted N) x hx
  · rw [gap, upper_zero hN]
    norm_num
  · have h := upper_periodic N 0
    rw [zero_add, upper_zero hN] at h
    rw [gap, h]
    norm_num
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
  have hj' : 0 < j := hj₁
  refine ⟨⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < N)).mpr
    (by exact_mod_cast hj₂)⟩, ?_, ?_⟩
  · rw [gap, upper_node hj' hj₂, sub_self]
  rw [deriv_gap, (upper_deriv_node hj₂).deriv, ite_eq_right hj'.ne', sub_self]

/-- The one-periodic sawtooth with value `1/2` at integers, so the
left limit is used at each jump. -/
def saw (x : ℝ) : ℝ := 1 / 2 - Int.fract (-x)

/-- Away from integers the sawtooth is the fractional part minus `1/2`,
by `Int.fract_neg`. -/
theorem saw_eq {x : ℝ} (h : Int.fract x ≠ 0) : saw x = Int.fract x - 1 / 2 := by
  rw [saw, Int.fract_neg h]
  ring

/-- The sawtooth is one-periodic by `Int.fract_sub_one`. -/
theorem saw_periodic : Function.Periodic saw 1 := by
  intro x
  rw [saw, neg_add, ← sub_eq_add_neg, Int.fract_sub_one, saw]

private theorem upper_fract (N : ℕ) (x : ℝ) : upper N (Int.fract x) = upper N x := by
  rw [Int.fract, ← mul_one (⌊x⌋ : ℝ), ((upper_periodic N).int_mul _).sub_eq]

/-- For every positive order the upper interpolant majorizes the
sawtooth on the whole real line, including the integers. -/
theorem saw_le_upper {N : ℕ} (hN : 0 < N) (x : ℝ) : saw x ≤ upper N x := by
  have h := line_le_upper hN (x := 1 - Int.fract (-x))
    ⟨sub_nonneg.mpr (Int.fract_lt_one _).le, sub_le_self _ (Int.fract_nonneg _)⟩
  have he : upper N (1 - Int.fract (-x)) = upper N x := by
    rw [sub_eq_neg_add, upper_periodic N _, Int.fract, neg_sub, sub_neg_eq_add,
      add_comm, ← mul_one (⌊-x⌋ : ℝ), (upper_periodic N).int_mul _ _]
  rw [he] at h
  rw [saw]
  linarith

/-- For every positive order the lower interpolant minorizes the
sawtooth on the whole real line, including the integers. -/
theorem lower_le_saw {N : ℕ} (hN : 0 < N) (x : ℝ) : lower N x ≤ saw x := by
  have h := line_le_upper hN (x := Int.fract (-x))
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [upper_fract] at h
  rw [lower, saw]
  linarith

end BerryEsseen.VanBeek
