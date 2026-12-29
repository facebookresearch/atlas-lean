/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the John property of basins of infinity

The equivalence is applied to three quadratic polynomials `z ^ 2 + c`:

* `c = 0`: the critical point is outside the Julia set, and the basin of infinity is a John domain;
* `c = -2`: the critical point is in the Julia set and is not recurrent, and the basin of infinity
  is a John domain;
* `c = 1 / 4`: the point `1 / 2` is a parabolic fixed point, and the basin of infinity is not a John
  domain.

A corollary states that a recurrent critical point in the Julia set prevents the John property.
-/

open Filter Topology
open MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted

namespace MathlibExtTest.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025

/-- The quadratic polynomial `z ^ 2 + c`. -/
private noncomputable def quad (c : ℂ) : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C c

private lemma quad_natDegree (c : ℂ) : (quad c).natDegree = 2 := by
  unfold quad; compute_degree!

private lemma quad_eval (c : ℂ) : (fun w => (quad c).eval w) = fun w => w ^ 2 + c := by
  funext w; simp [quad]

private lemma quad_critical {c z : ℂ} (h : (quad c).derivative.eval z = 0) : z = 0 := by
  simpa [quad] using h

private lemma john_iff (c : ℂ) : IsJohnDomainAtInfinity (basinOfInfinity (quad c)) ↔
    ¬ HasParabolicCycle (quad c) ∧ CriticalPointsInJuliaNonrecurrent (quad c) :=
  basinJohnIffSemiHyperbolic_holds (quad c) (quad_natDegree c).ge

/-! ### The polynomial `z ^ 2` -/

private lemma iter_zero (n : ℕ) : (fun w : ℂ => w ^ 2 + 0)^[n] = fun w => w ^ 2 ^ n := by
  induction n with
  | zero => funext w; simp
  | succ n ih =>
    rw [Function.iterate_succ', ih]
    funext w
    simp only [Function.comp, add_zero]
    rw [← pow_mul, ← pow_succ]

private lemma no_parabolic_zero : ¬ HasParabolicCycle (quad 0) := by
  rintro ⟨z, n, hn, hz, m, hm, hmul⟩
  rw [quad_eval, iter_zero] at hz hmul
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hz' : z ^ 2 ^ n = z := hz
  have hd : deriv (fun w : ℂ => w ^ 2 ^ n) z = (2 ^ n : ℕ) * z ^ (2 ^ n - 1) := by simp
  rw [hd] at hmul
  have h1 : z ^ (2 ^ n - 1) * z = z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact hz'
  by_cases h0 : z = 0
  · rw [h0, zero_pow (by omega), mul_zero, zero_pow hm.ne'] at hmul
    exact zero_ne_one hmul
  · have h2 : z ^ (2 ^ n - 1) = 1 := mul_right_cancel₀ h0 (by rw [h1, one_mul])
    rw [h2, mul_one] at hmul
    have h3 : (2 ^ n) ^ m = 1 := by exact_mod_cast hmul
    exact absurd h3 (Nat.one_lt_pow hm.ne' (by omega)).ne'

private lemma zero_notMem_julia : (0 : ℂ) ∉ juliaSet (quad 0) := by
  intro h
  obtain ⟨z, hz, hz1⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure h) 1 one_pos
  rw [dist_comm, dist_zero_right] at hz1
  have h1 : Tendsto (fun n => ‖(fun w => (quad 0).eval w)^[n] z‖) atTop atTop := hz
  obtain ⟨n, hn⟩ := (h1.eventually_gt_atTop 1).exists
  rw [quad_eval, iter_zero, norm_pow] at hn
  exact absurd hn (not_lt.2 (pow_le_one₀ (norm_nonneg z) hz1.le))

/-- The basin of infinity of `z ^ 2` is a John domain. -/
example : IsJohnDomainAtInfinity (basinOfInfinity (quad 0)) :=
  (john_iff 0).2 ⟨no_parabolic_zero, fun _ hc h =>
    absurd (quad_critical h ▸ hc) zero_notMem_julia⟩

/-! ### The polynomial `z ^ 2 - 2` -/

private lemma iter_joukowski (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (fun w : ℂ => w ^ 2 + -2)^[n] (w + w⁻¹) = w ^ 2 ^ n + (w ^ 2 ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : w ^ 2 ^ n ≠ 0 := pow_ne_zero _ hw
    have h1 : w ^ 2 ^ (n + 1) = (w ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
    rw [Function.iterate_succ_apply', ih, h1]
    field_simp; ring

private lemma exists_joukowski (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ z = w + w⁻¹ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (n := 2) (by norm_num)
  have h1 : (z + s) / 2 * ((z - s) / 2) = 1 := by linear_combination -hs / 4
  have h2 : (z + s) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨(z + s) / 2, h2, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]; ring

private lemma iter_diff (n : ℕ) : Differentiable ℂ (fun w : ℂ => w ^ 2 + -2)^[n] :=
  Differentiable.iterate (by fun_prop) n

private lemma pow_ne_one_of_norm {l : ℂ} {m : ℕ} (hm : 0 < m) (hl : 1 < ‖l‖) : l ^ m ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_pow, norm_one] at h1
  exact absurd h1 (one_lt_pow₀ hl hm.ne').ne'

private lemma no_parabolic_neg_two : ¬ HasParabolicCycle (quad (-2)) := by
  rintro ⟨z, n, hn, hz, m, hm, hmul⟩
  rw [quad_eval] at hz hmul
  refine pow_ne_one_of_norm hm ?_ hmul
  have hN : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  obtain ⟨w, hw, rfl⟩ := exists_joukowski z
  set N := 2 ^ n with hNdef
  have hwN : w ^ N ≠ 0 := pow_ne_zero _ hw
  rw [iter_joukowski n hw] at hz
  -- a periodic point comes from `w ^ N = w` or `w ^ N = w⁻¹`
  have hfac : (w ^ N - w) * (w ^ N * w - 1) = 0 := by
    field_simp at hz; linear_combination hz
  have hNpos : N - 1 + 1 = N := Nat.sub_add_cancel Nat.one_le_two_pow
  by_cases hw2 : w ^ 2 = 1
  · -- the fixed point `2`
    have hNe : w ^ N = 1 := by
      obtain ⟨k, hk⟩ : 2 ∣ N := dvd_pow_self 2 hn.ne'
      rw [hk, pow_mul, hw2, one_pow]
    have hw1 : w = 1 := by
      rw [hNe] at hfac
      have h1 : (w - 1) ^ 2 = 0 := by linear_combination -hfac
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    have h2 : HasDerivAt (fun w : ℂ => w ^ 2 + -2) 4 (1 + 1⁻¹) := by
      have := (hasDerivAt_pow 2 ((1 : ℂ) + 1⁻¹)).add_const (-2)
      convert this using 1; norm_num
    have hfix : (fun w : ℂ => w ^ 2 + -2) (1 + 1⁻¹) = 1 + 1⁻¹ := by norm_num
    have h3 := h2.iterate _ hfix n
    rw [hw1, h3.deriv, norm_pow]
    exact one_lt_pow₀ (by norm_num) hn.ne'
  · -- the chain rule for `J ∘ (· ^ N) = f ^ n ∘ J` with `J w = w + w⁻¹`
    have hJ : ∀ u : ℂ, u ≠ 0 → HasDerivAt (fun u : ℂ => u + u⁻¹) (1 + -(u ^ 2)⁻¹) u :=
      fun u hu => (hasDerivAt_id u).add (hasDerivAt_inv hu)
    set l := deriv (fun w : ℂ => w ^ 2 + -2)^[n] (w + w⁻¹) with hl
    have h1 : HasDerivAt (fun u : ℂ => (fun w : ℂ => w ^ 2 + -2)^[n] (u + u⁻¹))
        (l * (1 + -(w ^ 2)⁻¹)) w :=
      HasDerivAt.comp w (iter_diff n (w + w⁻¹)).hasDerivAt (hJ w hw)
    have h2 : HasDerivAt (fun u : ℂ => u ^ N + (u ^ N)⁻¹)
        ((1 + -((w ^ N) ^ 2)⁻¹) * (N * w ^ (N - 1))) w :=
      HasDerivAt.comp w (hJ (w ^ N) hwN) (hasDerivAt_pow N w)
    have h3 : (fun u : ℂ => (fun w : ℂ => w ^ 2 + -2)^[n] (u + u⁻¹)) =ᶠ[𝓝 w]
        fun u => u ^ N + (u ^ N)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu using iter_joukowski n hu
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h5 : w ^ (N - 1) * w = w ^ N := by rw [← pow_succ, hNpos]
    have hw2' : w ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hw2
    have hsq : w ^ 2 ≠ 0 := pow_ne_zero _ hw
    have hlN : l = N ∨ l = -N := by
      rcases mul_eq_zero.1 hfac with h | h
      · left
        have h6 : w ^ N = w := sub_eq_zero.1 h
        have h7 : w ^ (N - 1) = 1 := mul_right_cancel₀ hw (by rw [h5, h6, one_mul])
        rw [h6, h7, mul_one] at h4
        have h8 : (1 + -(w ^ 2)⁻¹ : ℂ) ≠ 0 := by
          intro h9; apply hw2'
          field_simp at h9; linear_combination h9
        exact mul_right_cancel₀ h8 (by rw [h4]; ring)
      · right
        have h6 : w ^ N = w⁻¹ := eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h)
        have h7 : w ^ (N - 1) = (w ^ 2)⁻¹ := by
          refine mul_right_cancel₀ hw ?_
          rw [h5, h6]; field_simp
        rw [h6, h7] at h4
        have h8 : l * (w ^ 2 - 1) = -N * (w ^ 2 - 1) := by
          field_simp at h4; linear_combination h4
        exact mul_right_cancel₀ hw2' h8
    have h6 : ‖l‖ = N := by
      rcases hlN with h | h <;> rw [h] <;> simp
    rw [h6, hNdef]; push_cast; exact hN

private lemma orbit_zero (n : ℕ) :
    (fun w : ℂ => w ^ 2 + -2)^[n + 1] 0 = -2 ∨ (fun w : ℂ => w ^ 2 + -2)^[n + 1] 0 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- The critical point `0` of `z ^ 2 - 2` lies in the Julia set. -/
private lemma zero_mem_julia : (0 : ℂ) ∈ juliaSet (quad (-2)) := by
  have hreal : ∀ n : ℕ, ∀ x : ℝ, 2 < x → ∃ y : ℝ, (fun w : ℂ => w ^ 2 + -2)^[n] x = y ∧
      2 + 4 ^ n * (x - 2) ≤ y := by
    intro n
    induction n with
    | zero => intro x _; exact ⟨x, rfl, by linarith⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := ih x hx
      refine ⟨y ^ 2 - 2, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy]; push_cast; ring
      · have h1 : 0 < 4 ^ n * (x - 2) := by
          have : 0 < x - 2 := by linarith
          positivity
        rw [pow_succ]; nlinarith
  rw [juliaSet, frontier_eq_closure_inter_closure]
  constructor
  · -- the points `i ε` escape
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · have h1 : Tendsto (fun n => ‖(fun w : ℂ => w ^ 2 + -2)^[n]
          (((ε / 2 : ℝ) : ℂ) * Complex.I)‖) atTop atTop := by
        rw [← tendsto_add_atTop_iff_nat 2]
        set x : ℝ := ((ε / 2) ^ 2 + 2) ^ 2 - 2 with hx
        have hx2 : 2 < x := by rw [hx]; nlinarith [pow_pos (half_pos hε) 2]
        have h2 : Tendsto (fun n : ℕ => 2 + 4 ^ n * (x - 2)) atTop atTop :=
          tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop_atTop_of_one_lt
            (by norm_num)).atTop_mul_const (by linarith))
        refine tendsto_atTop_mono (fun n => ?_) h2
        obtain ⟨y, hy, hxy⟩ := hreal n x hx2
        have h3 : (fun w : ℂ => w ^ 2 + -2)^[2] (((ε / 2 : ℝ) : ℂ) * Complex.I) = x := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, mul_pow,
            Complex.I_sq, hx]
          push_cast; ring
        rw [Function.iterate_add_apply, h3, hy, Complex.norm_real]
        exact hxy.trans (Real.le_norm_self y)
      change Tendsto (fun n => ‖(fun w => (quad (-2)).eval w)^[n] _‖) atTop atTop
      rw [quad_eval]; exact h1
    · rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
  · refine subset_closure fun h => ?_
    have h1 : Tendsto (fun n => ‖(fun w => (quad (-2)).eval w)^[n] 0‖) atTop atTop := h
    obtain ⟨N, hN⟩ := (h1.eventually_gt_atTop 2).exists_forall_of_atTop
    have h2 := hN (N + 1) (Nat.le_succ N)
    rw [quad_eval] at h2
    rcases orbit_zero N with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2

private lemma nonrecurrent_neg_two : CriticalPointsInJuliaNonrecurrent (quad (-2)) := by
  intro c _ hc h
  rw [quad_critical hc, quad_eval] at h
  have h1 : (Set.range fun n : ℕ => (fun w : ℂ => w ^ 2 + -2)^[n + 1] 0) ⊆ {-2, 2} := by
    rintro _ ⟨n, rfl⟩; exact orbit_zero n
  have h2 := closure_minimal h1 (Set.toFinite _).isClosed h
  simp at h2

/-- The basin of infinity of `z ^ 2 - 2`, whose critical point is in the Julia set, is a John
domain. -/
example : (0 : ℂ) ∈ juliaSet (quad (-2)) ∧
    IsJohnDomainAtInfinity (basinOfInfinity (quad (-2))) :=
  ⟨zero_mem_julia, (john_iff (-2)).2 ⟨no_parabolic_neg_two, nonrecurrent_neg_two⟩⟩

/-! ### The polynomial `z ^ 2 + 1 / 4` -/

private lemma parabolic_quarter : HasParabolicCycle (quad (1 / 4)) := by
  refine ⟨1 / 2, 1, one_pos, ?_, 1, one_pos, ?_⟩
  · rw [quad_eval]; norm_num
  · rw [quad_eval, Function.iterate_one, pow_one]
    have h : HasDerivAt (fun w : ℂ => w ^ 2 + 1 / 4) (2 * (1 / 2)) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℂ)).pow 2).add_const (1 / 4)
    rw [h.deriv]; norm_num

/-- The basin of infinity of `z ^ 2 + 1 / 4` is not a John domain. -/
example : ¬ IsJohnDomainAtInfinity (basinOfInfinity (quad (1 / 4))) := fun h =>
  ((john_iff (1 / 4)).1 h).1 parabolic_quarter

/-! ### Recurrent critical points -/

/-- If some critical point in the Julia set lies in the closure of its positive iterates (times
`n ≥ 1`), then the basin of infinity is not a John domain. -/
example (P : Polynomial ℂ) (hP : 2 ≤ P.natDegree) (c : ℂ) (hc : c ∈ juliaSet P)
    (hcrit : P.derivative.eval c = 0)
    (hrec : c ∈ closure (Set.range fun n : ℕ => (fun w => P.eval w)^[n + 1] c)) :
    ¬ IsJohnDomainAtInfinity (basinOfInfinity P) := fun h =>
  ((basinJohnIffSemiHyperbolic_holds P hP).1 h).2 c hc hcrit hrec

end MathlibExtTest.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025
