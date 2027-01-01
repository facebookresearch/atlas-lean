/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannContractive
import MathlibExt.Analysis.PDE.NeumannInterpolation
import MathlibExt.Analysis.PDE.NashIteration

/-!
# Forced Neumann steps against a fixed test

Start at zero and assume that the L² norms of the forcing terms are uniformly bounded.
On a smooth bounded domain in dimension three, the pairing against a fixed L² test is
controlled by its L¹ norm for sufficiently small step sizes, uniformly up to a fixed time.
Test each step by the resolvent of the current test, then sum the resulting bounds using
the discrete Nash estimate. The step threshold can depend on the initial test.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {s : ℝ}

/-- One backward Euler step for the heat equation with Neumann condition, from `x`
to `y` with weak gradient `g`, step size `s`, and L² forcing `f`. -/
public structure IsStep (s : ℝ) (x f y : ScalarL2 U) (g : Grad U) : Prop where
  /-- The new value has the specified weak gradient. -/
  weak : HasGradient y g
  /-- The variational identity for all test pairs in the weak gradient graph. -/
  eqn : ∀ (v : ScalarL2 U) (d : Grad U), HasGradient v d →
    ⟪y, v⟫ + s * ⟪g, d⟫ = ⟪x, v⟫ + s * ⟪f, v⟫

/-- Every positive step with L² old value and L² forcing has a solution by
`exists_resolvent` applied to the old value plus the scaled forcing. -/
public theorem exists_step (hs : 0 < s) (x f : ScalarL2 U) :
    ∃ (y : ScalarL2 U) (g : Grad U), IsStep s x f y g := by
  obtain ⟨y, g, hw, h⟩ := exists_resolvent U hs (x + s • f)
  exact ⟨y, g, hw, fun v d hv => by rw [h v d hv, inner_add_left, real_inner_smul_left]⟩

private theorem sum_bound {R : ScalarL2 U → ScalarL2 U} {D : ScalarL2 U → Grad U}
    (hR : ∀ w, HasGradient (R w) (D w) ∧ ∀ v d, HasGradient v d →
      ⟪R w, v⟫ + s * ⟪D w, d⟫ = ⟪w, v⟫)
    {B : ℝ} (hs : 0 < s) {y f : ℕ → ScalarL2 U} (h0 : y 0 = 0) (m : ℕ)
    (hy : ∀ i < m, ‖f i‖ ≤ B ∧ ∃ g, IsStep s (y i) (f i) (y (i + 1)) g) (v : ScalarL2 U) :
    |⟪y m, v⟫| ≤ B * (s * ∑ j ∈ Finset.range m, ‖R^[j + 1] v‖) := by
  induction m generalizing v with
  | zero => simp [h0]
  | succ m ih =>
    obtain ⟨hb, g, h⟩ := hy m (by omega)
    have he := (hR v).2 _ _ h.weak
    rw [real_inner_comm, real_inner_comm g, real_inner_comm (y (m + 1)), h.eqn _ _ (hR v).1] at he
    rw [← he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs, Finset.sum_range_succ']
    have h₁ := ih (fun i hi => hy i (by omega)) (R v)
    have h₂ := (abs_real_inner_le_norm (f m) (R v)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h₁ ⊢
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs.le]

private theorem mass_eq_zero (hU : IsSmoothBoundedDomain U) (u : ScalarL2 U) (h : mass u = 0) :
    u = 0 := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall (fun x => abs_nonneg (u x)))
    ((Lp.memLp u).integrable (by norm_num)).abs).mp h
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [hz] with x hx
  exact abs_eq_zero.mp hx

private theorem scalar_sq (u : ScalarL2 U) : ‖u‖ ^ 2 = ∫ x in U, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pairing (a := u) (b := u) EventuallyEq.rfl EventuallyEq.rfl]
  simp only [sq]

variable {Ω : Set (E 3)}

/-- On a smooth bounded domain in dimension three, given a time horizon `T > 0`,
there is a uniform positive constant `K` such that for each L² test `v` and all
sufficiently small positive steps, every sequence of forced steps from zero up to
`T` pairs with `v` in absolute value to at most `K B` times the L¹ norm of `v`,
where `B ≥ 0` bounds the L² norms of the individual forces. -/
public theorem exists_pairing_bound (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ScalarL2 Ω, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Ioc (0 : ℝ) s₀,
      ∀ (m : ℕ), m * s ≤ T → ∀ B : ℝ, 0 ≤ B → ∀ y f : ℕ → ScalarL2 Ω, y 0 = 0 →
      (∀ i < m, ‖f i‖ ≤ B ∧ ∃ g, IsStep s (y i) (f i) (y (i + 1)) g) →
      |⟪y m, v⟫| ≤ K * B * mass v := by
  obtain ⟨C, r, hC, hr, hI⟩ := hΩ.exists_interpolation_bound
  obtain ⟨K, hK, h⟩ := NashIteration.exists_iterate_bound mass
    (fun x => integral_nonneg fun z => abs_nonneg (x z)) (mass_eq_zero hΩ) T hC hr
  refine ⟨4 * K * T ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro v
  obtain ⟨s₀, hs₀, h⟩ := h v
  refine ⟨s₀, hs₀, ?_⟩
  rintro s ⟨hs, hs'⟩ m hm B hB y f h0 hy
  choose R D hR using exists_resolvent Ω hs
  refine (sum_bound hR hs h0 m hy v).trans ?_
  have hN := h s hs hs' R
  have hb : s * ∑ j ∈ Finset.range m, ‖R^[j + 1] v‖ ≤ 4 * K * T ^ (1 / 4 : ℝ) * mass v := by
    refine (hN (fun w => ?_) m hm).2
    obtain ⟨hw, he⟩ := hR w
    refine ⟨mass_le hΩ hs hw he, ‖D w‖ ^ 2, sq_nonneg _, ?_, ?_⟩
    · have ht := he _ _ hw
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at ht
      have hd := sq_nonneg ‖w - R w‖
      rw [norm_sub_sq_real] at hd
      linarith only [hd, ht, mul_nonneg hs.le (sq_nonneg ‖D w‖)]
    · intro δ hδ hδ'
      have hweak := (hasGradient_iff (u := R w) (g := D w) (G := fun i => ⇑(D w i))
        EventuallyEq.rfl (fun _ => EventuallyEq.rfl)).mp hw
      rw [scalar_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp_rw [real_inner_self_eq_norm_sq, scalar_sq]
      exact hI δ ⟨hδ, hδ'⟩ _ _ (Lp.memLp _) (fun i => ⟨Lp.memLp _, hweak i⟩)
  exact (mul_le_mul_of_nonneg_left hb hB).trans_eq (by ring)

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
