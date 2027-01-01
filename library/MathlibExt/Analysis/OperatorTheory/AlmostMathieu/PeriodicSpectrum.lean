/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.SchrodingerOperator
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Chambers

/-!
# The spectrum of a periodic Schrödinger operator

For a rational frequency the trace of the transfer matrix over a period has absolute value at most
`2` on the spectrum of the discrete Schrödinger operator.
-/

@[expose] public section

open Filter Topology Complex Set Polynomial

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The polynomials `dirPoly` with the index shifted by one, starting with zero. -/
noncomputable def dirPolyPred (v : ℝ → ℝ) (α x : ℝ) : ℕ → ℂ[X]
  | 0 => 0
  | n + 1 => dirPoly v α x n

private theorem dirPoly_succ (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) : dirPoly v α x (n + 1) =
    (X - C (v (x + (n + 1) * α) : ℂ)) * dirPoly v α x n - dirPolyPred v α x n := by
  cases n with
  | zero => simp [dirPoly, dirPolyPred]
  | succ n =>
    rw [dirPoly, dirPolyPred]
    congr 5
    push_cast
    ring_nf

private theorem dirPolyPred_add_two (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) : dirPolyPred v α x (n + 2) =
    (X - C (v (x + (n + 1) * α) : ℂ)) * dirPolyPred v α x (n + 1) - dirPolyPred v α x n := by
  change dirPoly v α x (n + 1) = _ * dirPoly v α x n - _
  exact dirPoly_succ v α x n

/- Recursion of the determinants at the left end of the interval. -/
private theorem dirPoly_left (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) : dirPoly v α x (n + 2) =
    (X - C (v (x + α) : ℂ)) * dirPoly v α (x + α) (n + 1) - dirPoly v α (x + 2 * α) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [dirPoly, Nat.cast_zero, zero_add]
    rw [show x + α + α = x + 2 * α by ring]
    ring
  | one =>
    simp only [dirPoly, Nat.cast_zero, zero_add, Nat.cast_one]
    rw [show x + α + α = x + 2 * α by ring, show x + α + 2 * α = x + (1 + 2) * α by ring,
      show x + 2 * α + α = x + (1 + 2) * α by ring]
    ring
  | more n ih1 ih2 =>
    rw [dirPoly, ih1, ih2]
    have e1 : dirPoly v α (x + α) (n + 2 + 1) =
        (X - C (v (x + (((n + 2 : ℕ) : ℝ) + 2) * α) : ℂ)) * dirPoly v α (x + α) (n + 2) -
          dirPoly v α (x + α) (n + 1) := by
      rw [dirPoly]
      congr 5
      push_cast
      ring_nf
    have e2 : dirPoly v α (x + 2 * α) (n + 2) =
        (X - C (v (x + (((n + 2 : ℕ) : ℝ) + 2) * α) : ℂ)) * dirPoly v α (x + 2 * α) (n + 1) -
          dirPoly v α (x + 2 * α) n := by
      rw [dirPoly]
      congr 5
      push_cast
      ring_nf
    rw [e1, e2]
    ring

section

variable {v : ℝ → ℝ} {B : ℝ}

private theorem abs_orbit_le (hB : ∀ x, |v x| ≤ B) (α x : ℝ) : ∀ n : ℤ, |v (x + n * α)| ≤ B :=
  fun _ ↦ hB _

private theorem aeval_X_sub_C_mul (A : L2Z →L[ℂ] L2Z) (c : ℂ) (P : ℂ[X]) (u : L2Z) :
    aeval A ((X - C c) * P) u = aeval A P (A u) - c • aeval A P u := by
  have h : (X - C c) * P = P * X - C c * P := by ring
  rw [h, map_sub, map_mul, map_mul, aeval_X, aeval_C, sub_apply, mul_apply_eq_comp,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]

/- Values to the right expressed by polynomials of the operator. -/
private theorem apply_right_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) (n : ℤ) (k : ℕ) : ∀ u : L2Z,
    u (n + k + 1) =
      aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (dirPoly v α (x + n * α) k) u (n + 1) -
      aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (dirPolyPred v α (x + (n + 1) * α) k) u n := by
  set A := schrOp fun j : ℤ ↦ v (x + j * α) with hA
  have hAu : ∀ (u : L2Z) (m : ℤ), A u m = u (m + 1) + u (m - 1) + (v (x + m * α) : ℂ) * u m :=
    fun u m ↦ schrOp_apply (abs_orbit_le hB α x) u m
  induction k using Nat.twoStepInduction with
  | zero => intro u; simp [dirPoly, dirPolyPred]
  | one =>
    intro u
    have h1 : dirPoly v α (x + n * α) 1 = (X - C (v (x + ((n + 1 : ℤ) : ℝ) * α) : ℂ)) * 1 := by
      rw [dirPoly, mul_one]
      congr 4
      push_cast
      ring_nf
    rw [h1, aeval_X_sub_C_mul]
    simp only [dirPolyPred, dirPoly, map_one, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hAu]
    rw [show n + ((1 : ℕ) : ℤ) + 1 = n + 1 + 1 by push_cast; ring, show n + 1 - 1 = n by ring]
    ring
  | more k ih1 ih2 =>
    intro u
    have h1 : dirPoly v α (x + n * α) (k + 2) =
        (X - C (v (x + ((n + k + 2 : ℤ) : ℝ) * α) : ℂ)) * dirPoly v α (x + n * α) (k + 1) -
          dirPoly v α (x + n * α) k := by
      rw [dirPoly]
      congr 5
      push_cast
      ring_nf
    have h2 : dirPolyPred v α (x + (n + 1) * α) (k + 2) =
        (X - C (v (x + ((n + k + 2 : ℤ) : ℝ) * α) : ℂ)) *
          dirPolyPred v α (x + (n + 1) * α) (k + 1) - dirPolyPred v α (x + (n + 1) * α) k := by
      rw [dirPolyPred_add_two]
      congr 5
      push_cast
      ring_nf
    rw [h1, h2, map_sub, map_sub, sub_apply, sub_apply, aeval_X_sub_C_mul, aeval_X_sub_C_mul]
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have i1 := ih1 u
    have i2 := ih2 u
    have i3 := ih2 (A u)
    rw [hAu] at i3
    have e1 : n + ((k + 1 : ℕ) : ℤ) + 1 = n + k + 2 := by push_cast; ring
    have e2 : n + ((k + 1 : ℕ) : ℤ) + 1 + 1 = n + ((k + 2 : ℕ) : ℤ) + 1 := by push_cast; ring
    have e3 : n + ((k + 1 : ℕ) : ℤ) + 1 - 1 = n + (k : ℤ) + 1 := by push_cast; ring
    rw [e2, e3, e1] at i3
    rw [e1] at i2
    linear_combination i3 - i1 - (v (x + ((n + k + 2 : ℤ) : ℝ) * α) : ℂ) * i2

/- Values to the left expressed by polynomials of the operator. -/
private theorem apply_left_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) (n : ℤ) (k : ℕ) : ∀ u : L2Z,
    u (n - k) =
      aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (dirPoly v α (x + (n - k) * α) k) u n -
      aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (dirPolyPred v α (x + (n - k) * α) k) u (n + 1) := by
  set A := schrOp fun j : ℤ ↦ v (x + j * α) with hA
  have hAu : ∀ (u : L2Z) (m : ℤ), A u m = u (m + 1) + u (m - 1) + (v (x + m * α) : ℂ) * u m :=
    fun u m ↦ schrOp_apply (abs_orbit_le hB α x) u m
  induction k using Nat.twoStepInduction with
  | zero => intro u; simp [dirPoly, dirPolyPred]
  | one =>
    intro u
    have h1 : dirPoly v α (x + (n - ((1 : ℕ) : ℝ)) * α) 1 = (X - C (v (x + n * α) : ℂ)) * 1 := by
      rw [dirPoly, mul_one]
      congr 4
      push_cast
      ring_nf
    rw [h1, aeval_X_sub_C_mul]
    simp only [dirPolyPred, dirPoly, map_one, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hAu, Nat.cast_one]
    ring
  | more k ih1 ih2 =>
    intro u
    set y : ℝ := x + (n - ((k + 2 : ℕ) : ℝ)) * α with hy
    have ey1 : x + (n - ((k + 1 : ℕ) : ℝ)) * α = y + α := by rw [hy]; push_cast; ring
    have ey2 : x + (n - (k : ℝ)) * α = y + 2 * α := by rw [hy]; push_cast; ring
    have hV : x + ((n - (k + 1 : ℕ) : ℤ) : ℝ) * α = y + α := by rw [hy]; push_cast; ring
    have h1 := dirPoly_left v α y k
    have h2 : dirPolyPred v α y (k + 2) =
        (X - C (v (y + α) : ℂ)) * dirPolyPred v α (y + α) (k + 1) -
          dirPolyPred v α (y + 2 * α) k := by
      cases k with
      | zero => simp [dirPolyPred, dirPoly]
      | succ k => exact dirPoly_left v α y k
    rw [h1, h2, map_sub, map_sub, sub_apply, sub_apply, aeval_X_sub_C_mul, aeval_X_sub_C_mul]
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have i1 := ih1 u
    have i2 := ih2 u
    have i3 := ih2 (A u)
    rw [hAu, hV] at i3
    rw [ey1] at i2 i3
    rw [ey2] at i1
    have e1 : n - ((k + 1 : ℕ) : ℤ) + 1 = n - (k : ℤ) := by push_cast; ring
    have e2 : n - ((k + 1 : ℕ) : ℤ) - 1 = n - ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2] at i3
    linear_combination i3 - i1 - (v (y + α) : ℂ) * i2

private theorem periodic_int (hp : Function.Periodic v 1) (y : ℝ) (p : ℤ) : v (y + p) = v y := by
  have h := hp.int_mul p y
  simpa using h

private theorem dirPoly_add_int (hp : Function.Periodic v 1) (α y : ℝ) (p : ℤ) :
    ∀ k, dirPoly v α (y + p) k = dirPoly v α y k
  | 0 => rfl
  | 1 => by
    rw [dirPoly, dirPoly, show y + p + α = y + α + p by ring, periodic_int hp]
  | k + 2 => by
    rw [dirPoly, dirPoly, dirPoly_add_int hp α y p (k + 1), dirPoly_add_int hp α y p k,
      show y + p + (k + 2) * α = y + (k + 2) * α + p by ring, periodic_int hp]

/-- The trace of the transfer matrix over `n + 2` steps, as a monic polynomial of degree `n + 2` in
the energy. -/
noncomputable def tracePoly (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) : ℂ[X] :=
  dirPoly v α x (n + 2) - dirPoly v α (x + α) n

/-- The value of `tracePoly v α x n` at `z` is the trace of the transfer matrix over `n + 2` steps
at the energy `z`. -/
theorem eval_tracePoly (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) (z : ℂ) :
    (tracePoly v α x n).eval z = (transA v α x z (n + 2)).trace := by
  rw [tracePoly, eval_sub, eval_dirPoly, eval_dirPoly, trace_transA]

/-- The polynomial `tracePoly v α x n` is monic of degree `n + 2`. -/
theorem tracePoly_monic (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) :
    (tracePoly v α x n).Monic ∧ (tracePoly v α x n).natDegree = n + 2 := by
  obtain ⟨h1, h2⟩ := dirPoly_monic v α x (n + 2)
  obtain ⟨-, h4⟩ := dirPoly_monic v α (x + α) n
  have h7 : (dirPoly v α (x + α) n).degree < (dirPoly v α x (n + 2)).degree := by
    apply degree_lt_degree
    rw [h4, h2]; omega
  exact ⟨h1.sub_of_left h7, by
    rw [tracePoly, natDegree_sub_eq_left_of_natDegree_lt (by rw [h4, h2]; omega), h2]⟩

private theorem tracePoly_add_int_mul (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {n : ℕ}
    (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) (m : ℤ) :
    tracePoly v α (x + m * α) n = tracePoly v α x n := by
  have h1 : ∀ y, tracePoly v α (y + α) n = tracePoly v α y n := by
    intro y
    refine Polynomial.funext fun z ↦ ?_
    rw [eval_tracePoly, eval_tracePoly, trace_transA_add hp hα]
  have h2 : Function.Periodic (fun y ↦ tracePoly v α y n) α := h1
  exact h2.int_mul m x

/- For a rational frequency, the trace polynomial applied to the operator is the sum of the two
translations by a period. -/
private theorem aeval_tracePoly_apply (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1) {α : ℝ}
    {p : ℤ} {n : ℕ} (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) (u : L2Z) (m : ℤ) :
    aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (tracePoly v α x n) u m =
      u (m + (n + 2 : ℕ)) + u (m - (n + 2 : ℕ)) := by
  rw [← tracePoly_add_int_mul hp hα x m, tracePoly, map_sub, sub_apply, lp.coeFn_sub, Pi.sub_apply]
  have h1 := apply_right_eq hB α x m (n + 1) u
  have h2 := apply_left_eq hB α x m (n + 2) u
  have e1 : m + ((n + 1 : ℕ) : ℤ) + 1 = m + ((n + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : x + (m - ((n + 2 : ℕ) : ℝ)) * α = x + m * α + ((-p : ℤ) : ℝ) := by
    push_cast at hα ⊢
    rw [← hα]; ring
  have e3 : x + m * α + α = x + (m + 1) * α := by ring
  rw [e1] at h1
  rw [e2, dirPoly_add_int hp] at h2
  have h3 : dirPolyPred v α (x + m * α + ((-p : ℤ) : ℝ)) (n + 2) =
      dirPoly v α (x + m * α) (n + 1) := dirPoly_add_int hp α _ _ _
  rw [h3] at h2
  have h4 : dirPolyPred v α (x + (m + 1) * α) (n + 1) = dirPoly v α (x + (m + 1) * α) n := rfl
  rw [h4] at h1
  rw [e3]
  linear_combination -h1 - h2

private theorem norm_aeval_tracePoly_le (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1) {α : ℝ}
    {p : ℤ} {n : ℕ} (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) :
    ‖aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (tracePoly v α x n)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  set w := aeval (schrOp fun j : ℤ ↦ v (x + j * α)) (tracePoly v α x n) u with hw
  have h1 := (Equiv.addRight ((n + 2 : ℕ) : ℤ)).hasSum_iff.mpr (hasSum_norm_sq u)
  have h2 := (Equiv.subRight ((n + 2 : ℕ) : ℤ)).hasSum_iff.mpr (hasSum_norm_sq u)
  have h3 : ‖w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    refine hasSum_le (fun m ↦ ?_) (hasSum_norm_sq w) ((h1.mul_left 2).add (h2.mul_left 2))
    simp only [Function.comp_apply, Equiv.coe_addRight, Equiv.subRight_apply]
    rw [hw, aeval_tracePoly_apply hB hp hα]
    have h4 := norm_add_le (u (m + ((n + 2 : ℕ) : ℤ))) (u (m - ((n + 2 : ℕ) : ℤ)))
    calc ‖u (m + ((n + 2 : ℕ) : ℤ)) + u (m - ((n + 2 : ℕ) : ℤ))‖ ^ 2
        ≤ (‖u (m + ((n + 2 : ℕ) : ℤ))‖ + ‖u (m - ((n + 2 : ℕ) : ℤ))‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖u (m + ((n + 2 : ℕ) : ℤ))‖ - ‖u (m - ((n + 2 : ℕ) : ℤ))‖)]
  have h5 : ‖w‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by nlinarith
  exact le_of_sq_le_sq h5 (by positivity)

/-- Let `v` be bounded and `1`-periodic and let `(n + 2) α` be an integer. At every point of the
spectrum of the discrete Schrödinger operator with potential `j ↦ v (x + j α)` the trace of its
transfer matrix over `n + 2` steps has absolute value at most `2`. -/
theorem norm_trace_le_two_of_mem_spectrum (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1)
    {α : ℝ} {p : ℤ} {n : ℕ} (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (schrOp fun j : ℤ ↦ v (x + j * α))) :
    ‖(transA v α x z (n + 2)).trace‖ ≤ 2 := by
  have h1 := spectrum.subset_polynomial_aeval (schrOp fun j : ℤ ↦ v (x + j * α))
    (tracePoly v α x n) ⟨z, hz, rfl⟩
  have : Nontrivial L2Z := by
    refine ⟨⟨lp.single 2 0 1, 0, fun h ↦ ?_⟩⟩
    have h3 := congrArg (fun f : L2Z ↦ f 0) h
    simp at h3
  have h2 := (spectrum.norm_le_norm_of_mem h1).trans (norm_aeval_tracePoly_le hB hp hα x)
  beta_reduce at h2
  rwa [eval_tracePoly] at h2

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
