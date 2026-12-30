/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Dynamics.HenonWanderingDomain.Contraction
import Mathlib.Tactic.LinearCombination

/-!
# Boundary value problems on a half line

Bounded solutions of the almost linear second order recurrence
`μ u (n + 1) + E (u (n + 1)) = A u (n + 2) + B u n + β n` with given `u 0`, for a fixed large
multiplier `μ` and a perturbation `E` which is small together with its first two derivatives:
existence, monotonicity in the forcing `β` and exponential decay of influence.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- The Jacobian `1 / 10 ^ 12` of the Hénon maps constructed in this development. -/
def jac : ℝ := 1 / 10 ^ 12

/-- The multiplier `10 + 1 / 10 ^ 13 + 1 / 10 ^ 19` of the affine branches of this development. -/
def mult : ℝ := 10 + 1 / 10 ^ 13 + 1 / 10 ^ 19

/-- The size `1 / 10 ^ 30` of the perturbations of the affine branches. -/
def tiny : ℝ := 1 / 10 ^ 30

/-- The Jacobian `jac` is positive. -/
theorem jac_pos : 0 < jac := by norm_num [jac]

/-- The Jacobian `jac` is at most `1 / 10 ^ 12`. -/
theorem jac_le : jac ≤ 1 / 10 ^ 12 := le_rfl

/-- The size `tiny` of the perturbations is positive. -/
theorem tiny_pos : 0 < tiny := by norm_num [tiny]

/-- The size `tiny` of the perturbations is at most `1 / 10 ^ 30`. -/
theorem tiny_le : tiny ≤ 1 / 10 ^ 30 := le_rfl

/-- The multiplier `mult` is at least `10`. -/
theorem ten_le_mult : 10 ≤ mult := by norm_num [mult]

/-- The multiplier `mult` is at most `11`. -/
theorem mult_le : mult ≤ 11 := by norm_num [mult]

/-- The multiplier `mult` is positive. -/
theorem mult_pos : 0 < mult := by linarith [ten_le_mult]

/-- `E` is a perturbation with derivative `E'`: the absolute values of `E` and `E'` and the
Lipschitz constant of `E'` are at most `tiny`. -/
structure IsPerturbation (E E' : ℝ → ℝ) : Prop where
  /-- `E'` is the derivative of `E`. -/
  hasDerivAt : ∀ z, HasDerivAt E (E' z) z
  /-- `|E z|` is at most `tiny`. -/
  bound : ∀ z, |E z| ≤ tiny
  /-- `|E' z|` is at most `tiny`. -/
  abs_deriv_le : ∀ z, |E' z| ≤ tiny
  /-- `E'` is Lipschitz with constant `tiny`. -/
  deriv_lipschitz : ∀ z w, |E' z - E' w| ≤ tiny * |z - w|

/-- `u` is a solution, bounded by `10`, of the half line problem with coefficients `A`, `B`,
perturbation `E`, boundary value `x` and forcing `β`. -/
structure IsHalfSolution (A B : ℝ) (E : ℝ → ℝ) (x : ℝ) (β u : ℕ → ℝ) : Prop where
  /-- The boundary value is `x`. -/
  zero : u 0 = x
  /-- The solution is bounded by `10`. -/
  bound : ∀ n, |u n| ≤ 10
  /-- The recurrence at the site `n + 1`. -/
  eq : ∀ n, mult * u (n + 1) + E (u (n + 1)) = A * u (n + 2) + B * u n + β n

/-- Conditions on the coefficients `A`, `B` of a half line problem: they are positive, their sum is
at most `1 + jac` and their product is `jac`. The problems to the right of a site have `A = 1` and
`B = jac`, those to the left `A = jac` and `B = 1`. -/
structure IsCoeff (A B : ℝ) : Prop where
  /-- `A` is positive. -/
  A_pos : 0 < A
  /-- `B` is positive. -/
  B_pos : 0 < B
  /-- The sum of the coefficients is at most `1 + jac`. -/
  add_le : A + B ≤ 1 + jac
  /-- The product of the coefficients is `jac`. -/
  mul_eq : A * B = jac

/-- The coefficients `1`, `jac` satisfy `IsCoeff`. -/
theorem isCoeff_right : IsCoeff 1 jac := by
  constructor <;> norm_num [jac]

/-- The coefficients `jac`, `1` satisfy `IsCoeff`. -/
theorem isCoeff_left : IsCoeff jac 1 := by
  constructor <;> norm_num [jac]

namespace IsPerturbation

variable {E E' : ℝ → ℝ}

/-- The mean value theorem for a perturbation `E` with derivative `E'`: for all real `u`, `v` there
is a point `c` between `u` and `v`, endpoints included, with `E v - E u = E' c * (v - u)`. -/
theorem exists_deriv_eq (h : IsPerturbation E E') (u v : ℝ) :
    ∃ c, min u v ≤ c ∧ c ≤ max u v ∧ E v - E u = E' c * (v - u) := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope E E' huv
      (fun z _ => (h.hasDerivAt z).continuousAt.continuousWithinAt) (fun z _ => h.hasDerivAt z)
    refine ⟨c, (min_le_left _ _).trans hc.1.le, hc.2.le.trans (le_max_right _ _), ?_⟩
    rw [hc', div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
  · exact ⟨u, min_le_left _ _, le_max_left _ _, by simp⟩
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope E E' huv
      (fun z _ => (h.hasDerivAt z).continuousAt.continuousWithinAt) (fun z _ => h.hasDerivAt z)
    refine ⟨c, (min_le_right _ _).trans hc.1.le, hc.2.le.trans (le_max_left _ _), ?_⟩
    have h1 : E u - E v = E' c * (u - v) := by
      rw [hc', div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
    linarith

/-- A perturbation is Lipschitz with constant `tiny`. -/
theorem abs_sub_le (h : IsPerturbation E E') (u v : ℝ) : |E v - E u| ≤ tiny * |v - u| := by
  obtain ⟨c, -, -, hc⟩ := h.exists_deriv_eq u v
  rw [hc, abs_mul]
  gcongr
  exact h.abs_deriv_le c

end IsPerturbation

/-- Existence for the half line problem: if `A`, `B` satisfy `IsCoeff`, `E` is a perturbation with
derivative `E'`, `|x| ≤ 10` and `|β n| ≤ 50` for all `n`, there is a solution `u` with boundary
value `x` and forcing `β` which is bounded by `10`. -/
theorem exists_isHalfSolution {A B : ℝ} (hAB : IsCoeff A B) {E E' : ℝ → ℝ}
    (hE : IsPerturbation E E') {x : ℝ} (hx : |x| ≤ 10) {β : ℕ → ℝ} (hβ : ∀ n, |β n| ≤ 50) :
    ∃ u, IsHalfSolution A B E x β u := by
  have hA := hAB.A_pos
  have hB := hAB.B_pos
  have hs := hAB.add_le
  have hmu := ten_le_mult
  have hmu0 := mult_pos
  let G : ℤ → ℝ → ℝ → ℝ → ℝ := fun n a b c =>
    if n ≤ 0 then x else (A * c + B * a + β (n - 1).toNat - E b) / mult
  have hG : IsNeighborContraction (Set.Icc (-10 : ℝ) 10) 20 (1 / 8) G := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · intro n a ha b hb c hc
      rw [Set.mem_Icc, ← abs_le] at ha hb hc ⊢
      by_cases hn : n ≤ 0
      · simpa [G, hn] using hx
      · simp only [G, hn, ite_false]
        rw [abs_div, abs_of_pos hmu0, div_le_iff₀ hmu0]
        have h1 : |A * c| ≤ A * 10 := by rw [abs_mul, abs_of_pos hA]; gcongr
        have h2 : |B * a| ≤ B * 10 := by rw [abs_mul, abs_of_pos hB]; gcongr
        have h3 := hβ (n - 1).toNat
        have h4 := hE.bound b
        have h5 := abs_sub (A * c + B * a + β (n - 1).toNat) (E b)
        have h6 := abs_add_three (A * c) (B * a) (β (n - 1).toNat)
        have h7 : jac ≤ 1 := by norm_num [jac]
        have h8 : tiny ≤ 1 := by norm_num [tiny]
        linarith
    · intro n a ha b hb c hc a' ha' b' hb' c' hc'
      by_cases hn : n ≤ 0
      · simp only [G, hn, ite_true, dist_self]
        positivity
      · simp only [G, hn, ite_false, Real.dist_eq]
        rw [← sub_div, abs_div, abs_of_pos hmu0, div_le_iff₀ hmu0]
        set M := max |a - a'| (max |b - b'| |c - c'|) with hM
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
        have h1 : |A * (c - c')| ≤ A * M := by
          rw [abs_mul, abs_of_pos hA]
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)
        have h2 : |B * (a - a')| ≤ B * M := by
          rw [abs_mul, abs_of_pos hB]
          gcongr
          exact le_max_left _ _
        have h3 : |E b - E b'| ≤ tiny * M := by
          refine (hE.abs_sub_le b' b).trans ?_
          have := tiny_pos.le
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
        have e1 : A * c + B * a + β (n - 1).toNat - E b -
            (A * c' + B * a' + β (n - 1).toNat - E b') =
            A * (c - c') + B * (a - a') - (E b - E b') := by ring
        rw [e1]
        have h5 := abs_sub (A * (c - c') + B * (a - a')) (E b - E b')
        have h6 := abs_add_le (A * (c - c')) (B * (a - a'))
        have h7 : jac + tiny ≤ 1 / 100 := by norm_num [jac, tiny]
        have h8 : (A + B) * M ≤ (1 + jac) * M := by gcongr
        have h9 : (jac + tiny) * M ≤ 1 / 100 * M := by gcongr
        have h10 : 10 * M ≤ mult * M := by gcongr
        linarith
  obtain ⟨y, hy, hy'⟩ := hG.exists_solution isClosed_Icc ⟨0, by norm_num⟩ (by norm_num)
    (by norm_num)
  refine ⟨fun n => y n, ?_, fun n => abs_le.mpr (hy n), fun n => ?_⟩
  · have := hy' 0
    simpa [G] using this
  · have h1 := hy' (n + 1 : ℕ)
    have h2 : ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 := by omega
    simp only [G, h2, ite_false] at h1
    rw [eq_div_iff hmu0.ne'] at h1
    have h3 : (((n + 1 : ℕ) : ℤ) - 1) = n := by push_cast; ring
    have h4 : (((n + 1 : ℕ) : ℤ) + 1) = (n + 2 : ℕ) := by push_cast; ring
    rw [h3, h4, Int.toNat_natCast] at h1
    linarith

/-- If `0 ≤ r < 1` and `a ≤ b + C * r ^ j` for every natural number `j`, then `a ≤ b`. -/
theorem le_of_forall_le_add_geom {a b C r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ j : ℕ, a ≤ b + C * r ^ j) : a ≤ b := by
  have h1 : Tendsto (fun j : ℕ => b + C * r ^ j) atTop (𝓝 (b + C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C).const_add b
  simpa using ge_of_tendsto' h1 h

namespace IsHalfSolution

variable {A B : ℝ} {E E' : ℝ → ℝ} {x y : ℝ} {β γ u v : ℕ → ℝ}

/-- The recurrence for the difference of two solutions `u`, `v` of half line problems with the same
coefficients and the same perturbation `E`, with derivative `E'`, and with forcings `β`, `γ`: at
every site it is linear, with coefficients `A`, `B`, forcing `γ - β` and multiplier `mult + E' c`
for a point `c` between `u (n + 1)` and `v (n + 1)`, endpoints included. -/
theorem sub_eq (hE : IsPerturbation E E') (hu : IsHalfSolution A B E x β u)
    (hv : IsHalfSolution A B E y γ v) (n : ℕ) :
    ∃ c, min (u (n + 1)) (v (n + 1)) ≤ c ∧ c ≤ max (u (n + 1)) (v (n + 1)) ∧
      (mult + E' c) * (v (n + 1) - u (n + 1)) =
        A * (v (n + 2) - u (n + 2)) + B * (v n - u n) + (γ n - β n) := by
  obtain ⟨c, h1, h2, hc⟩ := hE.exists_deriv_eq (u (n + 1)) (v (n + 1))
  refine ⟨c, h1, h2, ?_⟩
  have h3 := hu.eq n
  have h4 := hv.eq n
  linear_combination h4 - h3 - hc

private theorem step (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y γ v) (n : ℕ) :
    9 * |v (n + 1) - u (n + 1)| ≤
      A * |v (n + 2) - u (n + 2)| + B * |v n - u n| + |γ n - β n| := by
  obtain ⟨c, -, -, hc⟩ := sub_eq hE hu hv n
  have h1 : 9 ≤ mult + E' c := by
    have := (abs_le.mp (hE.abs_deriv_le c)).1
    linarith [ten_le_mult, tiny_le]
  calc 9 * |v (n + 1) - u (n + 1)| ≤ |mult + E' c| * |v (n + 1) - u (n + 1)| := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ mult + E' c)]
        gcongr
    _ = |A * (v (n + 2) - u (n + 2)) + B * (v n - u n) + (γ n - β n)| := by
        rw [← abs_mul, hc]
    _ ≤ _ := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hAB.A_pos, abs_of_pos hAB.B_pos]

/-- Two solutions of half line problems with the same coefficients and the same perturbation differ
by at most `20` at every site. -/
theorem abs_sub_le (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y γ v) (n : ℕ) :
    |v n - u n| ≤ 20 := by
  have h1 := abs_le.mp (hu.bound n)
  have h2 := abs_le.mp (hv.bound n)
  rw [abs_le]
  constructor <;> linarith

/-- Comparison principle: if `A`, `B` satisfy `IsCoeff` and `E` is a perturbation with derivative
`E'`, two solutions of half line problems with coefficients `A`, `B` and perturbation `E`, whose
boundary values and forcings are ordered, are ordered at every site. -/
theorem le_of_le (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y γ v) (hxy : x ≤ y)
    (hβ : ∀ n, β n ≤ γ n) (n : ℕ) : u n ≤ v n := by
  have key : ∀ j : ℕ, ∀ n, u n - v n ≤ 20 * (1 / 4 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      intro n
      have := (abs_le.mp (abs_sub_le hu hv n)).1
      simp only [pow_zero, mul_one]
      linarith
    | succ j ih =>
      intro n
      have hpos : (0 : ℝ) ≤ 20 * (1 / 4 : ℝ) ^ (j + 1) := by positivity
      rcases n with _ | n
      · rw [hu.zero, hv.zero]
        linarith
      · rcases le_total (u (n + 1)) (v (n + 1)) with h | h
        · linarith
        · obtain ⟨c, -, -, hc⟩ := sub_eq hE hu hv n
          have h1 : 9 ≤ mult + E' c := by
            have := (abs_le.mp (hE.abs_deriv_le c)).1
            linarith [ten_le_mult, tiny_le]
          have h2 : 9 * (u (n + 1) - v (n + 1)) ≤ (mult + E' c) * (u (n + 1) - v (n + 1)) := by
            have : 0 ≤ u (n + 1) - v (n + 1) := by linarith
            gcongr
          have h3 : A * (u (n + 2) - v (n + 2)) ≤ A * (20 * (1 / 4 : ℝ) ^ j) := by
            have := hAB.A_pos
            gcongr
            exact ih _
          have h4 : B * (u n - v n) ≤ B * (20 * (1 / 4 : ℝ) ^ j) := by
            have := hAB.B_pos
            gcongr
            exact ih _
          have h5 : (A + B) * (20 * (1 / 4 : ℝ) ^ j) ≤ 2 * (20 * (1 / 4 : ℝ) ^ j) := by
            gcongr
            linarith [hAB.add_le, jac_le]
          have h6 : (20 * (1 / 4 : ℝ) ^ (j + 1)) = (20 * (1 / 4 : ℝ) ^ j) / 4 := by ring
          have h7 := hβ n
          have h8 : (0 : ℝ) ≤ 20 * (1 / 4 : ℝ) ^ j := by positivity
          rw [h6]
          linarith
  have h1 : u n - v n ≤ 0 := by
    refine le_of_forall_le_add_geom (C := 20) (r := 1 / 4) (by norm_num) (by norm_num) fun j => ?_
    simpa using key j n
  linarith

/-- Exponential decay of influence from both sides. Let `A`, `B` satisfy `IsCoeff` and let `E` be a
perturbation with derivative `E'`. If the forcings of two half line problems with coefficients `A`,
`B` and perturbation `E` agree at the first `N` sites, their solutions differ by at most
`20 * (1 / 8) ^ j` at every site `n` with `j ≤ n` and `n + j ≤ N + 1`. -/
theorem abs_sub_le_decay (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y γ v) {N : ℕ}
    (hβ : ∀ n < N, β n = γ n) (j : ℕ) :
    ∀ n, j ≤ n → n + j ≤ N + 1 → |v n - u n| ≤ 20 * (1 / 8 : ℝ) ^ j := by
  induction j with
  | zero => exact fun n _ _ => by simpa using abs_sub_le hu hv n
  | succ j ih =>
    intro n hn hN
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := step hAB hE hu hv n
    rw [hβ n (by omega), sub_self, abs_zero, add_zero] at h1
    have h2 := ih (n + 2) (by omega) (by omega)
    have h3 := ih n (by omega) (by omega)
    have h4 : A * |v (n + 2) - u (n + 2)| + B * |v n - u n| ≤
        (A + B) * (20 * (1 / 8 : ℝ) ^ j) := by
      have := hAB.A_pos
      have := hAB.B_pos
      rw [add_mul]
      gcongr
    have h5 : (A + B) * (20 * (1 / 8 : ℝ) ^ j) ≤ (9 / 8) * (20 * (1 / 8 : ℝ) ^ j) := by
      gcongr
      linarith [hAB.add_le, jac_le]
    have h6 : (20 * (1 / 8 : ℝ) ^ (j + 1)) = (20 * (1 / 8 : ℝ) ^ j) / 8 := by ring
    rw [h6]
    linarith

/-- Exponential decay of influence from the right. Let `A`, `B` satisfy `IsCoeff` and let `E` be a
perturbation with derivative `E'`. If two half line problems with coefficients `A`, `B` and
perturbation `E` have the same boundary value and their forcings agree at the first `N` sites, their
solutions differ by at most `20 * (1 / 8) ^ j` at every site `n` with `n + j ≤ N + 1`. -/
theorem abs_sub_le_decay_right (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E x γ v) {N : ℕ}
    (hβ : ∀ n < N, β n = γ n) (j : ℕ) :
    ∀ n, n + j ≤ N + 1 → |v n - u n| ≤ 20 * (1 / 8 : ℝ) ^ j := by
  induction j with
  | zero => exact fun n _ => by simpa using abs_sub_le hu hv n
  | succ j ih =>
    intro n hN
    rcases n with _ | n
    · rw [hu.zero, hv.zero, sub_self, abs_zero]
      positivity
    have h1 := step hAB hE hu hv n
    rw [hβ n (by omega), sub_self, abs_zero, add_zero] at h1
    have h2 := ih (n + 2) (by omega)
    have h3 := ih n (by omega)
    have h4 : A * |v (n + 2) - u (n + 2)| + B * |v n - u n| ≤
        (A + B) * (20 * (1 / 8 : ℝ) ^ j) := by
      have := hAB.A_pos
      have := hAB.B_pos
      rw [add_mul]
      gcongr
    have h5 : (A + B) * (20 * (1 / 8 : ℝ) ^ j) ≤ (9 / 8) * (20 * (1 / 8 : ℝ) ^ j) := by
      gcongr
      linarith [hAB.add_le, jac_le]
    have h6 : (20 * (1 / 8 : ℝ) ^ (j + 1)) = (20 * (1 / 8 : ℝ) ^ j) / 8 := by ring
    rw [h6]
    linarith

/-- If `A`, `B` satisfy `IsCoeff` and `E` is a perturbation with derivative `E'`, two solutions of
half line problems with coefficients `A`, `B`, perturbation `E` and the same forcing differ at every
site by at most the distance of their boundary values. -/
theorem abs_sub_le_of_boundary (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y β v) (n : ℕ) :
    |v n - u n| ≤ |y - x| := by
  have key : ∀ j : ℕ, ∀ n, |v n - u n| ≤ |y - x| + 20 * (1 / 4 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      intro n
      have := abs_sub_le hu hv n
      have := abs_nonneg (y - x)
      simp only [pow_zero, mul_one]
      linarith
    | succ j ih =>
      intro n
      rcases n with _ | n
      · rw [hu.zero, hv.zero]
        have : (0 : ℝ) ≤ 20 * (1 / 4 : ℝ) ^ (j + 1) := by positivity
        linarith
      have h1 := step hAB hE hu hv n
      rw [sub_self, abs_zero, add_zero] at h1
      have h2 := ih (n + 2)
      have h3 := ih n
      have h4 : A * |v (n + 2) - u (n + 2)| + B * |v n - u n| ≤
          (A + B) * (|y - x| + 20 * (1 / 4 : ℝ) ^ j) := by
        have := hAB.A_pos
        have := hAB.B_pos
        rw [add_mul]
        gcongr
      have h5 : (A + B) * (|y - x| + 20 * (1 / 4 : ℝ) ^ j) ≤
          2 * (|y - x| + 20 * (1 / 4 : ℝ) ^ j) := by
        gcongr
        linarith [hAB.add_le, jac_le]
      have h6 : (20 * (1 / 4 : ℝ) ^ (j + 1)) = (20 * (1 / 4 : ℝ) ^ j) / 4 := by ring
      have h7 := abs_nonneg (y - x)
      have h8 : (0 : ℝ) ≤ 20 * (1 / 4 : ℝ) ^ j := by positivity
      rw [h6]
      linarith
  exact le_of_forall_le_add_geom (by norm_num) (by norm_num) fun j => key j n

end IsHalfSolution

end MathlibExt.Dynamics.HenonWanderingDomain
