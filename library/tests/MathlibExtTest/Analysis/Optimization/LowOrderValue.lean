/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.LowOrderValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FinCases

/-! # Tests for low order value optimization

Concrete families of real functions on `ℝ` with distinct values: the lower and upper envelopes
and their active indices (with a tie), critical points of both forms with and without an active
function of zero derivative, Clarke generalized directional derivatives of a linear function,
its generalized gradient, the Clarke stationary point `0` of `y ↦ -|y|` (where the one-sided
derivative from `0` itself is negative), and two-step ascents together with three sequences that
fail exactly one of the two steps, one of them while the upper envelope still increases.
-/

@[expose] public section

open MathlibExt.Analysis.Optimization.LowOrderValue Filter Topology

namespace MathlibExtTest.Analysis.Optimization.LowOrderValue

/-- Three functions `x`, `2 - x` and `x² + 1`. -/
def F : Fin 3 → ℝ → ℝ := ![fun x => x, fun x => 2 - x, fun x => x ^ 2 + 1]

-- At `x = 3` the values are `3, -1, 10`: the upper envelope is `10`.
theorem lovoMax_F_three : lovoMax F 3 = 10 := by
  unfold lovoMax
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · fin_cases i <;> norm_num [F]
  · exact le_trans (by norm_num [F]) (Finset.le_sup' (fun i => F i 3) (Finset.mem_univ 2))

-- At `x = 3` the lower envelope is `-1`.
theorem lovoMin_F_three : lovoMin F 3 = -1 := by
  unfold lovoMin
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
  · exact le_trans (Finset.inf'_le (fun i => F i 3) (Finset.mem_univ 1)) (by norm_num [F])
  · fin_cases i <;> norm_num [F]

-- At `x = 1` the values are `1, 1, 2`: the lower envelope is `1`, attained twice.
theorem lovoMin_F_one : lovoMin F 1 = 1 := by
  unfold lovoMin
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
  · exact le_trans (Finset.inf'_le (fun i => F i 1) (Finset.mem_univ 0)) (by norm_num [F])
  · fin_cases i <;> norm_num [F]

example : lovoMax F 3 = 10 := lovoMax_F_three
example : lovoMin F 3 = -1 := lovoMin_F_three
example : (2 : Fin 3) ∈ activeMax F 3 := by
  change F 2 3 = lovoMax F 3
  rw [lovoMax_F_three]; norm_num [F]
example : (0 : Fin 3) ∉ activeMax F 3 := by
  change ¬F 0 3 = lovoMax F 3
  rw [lovoMax_F_three]; norm_num [F]
example : (1 : Fin 3) ∈ activeMin F 3 := by
  change F 1 3 = lovoMin F 3
  rw [lovoMin_F_three]; norm_num [F]
example : (2 : Fin 3) ∉ activeMin F 3 := by
  change ¬F 2 3 = lovoMin F 3
  rw [lovoMin_F_three]; norm_num [F]
-- The tie at `x = 1`: both `0` and `1` are active for the lower envelope, `2` is not.
example :
    (0 : Fin 3) ∈ activeMin F 1 ∧ (1 : Fin 3) ∈ activeMin F 1 ∧ (2 : Fin 3) ∉ activeMin F 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change F 0 1 = lovoMin F 1
    rw [lovoMin_F_one]; norm_num [F]
  · change F 1 1 = lovoMin F 1
    rw [lovoMin_F_one]; norm_num [F]
  · change ¬F 2 1 = lovoMin F 1
    rw [lovoMin_F_one]; norm_num [F]

/-- `x²`, minimal at `0` with derivative `0`, and `x + 1`. -/
def G : Fin 2 → ℝ → ℝ := ![fun x => x ^ 2, fun x => x + 1]

/-- `x`, the active function at `0`, and the constant `1`, which is not active at `0`. -/
def H : Fin 2 → ℝ → ℝ := ![fun x => x, fun _ => 1]

/-- `-x²`, maximal at `0` with derivative `0`, and `x - 1`. -/
def G' : Fin 2 → ℝ → ℝ := ![fun x => -x ^ 2, fun x => x - 1]

/-- `x`, the active function at `0` for the maximum, and the constant `-1`. -/
def K : Fin 2 → ℝ → ℝ := ![fun x => x, fun _ => -1]

theorem hasFDerivAt_sq_zero : HasFDerivAt (fun x : ℝ => x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
  have h := (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
  simpa using h

theorem not_hasFDerivAt_id_zero : ¬HasFDerivAt (fun x : ℝ => x) (0 : ℝ →L[ℝ] ℝ) 0 := by
  intro h
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h.unique (hasFDerivAt_id (0 : ℝ)))
  simp at this

-- `0` is critical for `G`: `x²` is active at `0` and has derivative `0` there.
example : IsCritical G 0 := by
  refine ⟨0, ?_, hasFDerivAt_sq_zero⟩
  change G 0 0 = lovoMin G 0
  unfold lovoMin
  refine le_antisymm (Finset.le_inf' _ _ fun i _ => ?_) (Finset.inf'_le _ (Finset.mem_univ 0))
  fin_cases i <;> norm_num [G]

-- `0` is not critical for `H`: the active `x` has derivative `1`; the constant is inactive.
example : ¬IsCritical H 0 := by
  rintro ⟨i, hi, hd⟩
  fin_cases i
  · exact not_hasFDerivAt_id_zero hd
  · have h1 : H 1 0 = lovoMin H 0 := hi
    have h2 := Finset.inf'_le (fun i => H i 0) (Finset.mem_univ 0)
    change lovoMin H 0 ≤ H 0 0 at h2
    rw [← h1] at h2
    norm_num [H] at h2

-- `0` is critical for maximizing `G'`: `-x²` is active at `0` with derivative `0`.
example : IsMaxCritical G' 0 := by
  refine ⟨0, ?_, by simpa [G'] using hasFDerivAt_sq_zero.fun_neg⟩
  change G' 0 0 = lovoMax G' 0
  unfold lovoMax
  refine le_antisymm (Finset.le_sup' (fun i => G' i 0) (Finset.mem_univ (0 : Fin 2)))
    (Finset.sup'_le _ _ fun i _ => ?_)
  fin_cases i <;> norm_num [G']

-- `0` is not critical for maximizing `K`: the active `x` has derivative `1`.
example : ¬IsMaxCritical K 0 := by
  rintro ⟨i, hi, hd⟩
  fin_cases i
  · exact not_hasFDerivAt_id_zero hd
  · have h1 : K 1 0 = lovoMax K 0 := hi
    have h2 := Finset.le_sup' (fun i => K i 0) (Finset.mem_univ 0)
    change K 0 0 ≤ lovoMax K 0 at h2
    rw [← h1] at h2
    norm_num [K] at h2

/-- `x²` and `x`, tied at `0`: only `x²` has derivative `0` there. -/
def T : Fin 2 → ℝ → ℝ := ![fun x => x ^ 2, fun x => x]

-- `0` is critical for `T` through `x²`, although the other active function `x` has slope `1`.
example : IsCritical T 0 := by
  refine ⟨0, ?_, hasFDerivAt_sq_zero⟩
  change T 0 0 = lovoMin T 0
  unfold lovoMin
  refine le_antisymm (Finset.le_inf' _ _ fun i _ => ?_) (Finset.inf'_le _ (Finset.mem_univ 0))
  fin_cases i <;> norm_num [T]

/-- `-x²` and `x`, tied at `0` for the maximum. -/
def T' : Fin 2 → ℝ → ℝ := ![fun x => -x ^ 2, fun x => x]

example : IsMaxCritical T' 0 := by
  refine ⟨0, ?_, by simpa [T'] using hasFDerivAt_sq_zero.fun_neg⟩
  change T' 0 0 = lovoMax T' 0
  unfold lovoMax
  refine le_antisymm (Finset.le_sup' (fun i => T' i 0) (Finset.mem_univ (0 : Fin 2)))
    (Finset.sup'_le _ _ fun i _ => ?_)
  fin_cases i <;> norm_num [T']

/-- The linear function `y ↦ 3 y`. -/
def L (y : ℝ) : ℝ := 3 * y

theorem eventually_pos :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (5 : ℝ) ×ˢ 𝓝[>] 0, 0 < p.2 :=
  Eventually.prod_inr self_mem_nhdsWithin _

-- The Clarke derivative of `3 y` at `5` in the direction `v` is `3 v`.
theorem clarkeDirDeriv_L (v : ℝ) : clarkeDirDeriv L 5 v = ((3 * v : ℝ) : EReal) := by
  unfold clarkeDirDeriv
  rw [limsup_congr (eventually_pos.mono fun p hp => ?_)]
  · exact limsup_const _
  · change (((L (p.1 + p.2 • v) - L p.1) / p.2 : ℝ) : EReal) = ((3 * v : ℝ) : EReal)
    congr 1
    simp only [L, smul_eq_mul]
    field_simp
    ring

example : clarkeDirDeriv L 5 2 = ((6 : ℝ) : EReal) := by
  rw [clarkeDirDeriv_L]; norm_num
example : clarkeDirDeriv L 5 (-2) = ((-6 : ℝ) : EReal) := by
  rw [clarkeDirDeriv_L]; norm_num

-- The generalized gradient of `3 y` contains `3 • id` and not `0`.
example : (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈ clarkeGradient L 5 := by
  intro v
  rw [clarkeDirDeriv_L]
  simp
example : (0 : ℝ →L[ℝ] ℝ) ∉ clarkeGradient L 5 := by
  intro h
  have := h (-1)
  rw [clarkeDirDeriv_L] at this
  norm_num at this
example : ¬IsClarkeStationary L 5 := by
  intro h
  have := h (-1)
  rw [clarkeDirDeriv_L] at this
  norm_num at this

-- `0` is a Clarke stationary point of `y ↦ -|y|`, although the difference quotients from `0`
-- itself are `-|v|`: along `y = -t v` they equal `|v|`.
example : IsClarkeStationary (fun y : ℝ => -|y|) 0 := by
  intro v
  change ((0 : ℝ) : EReal) ≤ _
  rw [EReal.coe_zero]
  have hφ : Tendsto (fun t : ℝ => (-(t * v), t)) (𝓝[>] 0) (𝓝 (0 : ℝ) ×ˢ 𝓝[>] 0) := by
    refine Tendsto.prodMk ?_ tendsto_id
    have : Tendsto (fun t : ℝ => -(t * v)) (𝓝 0) (𝓝 (-(0 * v))) :=
      (tendsto_id.mul tendsto_const_nhds).neg
    rw [zero_mul, neg_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle := limsup_le_limsup_of_le (u := fun p : ℝ × ℝ =>
    (((-|p.1 + p.2 • v| - -|p.1|) / p.2 : ℝ) : EReal)) hφ
  have hcurve : (0 : EReal) ≤ limsup (fun t : ℝ =>
      (((-|-(t * v) + t • v| - -|-(t * v)|) / t : ℝ) : EReal)) (𝓝[>] 0) := by
    refine le_trans (le_of_eq (limsup_const (0 : EReal)).symm) (limsup_le_limsup ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (-|-(t * v) + t • v| - -|-(t * v)|) / t = |t * v| / t := by
      rw [smul_eq_mul, neg_add_cancel, abs_zero, abs_neg]; ring
    rw [this]
    exact EReal.coe_nonneg.2 (div_nonneg (abs_nonneg _) (le_of_lt ht))
  refine hcurve.trans ?_
  unfold clarkeDirDeriv
  simpa [limsup, Filter.map_map, Function.comp_def] using hle

/-- `x` and `1 - x`. -/
def P : Fin 2 → ℝ → ℝ := ![fun x => x, fun x => 1 - x]

theorem lovoMax_P {x : ℝ} (hx : 1 / 2 ≤ x) : lovoMax P x = x := by
  unfold lovoMax
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · fin_cases i
    · simp [P]
    · simp [P]; linarith
  · exact Finset.le_sup' (fun i => P i x) (Finset.mem_univ 0)

-- From `x 0 = 1`, the steps `x k = k + 1` with the active index `0` form a two-step ascent.
example : IsTwoStepAscent P (fun k => (k : ℝ) + 1) fun _ => 0 := by
  intro k
  have hk : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine ⟨?_, ?_⟩
  · change P 0 ((k : ℝ) + 1) = lovoMax P ((k : ℝ) + 1)
    rw [lovoMax_P hk]; rfl
  · simp [P]

/-- `x` and `2 x - 1`. -/
def Q : Fin 2 → ℝ → ℝ := ![fun x => x, fun x => 2 * x - 1]

-- From `x 0 = 1/2` (active index `0`) to `x 1 = 2`, where `2 x - 1` overtakes `x`; from there the
-- active index is `1`. The index chosen at step `k` need not stay active at step `k + 1`.
example : IsTwoStepAscent Q (fun k => if k = 0 then 1 / 2 else (k : ℝ) + 1)
    fun k => if k = 0 then 0 else 1 := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨?_, ?_⟩
    · change Q 0 (1 / 2) = lovoMax Q (1 / 2)
      unfold lovoMax
      refine le_antisymm (Finset.le_sup' (fun i => Q i (1 / 2)) (Finset.mem_univ (0 : Fin 2)))
        (Finset.sup'_le _ _ fun i _ => ?_)
      fin_cases i <;> norm_num [Q]
    · norm_num [Q]
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hk0, ↓reduceIte, Nat.add_one_ne_zero, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · change Q 1 ((k : ℝ) + 1) = lovoMax Q ((k : ℝ) + 1)
      unfold lovoMax
      refine le_antisymm (Finset.le_sup' (fun i => Q i ((k : ℝ) + 1)) (Finset.mem_univ 1))
        (Finset.sup'_le _ _ fun i _ => ?_)
      fin_cases i
      · simp [Q]; linarith
      · simp [Q]
    · simp [Q]

-- Staying at `x = 1` keeps the active index but does not improve it: step (B) fails.
example : ¬IsTwoStepAscent P (fun _ => 1) fun _ => 0 := by
  intro h
  exact lt_irrefl _ (h 0).2

-- From `x = 1`, where `x` is active, to `x = -2` the upper envelope rises from `1` to `3` but the
-- chosen `x` falls to `-2`: step (B) fails, although every later step improves the active `1 - x`.
example : ¬IsTwoStepAscent P (fun k => 1 - 3 * (k : ℝ)) fun k => if k = 0 then 0 else 1 := by
  intro h
  have h0 := (h 0).2
  norm_num [P] at h0

-- From `x = 10` the function `1 - x` increases along `x k = 10 - k` but is not active: step (A)
-- fails.
example : ¬IsTwoStepAscent P (fun k => 10 - (k : ℝ)) fun _ => 1 := by
  intro h
  have h1 : P 1 (10 - ((0 : ℕ) : ℝ)) = lovoMax P (10 - ((0 : ℕ) : ℝ)) := (h 0).1
  rw [lovoMax_P (by norm_num)] at h1
  norm_num [P] at h1

end MathlibExtTest.Analysis.Optimization.LowOrderValue
