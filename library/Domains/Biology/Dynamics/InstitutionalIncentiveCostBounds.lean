/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.InstitutionalIncentiveCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds and limits for the cost of institutional incentives

We solve the endpoint occupation equation for the transient Fermi chain. The cost separates
into a geometric-sum factor and a harmonic number plus a weighted average of reciprocals.

## References

- [M. H. Duong and T. A. Han, *Cost efficiency of institutional incentives for promoting
  cooperation in finite populations* (§2(b) and Theorem 3.1(I)–(III))][duonghan2021incentives].
-/

namespace WantedExt.Biology.InstitutionalIncentiveCostWanted

open Filter Topology Matrix
open scoped ContDiff
open Domains.Biology.Dynamics.InstitutionalIncentiveCost

-- The first m powers, including the constant term when m is positive.
private noncomputable def geom (t : ℝ) (m : ℕ) := ∑ i ∈ Finset.range m, t ^ i

-- Appending one power and, alternatively, shifting every power give the two boundary equations.
private lemma geom_succ (t : ℝ) (m : ℕ) : geom t (m + 1) = geom t m + t ^ m :=
  Finset.sum_range_succ ..

-- Split off the constant term instead of the highest power.
private lemma geom_shift (t : ℝ) (m : ℕ) : geom t (m + 1) = 1 + t * geom t m :=
  geom_sum_succ.trans (add_comm _ _)

-- A nonempty geometric sum is a valid denominator, even at neutral odds.
private lemma geom_pos {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) : 0 < geom t m :=
  geom_sum_pos ht.le hm.ne'

-- The common row factor in the two jump probabilities, with t the upward/downward odds.
private noncomputable def rate (N : ℕ) (t : ℝ) (i : Fin (N - 1)) :=
  ((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2 / (1 + t)

-- Every transient state has both cooperators and defectors, so the row scaling is invertible.
private lemma rate_pos {N : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin (N - 1)) : 0 < rate N t i := by
  have h : i.val + 1 < N := by omega
  have h' : (i.val : ℝ) + 1 < N := by exact_mod_cast h
  unfold rate
  have : 0 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  positivity

-- After row scaling, I - U has constant diagonal and off-diagonals.
private lemma entry (N : ℕ) (β δ θ : ℝ) (i j : Fin (N - 1)) :
    let t := Real.exp (β * (δ + θ))
    (1 - transientMatrix N β δ θ) i j = rate N t i *
      ((if i = j then 1 + t else 0) - (if j.val = i.val + 1 then t else 0) -
        (if i.val = j.val + 1 then 1 else 0)) := by
  dsimp only
  let t := Real.exp (β * (δ + θ))
  have ht : 0 < t := Real.exp_pos _
  have hu : fermiStep N β δ θ i true = rate N t i * t := by
    simp only [fermiStep, ↓reduceIte, neg_mul, Real.exp_neg, rate]
    change _ / (1 + t⁻¹) = _ / (1 + t) * t
    rw [show 1 + t⁻¹ = (1 + t) / t by field_simp; ring, div_div_eq_mul_div]
    ring
  have hd : fermiStep N β δ θ i false = rate N t i := rfl
  change _ = rate N t i * _
  rw [Matrix.sub_apply, Matrix.one_apply, transientMatrix, hu, hd]
  by_cases h : i = j
  · subst j; simp; ring
  · by_cases h₁ : j.val = i.val + 1
    · have h₂ : i.val ≠ j.val + 1 := by omega
      simp only [ite_eq_right h, ite_eq_left h₁, ite_eq_right h₂]
      simp [t]
    · simp only [ite_eq_right h, ite_eq_right h₁]
      split <;> simp

-- A sum selecting one transient state, in the biological (one-based) indexing.
private lemma pick (m k : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin m, if i.val + 1 = k then f k else 0) =
      if 0 < k ∧ k ≤ m then f k else 0 := by
  by_cases h : 0 < k ∧ k ≤ m
  · let j : Fin m := ⟨k - 1, by omega⟩
    have hiff (i : Fin m) : i.val + 1 = k ↔ j = i := by
      rw [Fin.ext_iff]; dsimp [j]; omega
    simp [hiff, h]
  · have hn (i : Fin m) : i.val + 1 ≠ k := by omega
    simp [hn, h]

-- Acting on a row reads three consecutive values, omitting the two absorbing states.
private lemma column (N : ℕ) (β δ θ : ℝ) (u : ℕ → ℝ) (j : Fin (N - 1)) :
    let t := Real.exp (β * (δ + θ))
    ((fun i => u (i.val + 1) / rate N t i) ᵥ* (1 - transientMatrix N β δ θ)) j =
      u (j.val + 1) * (1 + t) - (if 0 < j.val then u j.val * t else 0) -
        (if j.val + 1 < N - 1 then u (j.val + 2) else 0) := by
  dsimp only
  let t := Real.exp (β * (δ + θ))
  unfold Matrix.vecMul dotProduct
  simp_rw [entry]
  change (∑ i : Fin (N - 1), u (i.val + 1) / rate N t i * (rate N t i *
    ((if i = j then 1 + t else 0) - (if j.val = i.val + 1 then t else 0) -
      (if i.val = j.val + 1 then 1 else 0)))) = _
  have cancel (i : Fin (N - 1)) : u (i.val + 1) / rate N t i * rate N t i = u (i.val + 1) :=
    div_mul_cancel₀ _ (rate_pos (Real.exp_pos _) i).ne'
  simp_rw [← mul_assoc, cancel, mul_sub]
  have diag (i : Fin (N - 1)) : u (i.val + 1) * (if i = j then 1 + t else 0) =
      if i = j then u (j.val + 1) * (1 + t) else 0 := by split <;> simp_all
  have prev (i : Fin (N - 1)) : u (i.val + 1) * (if j.val = i.val + 1 then t else 0) =
      if i.val + 1 = j.val then u j.val * t else 0 := by
    by_cases h : i.val + 1 = j.val
    · simp [h]
    · simp [h, Ne.symm h]
  have next (i : Fin (N - 1)) : u (i.val + 1) * (if i.val = j.val + 1 then 1 else 0) =
      if i.val + 1 = j.val + 2 then u (j.val + 2) else 0 := by
    by_cases h : i.val = j.val + 1
    · simp [h]
    · simp [h]
  simp_rw [diag, prev, next, Finset.sum_sub_distrib]
  rw [pick _ _ (fun k => u k * t), pick _ _ u]
  simp [t, show j.val ≤ N - 1 by omega, show j.val + 2 ≤ N - 1 ↔ j.val + 1 < N - 1 by omega]

-- With absorbing values zero the homogeneous three-term recurrence has only the zero solution.
private lemma dirichlet_zero (m : ℕ) {t : ℝ} (ht : 0 < t) (u : ℕ → ℝ) (h₀ : u 0 = 0)
    (h₁ : u (m + 1) = 0) (hrec : ∀ j < m, u (j + 2) = u (j + 1) * (1 + t) - u j * t) :
    ∀ j ≤ m + 1, u j = 0 := by
  have step : ∀ j ≤ m, u (j + 1) - u j = t ^ j * u 1 := by
    intro j hj
    induction j with
    | zero => simp [h₀]
    | succ j ih =>
      rw [hrec j (by omega), pow_succ]
      linear_combination t * ih (by omega)
  have sol : ∀ j ≤ m + 1, u j = geom t j * u 1 := by
    intro j hj
    induction j with
    | zero => simp [h₀, geom]
    | succ j ih =>
      rw [geom_succ]
      linarith [step j (by omega), ih (by omega)]
  have hz := sol (m + 1) le_rfl
  rw [h₁, eq_comm, mul_eq_zero] at hz
  have hu := hz.resolve_left (geom_pos ht (by omega)).ne'
  intro j hj
  simp [sol j hj, hu]

-- After scaling and extending by zero, any row in the left kernel solves the Dirichlet recurrence.
private lemma det_unit (N : ℕ) (β δ θ : ℝ) : IsUnit (1 - transientMatrix N β δ θ).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y hxy
  let t := Real.exp (β * (δ + θ))
  let u (k : ℕ) := if h : 0 < k ∧ k ≤ N - 1 then
    let i : Fin (N - 1) := ⟨k - 1, by omega⟩
    (x - y) i * rate N t i else 0
  have hzero : u 0 = 0 := by simp [u]
  have hend : u (N - 1 + 1) = 0 := by simp [u]
  have hval (i : Fin (N - 1)) : u (i.val + 1) = (x - y) i * rate N t i := by
    simp [u, show i.val + 1 ≤ N - 1 by omega]
  have row : (fun i => u (i.val + 1) / rate N t i) = x - y := by
    funext i
    rw [hval, mul_div_cancel_right₀ _ (rate_pos (Real.exp_pos _) i).ne']
  have hz := dirichlet_zero (N - 1) (Real.exp_pos (β * (δ + θ))) u hzero hend (by
    intro j hj
    let i : Fin (N - 1) := ⟨j, hj⟩
    have hc := column N β δ θ u i
    change ((fun k => u (k.val + 1) / rate N t k) ᵥ* _) i =
      u (j + 1) * (1 + t) - (if 0 < j then u j * t else 0) -
        (if j + 1 < N - 1 then u (j + 2) else 0) at hc
    dsimp only at hxy
    rw [row, Matrix.sub_vecMul, hxy, sub_self, Pi.zero_apply] at hc
    have hleft : (if 0 < j then u j * t else 0) = u j * t := by
      split
      · rfl
      · simp [show j = 0 by omega, hzero]
    have hright : (if j + 1 < N - 1 then u (j + 2) else 0) = u (j + 2) := by
      split
      · rfl
      · rw [show j + 2 = N - 1 + 1 by omega, hend]
    rw [hleft, hright] at hc
    change u (j + 2) = u (j + 1) * (1 + t) - u j * t
    linarith)
  funext i
  have hi := hz (i.val + 1) (by omega)
  rw [hval, mul_eq_zero] at hi
  exact sub_eq_zero.mp (hi.resolve_right (rate_pos (Real.exp_pos _) i).ne')

-- The endpoint rows together solve the inhomogeneous occupation equation. Their scaled values
-- are a constant plus a geometric progression; the two omitted neighbors give unit sources.
private lemma endpoints (N : ℕ) (hN : 2 ≤ N) (β δ θ : ℝ) (i : Fin (N - 1)) :
    let t := Real.exp (β * (δ + θ))
    let F := fundamentalMatrix N β δ θ
    F ⟨0, by omega⟩ i + F ⟨N - 2, by omega⟩ i =
      (geom t (N - 1) + t ^ i.val) / geom t N / rate N t i := by
  let m := N - 1
  let t := Real.exp (β * (δ + θ))
  have ht : 0 < t := Real.exp_pos _
  have hs : 0 < geom t N := geom_pos ht (by omega)
  have hm : m + 1 = N := by dsimp [m]; omega
  let u (k : ℕ) := (t * geom t m + t ^ k) / (t * geom t N)
  have u₀ : u 0 * t = 1 := by
    have h := geom_shift t m
    rw [hm] at h
    dsimp [u]; field_simp; linarith [h]
  have uN : u N = 1 := by
    have h := geom_succ t m
    rw [hm] at h
    dsimp [u]
    rw [show t ^ N = t ^ m * t by rw [← hm, pow_succ]]
    field_simp
    nlinarith [congrArg (t * ·) h]
  have recurrence (j : ℕ) : u (j + 1) * (1 + t) - u j * t - u (j + 2) = 0 := by
    simp only [u, pow_succ]; ring
  let a : Fin (N - 1) := ⟨0, by omega⟩
  let b : Fin (N - 1) := ⟨N - 2, by omega⟩
  let M := 1 - transientMatrix N β δ θ
  let v (j : Fin (N - 1)) := u (j.val + 1) / rate N t j
  have hv : v ᵥ* M = (1 : Matrix _ _ ℝ) a + (1 : Matrix _ _ ℝ) b := by
    funext j
    rw [Pi.add_apply, Matrix.one_apply, Matrix.one_apply]
    change ((fun k => u (k.val + 1) / rate N t k) ᵥ* (1 - transientMatrix N β δ θ)) j = _
    rw [column]
    change u (j.val + 1) * (1 + t) - (if 0 < j.val then u j.val * t else 0) -
      (if j.val + 1 < N - 1 then u (j.val + 2) else 0) = _
    have left : (if 0 < j.val then u j.val * t else 0) =
        u j.val * t - (if a = j then 1 else 0) := by
      by_cases h : a = j
      · subst j; simp [a, u₀]
      · have hj : 0 < j.val := by by_contra! hn; exact h (Fin.ext (by dsimp [a]; omega))
        simp [h, hj]
    have right : (if j.val + 1 < N - 1 then u (j.val + 2) else 0) =
        u (j.val + 2) - (if b = j then 1 else 0) := by
      by_cases h : b = j
      · subst j
        have hlast : b.val + 2 = N := by dsimp [b]; omega
        simp [show ¬b.val + 1 < N - 1 by omega, hlast, uN]
      · have hj : j.val + 1 < N - 1 := by
          by_contra! hn; exact h (Fin.ext (by dsimp [b]; omega))
        simp [h, hj]
    rw [left, right]; linarith [recurrence j.val]
  have he := congrArg (fun w => (w ᵥ* M⁻¹) i) hv
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M (det_unit N β δ θ), Matrix.vecMul_one,
    Matrix.add_vecMul, Pi.add_apply] at he
  change v i = (1 * M⁻¹ : Matrix _ _ ℝ) a i + (1 * M⁻¹ : Matrix _ _ ℝ) b i at he
  rw [one_mul] at he
  change M⁻¹ a i + M⁻¹ b i = _
  rw [← he]
  change u (i.val + 1) / rate N t i = (geom t m + t ^ i.val) / geom t N / rate N t i
  congr 1
  dsimp only [u]
  rw [pow_succ]
  field_simp

-- Reward and punishment use the same reciprocals, in opposite orders.
private noncomputable def weight (reward : Bool) {m : ℕ} (i : Fin m) : ℝ :=
  (((if reward then i.rev else i).val : ℝ) + 1)⁻¹

-- Reversing the transient states does not change the harmonic sum.
private lemma sum_weight (reward : Bool) (m : ℕ) :
    (∑ i : Fin m, weight reward i) = (harmonic m : ℝ) := by
  have h : (∑ i : Fin m, ((i.val : ℝ) + 1)⁻¹) = (harmonic m : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 1)⁻¹), harmonic, Rat.cast_sum]
    simp
  cases reward
  · exact h
  · exact (Equiv.sum_comp Fin.revPerm (fun i : Fin m => ((i.val : ℝ) + 1)⁻¹)).trans h

-- The geometric factor and the correction to the harmonic number.
private noncomputable def factor (m : ℕ) (t : ℝ) := (1 + t) * geom t m / geom t (m + 1)

-- Only this tilted average of reciprocals distinguishes the two incentive schemes.
private noncomputable def correction (reward : Bool) (m : ℕ) (t : ℝ) :=
  ∑ i : Fin m, weight reward i * (t ^ i.val / geom t m)

-- Paying the incentivized individuals cancels one of the two state counts in the row rate.
private lemma cost_eq (reward : Bool) (N : ℕ) (hN : 2 ≤ N) (β δ θ : ℝ) :
    let m := N - 1
    let t := Real.exp (β * (δ + θ))
    expectedCost reward N β δ θ = (N : ℝ) ^ 2 * θ / 2 * factor m t *
      ((harmonic m : ℝ) + correction reward m t) := by
  let t := Real.exp (β * (δ + θ))
  have ht : 0 < t := Real.exp_pos _
  have hm : N - 1 + 1 = N := by omega
  have hs := geom_pos ht (m := N - 1) (by omega)
  have hs' := geom_pos ht (m := N) (by omega)
  simp only [expectedCost, dite_eq_left hN, correction, ← sum_weight reward,
    ← Finset.sum_add_distrib, Finset.mul_sum, factor, hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [endpoints N hN]
  have hi : (i.val : ℝ) + 1 < N := by exact_mod_cast (show i.val + 1 < N by omega)
  have hk : 0 < (i.val : ℝ) + 1 := by positivity
  have hr : (i.rev.val : ℝ) + 1 = (N : ℝ) - ((i.val : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hN' : 0 < (N : ℝ) := by linarith
  have hd := sub_pos.mpr hi
  change θ * (((geom t (N - 1) + t ^ i.val) / geom t N / rate N t i / 2) * _) =
    (N : ℝ) ^ 2 * θ / 2 * ((1 + t) * geom t (N - 1) / geom t N) *
      (weight reward i + weight reward i * (t ^ i.val / geom t (N - 1)))
  cases reward <;> simp only [weight, Bool.false_eq_true, ↓reduceIte, hr, rate] <;>
    field_simp

-- In both directions the correction is an average of numbers between 1/m and 1.
private lemma correction_bounds (reward : Bool) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    1 / (m : ℝ) ≤ correction reward m t ∧ correction reward m t ≤ 1 := by
  let p (i : Fin m) := t ^ i.val / geom t m
  have hp (i : Fin m) : 0 ≤ p i := div_nonneg (pow_nonneg ht.le _) (geom_pos ht hm).le
  have total : ∑ i, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    exact mul_inv_cancel₀ (geom_pos ht hm).ne'
  have hw (i : Fin m) : 1 / (m : ℝ) ≤ weight reward i ∧ weight reward i ≤ 1 := by
    let j := if reward then i.rev else i
    change 1 / (m : ℝ) ≤ ((j.val : ℝ) + 1)⁻¹ ∧ ((j.val : ℝ) + 1)⁻¹ ≤ 1
    have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    constructor
    · rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hj
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
  constructor
  · calc 1 / (m : ℝ) = ∑ i, 1 / (m : ℝ) * p i := by rw [← Finset.mul_sum, total, mul_one]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).1 (hp i)
  · calc correction reward m t ≤ ∑ i, p i := Finset.sum_le_sum fun i _ =>
           mul_le_of_le_one_left (hp i) (hw i).2
         _ = 1 := total

-- Pair the i-th and (m-i)-th powers. Their sum never exceeds that of the two endpoints,
-- since the differences of both powers from 1 have the same sign.
private lemma geom_trapezoid (m : ℕ) {t : ℝ} (ht : 0 < t) :
    2 * geom t (m + 1) ≤ ((m : ℝ) + 1) * (1 + t ^ m) := by
  have pair (i : ℕ) (hi : i ∈ Finset.range (m + 1)) : t ^ i + t ^ (m - i) ≤ 1 + t ^ m := by
    have he : t ^ i * t ^ (m - i) = t ^ m := by rw [← pow_add, show i + (m - i) = m by
      have := Finset.mem_range.mp hi; omega]
    rcases le_total 1 t with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h (n := i)))
        (sub_nonneg.mpr (one_le_pow₀ h (n := m - i)))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le h (n := i)))
        (sub_nonneg.mpr (pow_le_one₀ ht.le h (n := m - i)))]
  have h := Finset.sum_le_sum pair
  rw [Finset.sum_add_distrib] at h
  have hr := Finset.sum_range_reflect (fun k => t ^ k) (m + 1)
  simp only [Nat.add_one_sub_one] at hr
  rw [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at h
  simpa only [geom, two_mul] using h

-- The excess over one comes from the interior powers; pairing bounds it by (m-1)/(m+1).
private lemma factor_bounds {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    1 ≤ factor m t ∧ factor m t ≤ 2 * m / ((m : ℝ) + 1) := by
  have h₀ : 1 ≤ geom t m := by
    simpa [geom] using Finset.single_le_sum (f := fun i => t ^ i) (fun _ _ => pow_nonneg ht.le _)
      (Finset.mem_range.mpr hm)
  have hs := geom_pos ht (m := m + 1) (by omega)
  unfold factor
  constructor
  · apply (le_div_iff₀ hs).mpr
    linarith [geom_shift t m]
  · apply (div_le_div_iff₀ hs (by positivity)).mpr
    have h : (1 + t) * geom t m = 2 * geom t (m + 1) - (1 + t ^ m) := by
      linarith [geom_shift t m, geom_succ t m]
    rw [h]
    linarith [geom_trapezoid m ht]

-- The analytic formula only needs a nonempty transient interval. Neither the payoff sign nor
-- the signs of selection and incentive enter its smoothness (including at zero selection).
private lemma cost_smooth_along (reward : Bool) (N : ℕ) (hN : 2 ≤ N) (δ : ℝ)
    (b v : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => expectedCost reward N (b x) δ (v x)) := by
  simp_rw [cost_eq reward N hN]
  let t (x : ℝ) := Real.exp (b x * (δ + v x))
  have ht : ContDiff ℝ ∞ t := by dsimp [t]; fun_prop
  have hg (m : ℕ) : ContDiff ℝ ∞ (fun x => geom (t x) m) := by unfold geom; fun_prop
  have hpos (x : ℝ) (m : ℕ) (hm : 0 < m) : geom (t x) m ≠ 0 := (geom_pos (Real.exp_pos _) hm).ne'
  change ContDiff ℝ ∞ (fun x => (N : ℝ) ^ 2 * v x / 2 * factor (N - 1) (t x) *
    ((harmonic (N - 1) : ℝ) + correction reward (N - 1) (t x)))
  unfold factor correction
  have h₁ (x : ℝ) := hpos x (N - 1) (by omega)
  have h₂ (x : ℝ) := hpos x (N - 1 + 1) (by omega)
  fun_prop (disch := assumption)

-- Only nonnegative incentive is needed in multiplying the bounds for the two factors.
private lemma cost_bounds (reward : Bool) (N : ℕ) (hN : 2 ≤ N) (β δ θ : ℝ) (hθ : 0 ≤ θ) :
    (N : ℝ) ^ 2 * θ / 2 * ((harmonic (N - 1) : ℝ) + 1 / ((N : ℝ) - 1)) ≤
      expectedCost reward N β δ θ ∧ expectedCost reward N β δ θ ≤
      (N : ℝ) * ((N : ℝ) - 1) * θ * ((harmonic (N - 1) : ℝ) + 1) := by
  let m := N - 1
  let t := Real.exp (β * (δ + θ))
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : (m : ℝ) = (N : ℝ) - 1 := by dsimp [m]; rw [Nat.cast_sub (by omega)]; simp
  have ht : 0 < t := Real.exp_pos _
  obtain ⟨hfl, hfu⟩ := factor_bounds hm ht
  obtain ⟨hcl, hcu⟩ := correction_bounds reward hm ht
  have hH : 0 ≤ (harmonic m : ℝ) := by rw [Rat.cast_nonneg]; unfold harmonic; positivity
  have hc : 0 ≤ correction reward m t := le_trans (by positivity) hcl
  rw [cost_eq reward N hN, ← hm']
  change _ ≤ (N : ℝ) ^ 2 * θ / 2 * factor m t * ((harmonic m : ℝ) + correction reward m t) ∧
    (N : ℝ) ^ 2 * θ / 2 * factor m t * ((harmonic m : ℝ) + correction reward m t) ≤ _
  constructor
  · calc _ = (N : ℝ) ^ 2 * θ / 2 * 1 * ((harmonic m : ℝ) + 1 / (m : ℝ)) := by rw [mul_one]
         _ ≤ _ := by gcongr
  · calc _ ≤ (N : ℝ) ^ 2 * θ / 2 * (2 * m / ((m : ℝ) + 1)) * ((harmonic m : ℝ) + 1) := by
           gcongr
         _ = _ := by
           rw [hm']
           have : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
           simp only [sub_add_cancel, m]
           field_simp

-- At neutrality all geometric weights coincide, regardless of the incentive or payoff sign.
private lemma neutral (reward : Bool) (N : ℕ) (hN : 2 ≤ N) (δ θ : ℝ) :
    expectedCost reward N 0 δ θ = (N : ℝ) ^ 2 * θ * (harmonic (N - 1) : ℝ) := by
  have hm : 0 < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have g (m : ℕ) : geom 1 m = (m : ℝ) := by simp [geom]
  rw [cost_eq reward N hN]
  simp only [zero_mul, Real.exp_zero, factor, correction, g, one_pow, ← Finset.sum_mul, sum_weight,
    Nat.cast_add_one]
  field_simp
  ring

-- Uniform in the log odds, including when they cross zero: the geometric factor differs
-- from its infinite-population value by at most two divided by the population size.
private lemma factor_error (m : ℕ) (s : ℝ) :
    0 ≤ 1 + Real.exp (-|s|) - factor m (Real.exp s) ∧
      1 + Real.exp (-|s|) - factor m (Real.exp s) ≤ 2 / ((m : ℝ) + 1) := by
  let t := Real.exp s
  have ht : 0 < t := Real.exp_pos _
  have hg := geom_pos ht (m := m + 1) (by omega)
  have bound (B q : ℝ) (hB : 0 ≤ B) (hB' : B ≤ 2) (hq : 0 ≤ q)
      (hs : ∀ i ∈ Finset.range (m + 1), q ≤ t ^ i)
      (he : B - factor m t = B * q / geom t (m + 1)) :
      0 ≤ B - factor m t ∧ B - factor m t ≤ 2 / ((m : ℝ) + 1) := by
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at hsum
    rw [he]
    constructor
    · positivity
    · apply (div_le_div_iff₀ hg (by positivity)).mpr
      calc B * q * ((m : ℝ) + 1) = B * (((m : ℝ) + 1) * q) := by ring
           _ ≤ 2 * geom t (m + 1) := mul_le_mul hB' hsum (by positivity) (by norm_num)
  rcases le_total s 0 with h | h
  · rw [abs_of_nonpos h, neg_neg]
    have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr h
    apply bound (1 + t) (t ^ m) (by positivity) (by linarith) (by positivity)
    · exact fun i hi => pow_le_pow_of_le_one ht.le ht' (by have := Finset.mem_range.mp hi; omega)
    · unfold factor
      field_simp
      linarith [geom_succ t m]
  · rw [abs_of_nonneg h, Real.exp_neg]
    have ht' : 1 ≤ t := Real.one_le_exp_iff.mpr h
    apply bound (1 + t⁻¹) 1 (by positivity) (by linarith [inv_le_one_of_one_le₀ ht'])
      (by norm_num) (fun _ _ => one_le_pow₀ ht')
    unfold factor
    field_simp
    linear_combination (1 + t) * geom_shift t m

-- The estimate is uniform, so a varying payoff needs no separation from the neutral threshold.
private lemma factor_limit (s : ℕ → ℝ) (a : ℝ) (ha : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun N => factor (N - 1) (Real.exp (s N))) atTop (𝓝 (1 + Real.exp (-|a|))) := by
  have he : Tendsto (fun N : ℕ => 1 + Real.exp (-|s N|)) atTop (𝓝 (1 + Real.exp (-|a|))) :=
    tendsto_const_nhds.add ha.abs.neg.rexp
  have hz : Tendsto (fun N : ℕ => 1 + Real.exp (-|s N|) - factor (N - 1) (Real.exp (s N)))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun N => (factor_error (N - 1) (s N)).1) _
      (tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa [Nat.cast_sub hN] using (factor_error (N - 1) (s N)).2
  simpa using he.sub hz

-- The correction stays bounded, whereas log N + γ diverges and H_(N-1) differs from it by o(1).
private lemma harmonic_limit (reward : Bool) (s : ℕ → ℝ) :
    Tendsto (fun N : ℕ => ((harmonic (N - 1) : ℝ) + correction reward (N - 1) (Real.exp (s N))) /
      (Real.log N + Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
  let L (N : ℕ) := Real.log N + Real.eulerMascheroniConstant
  have hL : Tendsto L atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hh : Tendsto (fun N : ℕ => (harmonic (N - 1) : ℝ) - Real.log N) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    apply (Real.tendsto_harmonic_sub_log_add_one.comp (tendsto_sub_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [Nat.cast_sub hN]
  have hd : Tendsto (fun N : ℕ => ((harmonic (N - 1) : ℝ) - L N) / L N) atTop (𝓝 0) := by
    simpa [L, sub_add_eq_sub_sub] using (hh.sub_const Real.eulerMascheroniConstant).div_atTop hL
  have hc : Tendsto (fun N : ℕ => correction reward (N - 1) (Real.exp (s N)) / L N) atTop
      (𝓝 0) := by
    apply squeeze_zero' _ _ (hL.const_div_atTop 1)
    · filter_upwards [eventually_ge_atTop 2, hL.eventually_gt_atTop 0] with N hN hpos
      have hb := (correction_bounds reward (m := N - 1) (by omega) (Real.exp_pos (s N))).1
      exact div_nonneg (le_trans (by positivity) hb) hpos.le
    · filter_upwards [eventually_ge_atTop 2, hL.eventually_gt_atTop 0] with N hN hpos
      exact div_le_div_of_nonneg_right
        (correction_bounds reward (m := N - 1) (by omega) (Real.exp_pos (s N))).2 hpos.le
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hd.add hc)
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with N hpos
  change 1 + ((_ - L N) / L N + _ / L N) = (_ + _) / L N
  field_simp
  ring

-- Only a nonzero normalization and a limiting payoff are needed, not game-specific inequalities.
private lemma cost_limit (reward : Bool) (d : ℕ → ℝ) (a β θ : ℝ) (hd : Tendsto d atTop (𝓝 a))
    (hβ : 0 ≤ β) (hθ : θ ≠ 0) :
    Tendsto (fun N : ℕ => expectedCost reward N β (d N) θ /
      ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant))) atTop
      (𝓝 (1 + Real.exp (-β * |a + θ|))) := by
  let s (N : ℕ) := β * (d N + θ)
  have hs := factor_limit s (β * (a + θ)) ((hd.add_const θ).const_mul β)
  have h := hs.mul (harmonic_limit reward s)
  rw [mul_one, abs_mul, abs_of_nonneg hβ, neg_mul_eq_neg_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [cost_eq reward N hN]
  dsimp only [s]
  rw [mul_assoc ((N : ℝ) ^ 2 * θ / 2),
    mul_div_mul_left _ _ (show (N : ℝ) ^ 2 * θ / 2 ≠ 0 by positivity), mul_div_assoc]

-- The finite-population correction in either game's payoff vanishes as N grows.
private lemma population_correction (x : ℝ) :
    Tendsto (fun N : ℕ => x / ((N : ℝ) - 1)) atTop (𝓝 0) := by
  simpa only [sub_eq_add_neg] using
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop x

-- Neither benefit nor cost needs a sign restriction for the donation payoff limit.
private lemma donation_limit (b c : ℝ) : Tendsto (fun N => donationPayoffDifference N b c) atTop
    (𝓝 (-c)) := by
  simpa [donationPayoffDifference] using ((tendsto_const_nhds (x := c)).add
    (population_correction b)).neg

-- Write the group-size ratio as 1 + (1 - n)/(N - 1); no game parameter inequalities are needed.
private lemma publicGoods_limit (n : ℕ) (r c : ℝ) :
    Tendsto (fun N => publicGoodsPayoffDifference N n r c) atTop (𝓝 (-c * (1 - r / n))) := by
  have h := population_correction (1 - (n : ℝ))
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).add h).const_mul (r / n))).const_mul (-c)
  simp only [add_zero, mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (N : ℝ) - 1 ≠ 0 := by have : 2 ≤ (N : ℝ) := by exact_mod_cast hN
                                  linarith
  change -c * (1 - r / n * (1 + (1 - n) / ((N : ℝ) - 1))) = _
  unfold publicGoodsPayoffDifference
  by_cases hz : (n : ℝ) = 0
  · simp [hz]
  · field_simp
    ring

/-- **Expected cost of institutional reward and punishment.** For either incentive, the Fermi
birth–death chain has constant payoff difference `δ < 0` and population size `N ≥ 2`, and mutants
arise equally from either absorbing state. Write `H_N = harmonic (N - 1)`. For selection intensity
`β ≥ 0`, the expected cost is smooth on all real incentives and lies between
`N² θ (H_N + 1/(N-1))/2` and `N(N-1) θ (H_N+1)` for `θ ≥ 0`. For `θ ≥ 0` it tends to
`N² θ H_N` as `β → 0`, from either side. For fixed `β ≥ 0` and `θ > 0`, the cost divided by
`N² θ (ln N + γ)/2` tends, as `N → ∞`, to `1 + exp (-β |θ - c|)` in the donation game with
`b > c > 0`, and to `1 + exp (-β |θ - c(1-r/n)|)` in the public goods game with fixed group
size `n ≥ 2`, `1 < r < n` and `c > 0`.

Source: Manh Hong Duong and The Anh Han, "Cost efficiency of institutional incentives for
promoting cooperation in finite populations", Proc. R. Soc. A 477 (2021), 20210568,
https://doi.org/10.1098/rspa.2021.0568: §2(b) (the cost, and smoothness, shown in its
electronic supplementary material) and Theorem 3.1 (I)–(III), equations (3.2)–(3.4). The source
assumes `β > 0`, and its printed public-goods limit, Theorem 3.1(II), equation (3.3), differs
from the one stated here when `θ > c(1-r/n)`. -/
public theorem expectedCost_smooth_bounds_limits (reward : Bool) :
    (∀ (N : ℕ) (_hN : 2 ≤ N) (β δ : ℝ) (_hβ : 0 ≤ β) (_hδ : δ < 0),
      ContDiff ℝ ∞ (expectedCost reward N β δ)) ∧
    (∀ (N : ℕ) (_hN : 2 ≤ N) (β δ θ : ℝ) (_hβ : 0 ≤ β) (_hδ : δ < 0)
      (_hθ : 0 ≤ θ),
      (N : ℝ) ^ 2 * θ / 2 * ((harmonic (N - 1) : ℝ) + 1 / ((N : ℝ) - 1)) ≤
        expectedCost reward N β δ θ ∧
      expectedCost reward N β δ θ ≤
        (N : ℝ) * ((N : ℝ) - 1) * θ * ((harmonic (N - 1) : ℝ) + 1)) ∧
    ((∀ (b c β θ : ℝ) (_hc : 0 < c) (_hb : c < b) (_hβ : 0 ≤ β) (_hθ : 0 < θ),
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (donationPayoffDifference N b c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c|)))) ∧
    (∀ (n : ℕ) (_hn : 2 ≤ n) (r c β θ : ℝ) (_hr₁ : 1 < r) (_hr₂ : r < n)
      (_hc : 0 < c) (_hβ : 0 ≤ β) (_hθ : 0 < θ),
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (publicGoodsPayoffDifference N n r c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c * (1 - r / n)|))))) ∧
    (∀ (N : ℕ) (_hN : 2 ≤ N) (δ θ : ℝ) (_hδ : δ < 0) (_hθ : 0 ≤ θ),
      Tendsto (fun β : ℝ => expectedCost reward N β δ θ) (𝓝 0)
        (𝓝 ((N : ℝ) ^ 2 * θ * (harmonic (N - 1) : ℝ)))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro N hN β δ _hβ _hδ
    exact cost_smooth_along reward N hN δ (fun _ => β) id contDiff_const contDiff_id
  · intro N hN β δ θ _hβ _hδ hθ
    exact cost_bounds reward N hN β δ θ hθ
  · intro b c β θ _hc _hb hβ hθ
    simpa only [← sub_eq_neg_add] using
      cost_limit reward _ _ β θ (donation_limit b c) hβ hθ.ne'
  · intro n _hn r c β θ _hr₁ _hr₂ _hc hβ hθ
    simpa only [neg_mul, ← sub_eq_neg_add] using
      cost_limit reward _ _ β θ (publicGoods_limit n r c) hβ hθ.ne'
  · intro N hN δ θ _hδ _hθ
    rw [← neutral reward N hN δ θ]
    exact (cost_smooth_along reward N hN δ id (fun _ => θ) contDiff_id contDiff_const).continuous
      |>.tendsto 0

end WantedExt.Biology.InstitutionalIncentiveCostWanted
