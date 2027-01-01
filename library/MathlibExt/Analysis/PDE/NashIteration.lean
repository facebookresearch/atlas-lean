/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A discrete Nash estimate in dimension three

Assume nonnegative mass vanishing only at zero, mass contraction, energy dissipation,
and the small-scale estimate with positive constants. For sufficiently small steps
`s > 0` and `0 < t = n s ≤ T`, the norm is bounded by a constant times the initial
mass times `t^(-3/4)`.
The mesh threshold can depend on the initial vector.
This lets us start the induction with norm contraction alone. Subsequent steps use
the spatial estimate at a scale proportional to `√t`.
-/

namespace NashIteration

-- At scale √t / D the energy term has coefficient at most t / 12.
private theorem rescale {C D t r X e M m : ℝ} (hC : 0 < C) (hD : 0 < D) (ht : 0 < t)
    (hD' : 12 * C ≤ D ^ 2) (hr : √t ≤ r * D) (he : 0 ≤ e) (hm : 0 ≤ m) (hle : m ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ r → X ≤ C * (δ ^ 2 * e + m ^ 2 / δ ^ 3)) :
    √t ^ 3 * X ≤ t / 12 * √t ^ 3 * e + (√(2 * C * D ^ 3) * M) ^ 2 / 2 := by
  have hs : 0 < √t := Real.sqrt_pos_of_pos ht
  have hcoef : C * (√t / D) ^ 2 ≤ t / 12 := by
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
    linarith only [hD']
  calc
    _ ≤ √t ^ 3 * (C * ((√t / D) ^ 2 * e + m ^ 2 / (√t / D) ^ 3)) :=
      mul_le_mul_of_nonneg_left (h _ (by positivity) ((div_le_iff₀ hD).2 hr)) (by positivity)
    _ = C * (√t / D) ^ 2 * √t ^ 3 * e + C * D ^ 3 * m ^ 2 := by field_simp
    _ ≤ t / 12 * √t ^ 3 * e + C * D ^ 3 * M ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

-- If the desired bound at t fails, the dissipation forces t² X ≤ u² Y.
private theorem propagate {s u t X Y e A : ℝ} (hs : 0 < s) (hu : s ≤ u) (ht : t = u + s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hdrop : X + s * e ≤ Y)
    (hbound : √t ^ 3 * X ≤ t / 12 * √t ^ 3 * e + A / 2)
    (hprev : √u ^ 3 * Y ≤ A) : √t ^ 3 * X ≤ A := by
  have hu' := hs.trans_le hu
  have ht' : 0 < t := by linarith
  by_contra! h
  have hlarge : 6 * X ≤ t * e := by
    apply le_of_mul_le_mul_left _ (show 0 < √t ^ 3 by positivity)
    linarith only [h, hbound]
  have hgrad : 3 * X ≤ u * e := by
    nlinarith only [hlarge, mul_le_mul_of_nonneg_right (show t ≤ 2 * u by linarith) he]
  have hsq : t ^ 2 * X ≤ u ^ 2 * Y := by
    calc
      _ ≤ (u ^ 2 + 3 * u * s) * X := by
        apply mul_le_mul_of_nonneg_right _ hX
        rw [ht]
        nlinarith
      _ ≤ u ^ 2 * (X + s * e) := by
        linarith only [mul_le_mul_of_nonneg_left hgrad (show 0 ≤ u * s by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdrop (sq_nonneg _)
  apply h.not_ge
  apply le_trans _ hprev
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos ht')
  calc
    _ = t ^ 2 * X := by rw [← mul_assoc, ← pow_succ', show 3 + 1 = 2 * 2 by rfl,
      pow_mul, Real.sq_sqrt ht'.le]
    _ ≤ u ^ 2 * Y := hsq
    _ = √u * (√u ^ 3 * Y) := by rw [← mul_assoc, ← pow_succ', show 3 + 1 = 2 * 2 by rfl,
      pow_mul, Real.sq_sqrt hu'.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)

private theorem norm_bound {t X K : ℝ} (ht : 0 < t) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (h : √t ^ 3 * X ^ 2 ≤ K ^ 2) : X ≤ K * t ^ (-(3 / 4) : ℝ) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) hK).mp
  rw [mul_pow, ← Real.rpow_mul_natCast ht.le, mul_comm]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le] at h
  norm_num at h ⊢
  exact h

-- Bernoulli's inequality at exponent 1/4 gives a telescoping majorant.
private theorem quarter_step {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    s * t ^ (-(3 / 4) : ℝ) ≤ 4 * (t ^ (1 / 4 : ℝ) - (t - s) ^ (1 / 4 : ℝ)) := by
  have ht' := hs.trans_le ht
  have h := rpow_one_add_le_one_add_mul_self (s := -(s / t)) (p := 1 / 4)
    (by linarith [div_le_one_of_le₀ ht ht'.le]) (by norm_num) (by norm_num)
  rw [show 1 + -(s / t) = (t - s) / t by field_simp; ring,
    Real.div_rpow (sub_nonneg.mpr ht) ht'.le, div_le_iff₀ (by positivity)] at h
  rw [show -(3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub ht', Real.rpow_one]
  calc
    _ = 4 * (t ^ (1 / 4 : ℝ) - (1 + 1 / 4 * -(s / t)) * t ^ (1 / 4 : ℝ)) := by ring
    _ ≤ _ := by linarith only [h]

/-- **Fixed-test discrete Nash estimate.** Suppose `m` is nonnegative on a seminormed additive
commutative group and vanishes only at zero. Given positive `C, r` and real `T`, there is a `K > 0`
such that for each initial vector `v` the following holds for all sufficiently small steps
`s > 0`. Suppose `R` does not increase `m` and for each `w` admits an energy `e ≥ 0` with
`‖R w‖² + s e ≤ ‖w‖²` and `‖R w‖² ≤ C (δ² e + m(R w)² / δ³)` for all `0 < δ ≤ r`.
For `n s ≤ T`, the norm of iterate `n > 0` is at most `K m(v) (n s)^(-3/4)`, and
`s` times the sum of the norms of iterates 1 through `n` is at most `4 K T^(1/4) m(v)`,
also for the empty sum. The step threshold may depend on `v`, but is uniform in `R`. -/
public theorem exists_iterate_bound {E : Type*} [SeminormedAddCommGroup E] (m : E → ℝ)
    (hm : ∀ v, 0 ≤ m v) (hpos : ∀ v, m v = 0 → v = 0)
    (T : ℝ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : E, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ R : E → E, (∀ w, m (R w) ≤ m w ∧ ∃ e : ℝ, 0 ≤ e ∧ ‖R w‖ ^ 2 + s * e ≤ ‖w‖ ^ 2 ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ r → ‖R w‖ ^ 2 ≤ C * (δ ^ 2 * e + m (R w) ^ 2 / δ ^ 3)) →
      ∀ n : ℕ, n * s ≤ T → (0 < n → ‖R^[n] v‖ ≤ K * m v * (n * s) ^ (-(3 / 4) : ℝ)) ∧
        s * ∑ j ∈ Finset.range n, ‖R^[j + 1] v‖ ≤ 4 * K * T ^ (1 / 4 : ℝ) * m v := by
  let D := max (√(12 * C)) (√T / r)
  have hD : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hD' : 12 * C ≤ D ^ 2 := (Real.sqrt_le_left hD.le).mp (le_max_left _ _)
  have hT' : √T ≤ r * D := (div_le_iff₀' hr).mp (le_max_right _ _)
  let K := √(2 * C * D ^ 3)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun v => ?_⟩
  have hM := hm v
  -- Start at time s by taking the mesh fine enough for this particular v.
  obtain ⟨s₀, hs₀, hstart⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      √s ^ 3 * ‖v‖ ^ 2 ≤ (K * m v) ^ 2 := by
    rcases hM.eq_or_lt with h | h
    · refine ⟨1, one_pos, fun s _ _ => ?_⟩
      rw [← h, hpos v h.symm]
      simp
    refine ⟨min 1 ((K * m v) ^ 2 / (‖v‖ ^ 2 + 1)), by positivity, fun s hs hs' => ?_⟩
    obtain ⟨hs1, hs2⟩ := le_min_iff.mp hs'
    calc
      _ = s * √s * ‖v‖ ^ 2 := by rw [pow_succ, Real.sq_sqrt hs.le]
      _ ≤ s * 1 * (‖v‖ ^ 2 + 1) := by
        gcongr
        · exact Real.sqrt_le_one.mpr hs1
        · linarith
      _ ≤ _ := by rw [mul_one]; exact (le_div_iff₀ (by positivity)).mp hs2
  refine ⟨s₀, hs₀, fun s hs hs' R hR => ?_⟩
  have mass (n : ℕ) : m (R^[n] v) ≤ m v := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hR _).1.trans ih
  have weighted (n : ℕ) (ht : n * s ≤ T) :
      √(n * s) ^ 3 * ‖R^[n] v‖ ^ 2 ≤ (K * m v) ^ 2 := by
    induction n with
    | zero => simp [sq_nonneg]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hmon, e, he, hdrop, hscale⟩ := hR (R^[n] v)
      by_cases hn : n = 0
      · subst n
        simp only [zero_add, Nat.cast_one, one_mul, Function.iterate_zero_apply]
          at hdrop ⊢
        exact (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hs.le he])
          (by positivity)).trans (hstart s hs hs')
      have ht' : (n.succ : ℝ) * s = n * s + s := by push_cast; ring
      have hu : s ≤ n * s :=
        le_mul_of_one_le_left hs.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      exact propagate hs hu ht' (sq_nonneg _) (sq_nonneg _) he hdrop
        (rescale hC hD (by positivity) hD' ((Real.sqrt_le_sqrt ht).trans hT') he (hm _)
          (hmon.trans (mass n)) hscale) (ih (by linarith))
  have point (n : ℕ) (ht : n * s ≤ T) (hn : 0 < n) :
      ‖R^[n] v‖ ≤ K * m v * (n * s) ^ (-(3 / 4) : ℝ) :=
    norm_bound (by positivity) (norm_nonneg _) (by positivity) (weighted n ht)
  intro n ht
  refine ⟨point n ht, ?_⟩
  let f (j : ℕ) := (j * s) ^ (1 / 4 : ℝ)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range n, K * m v * 4 * (f (j + 1) - f j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
      have hu : ((j + 1 : ℕ) : ℝ) * s ≤ T := le_trans (by gcongr) ht
      have heq : ((j + 1 : ℕ) : ℝ) * s - s = j * s := by push_cast; ring
      have hq := quarter_step hs (show s ≤ ((j + 1 : ℕ) : ℝ) * s by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs.le])
      rw [heq] at hq
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (point (j + 1) hu (Nat.succ_pos j)) hs.le,
        mul_le_mul_of_nonneg_left hq (mul_nonneg hK.le hM)]
    _ = K * m v * 4 * f n := by
      rw [← Finset.mul_sum, Finset.sum_range_sub, show f 0 = 0 by norm_num [f], sub_zero]
    _ ≤ K * m v * 4 * T ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht (by norm_num))
        (by positivity)
    _ = _ := by ring

end NashIteration
