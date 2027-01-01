/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.DiscreteEnergy
import Mathlib.Tactic.Linarith

/-!
# Joining discrete competitors

Given two positive attainable bounds and a slightly larger total,
allocate each piece a fraction of the steps at least its bound divided
by the total. For large chains the spare fraction absorbs rounding.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

private theorem split_steps {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : r + s < b)
    (K : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∃ i j : ℕ, i + j = n ∧ K ≤ i ∧ K ≤ j ∧
      n * r ≤ i * b ∧ n * s ≤ j * b := by
  have bp : 0 < b := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (K * b / r) (max (K * b / s) (b / (b - (r + s)))))
  refine (Filter.eventually_ge_atTop N).mono fun n hn => ?_
  have hm := hN.trans_le (Nat.cast_le.mpr hn)
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hr, div_lt_iff₀ hs,
    div_lt_iff₀ (sub_pos.mpr hb)] at hm
  let i := ⌈n * r / b⌉₊
  have hi : n * r ≤ i * b := (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have hi' : (i : ℝ) * b < n * r + b := by
    have h : (i : ℝ) < n * r / b + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ bp).mp (show (i : ℝ) - 1 < n * r / b by linarith)]
  have hj : n * s ≤ ((n : ℝ) - i) * b := by linarith [hm.2.2]
  have hki : (K : ℝ) < i := lt_of_mul_lt_mul_right (hm.1.trans_le hi) bp.le
  have hkj : (K : ℝ) < (n : ℝ) - i := lt_of_mul_lt_mul_right (hm.2.1.trans_le hj) bp.le
  have hin : i ≤ n := by exact_mod_cast (show (i : ℝ) ≤ n by linarith)
  rw [← Nat.cast_sub hin] at hj hkj
  exact ⟨i, n-i, Nat.add_sub_of_le hin, by exact_mod_cast hki.le, by exact_mod_cast hkj.le, hi, hj⟩

private theorem join_action (X Y : ℕ → V) (i j : ℕ) (he : X i = Y 0) :
    ∃ Z : ℕ → V, Z 0 = X 0 ∧ Z (i + j) = Y j ∧
      G.action Z (i + j) = G.action X i + G.action Y j := by
  let Z := fun k => if k ≤ i then X k else Y (k - i)
  have hl (k : ℕ) (hk : k ≤ i) : Z k = X k := ite_eq_left hk
  have ht (k : ℕ) : Z (i + k) = Y k := by
    cases k <;> simp [Z, he]
  refine ⟨Z, hl 0 (Nat.zero_le _), ht j, ?_⟩
  unfold action
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hl k hk'.le, hl (k+1) hk']
  · simp only [add_assoc, ht]

private theorem scale_piece {r a b : ℝ} {n i : ℕ} (hr : 0 < r) (hb : 0 < b)
    (h : n * r ≤ i * b) (ha : i * a ≤ r ^ 2) : n * a ≤ b * r := by
  by_cases h' : 0 ≤ a
  · apply le_of_mul_le_mul_right _ hr
    nlinarith only [mul_le_mul_of_nonneg_right h h', mul_le_mul_of_nonneg_left ha hb.le]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h')).trans (by positivity)

variable {G} {x y z : V} {r s b : ℝ}

private theorem join_bound (hr : G.Admits x y r) (hs : G.Admits y z s) (hb : r + s < b) :
    G.Admits x z b := by
  obtain ⟨hr, hr'⟩ := hr
  obtain ⟨hs, hs'⟩ := hs
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hr'.and hs')
  have bp : 0 < b := by linarith
  refine ⟨bp, (split_steps hr hs hb K).mono ?_⟩
  rintro n ⟨i, j, rfl, hi, hj, ri, sj⟩
  obtain ⟨X, hX, ex, ax⟩ := (hK i hi).1
  obtain ⟨Y, hY, ey, ay⟩ := (hK j hj).2
  obtain ⟨Z, hZ, ez, az⟩ := G.join_action X Y i j (ex.trans hY.symm)
  refine ⟨Z, hZ.trans hX, ez.trans ey, ?_⟩
  rw [az, mul_add]
  exact (add_le_add (scale_piece hr bp ri ax) (scale_piece hs bp sj ay)).trans
    (by rw [← mul_add, pow_two]; exact mul_le_mul_of_nonneg_left hb.le bp.le)

/-- Every strict upper bound on the distance is attainable. -/
public theorem admits_of_lt (h : G.distance x y < r) : G.Admits x y r := by
  obtain ⟨a, ha, har⟩ := exists_lt_of_csInf_lt (G.admits_nonempty x y) h
  change G.Admits x y a at ha
  refine ⟨ha.1.trans har, ha.2.mono ?_⟩
  rintro n ⟨X, hX, eX, ax⟩
  exact ⟨X, hX, eX, ax.trans (pow_le_pow_left₀ ha.1.le har.le 2)⟩

/-- The triangle inequality for the distance defined by discrete energy. -/
public theorem distance_triangle (G : SmoothMetric V) (x y z : V) :
    G.distance x z ≤ G.distance x y + G.distance y z := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.mpr hb)
  obtain ⟨s, hs, hs'⟩ := exists_between (show G.distance y z < b - r by linarith)
  exact (join_bound (admits_of_lt hr) (admits_of_lt hs) (show r + s < b by linarith)).le

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
