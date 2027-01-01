/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneHyper
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Pack

/-!
# Sums over hyperplanes of the numbers of integer points
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

variable {n : ℕ}

/-- A nonzero integer vector has Euclidean norm at least one. -/
lemma one_le_norm_iv {u : Fin (n + 1) → ℤ} (hu : u ≠ 0) : 1 ≤ ‖iv u‖ := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  have h1 : (1 : ℝ) ≤ |(u i : ℝ)| := by
    have : (1 : ℤ) ≤ |u i| := Int.one_le_abs hi
    rw [← Int.cast_abs]; exact_mod_cast this
  exact h1.trans (abs_le_norm_iv u i)

private lemma ballPts_mono {R R' : ℝ} (h : R ≤ R') : ballPts (n := n) R ⊆ ballPts R' :=
  fun _ hy => mem_ballPts.mpr ((mem_ballPts.mp hy).trans h)

variable (n) in
/-- The constant of the hyperplane count. -/
noncomputable def cH : ℝ := 2 * 5 ^ (n + 1) * 9 ^ n * (4 * n + 1) ^ n

/-- The hyperplane counting constant `cH n` is positive. -/
lemma cH_pos : 0 < cH n := by unfold cH; positivity

open Classical in
private lemma card_hyper_le' {u : Fin (n + 1) → ℤ} (hu : Prim u) {R : ℝ} (hR : ‖iv u‖ ≤ R) (t : ℤ) :
    (((ballPts (n := n) R).filter fun w => ∑ i, w i * u i = t).card : ℝ) ≤
      cH n * R ^ n / ‖iv u‖ := by
  have hu1 := one_le_norm_iv (prim_ne hu)
  have hR1 : 1 ≤ R := hu1.trans hR
  set R' := (4 * n + 1) * R
  have hRR' : R ≤ R' := by
    have : (0 : ℝ) ≤ 4 * n * R := by positivity
    simp only [R']; nlinarith
  have hc := card_hyper_le hu (A := R') (by linarith) (by
    simp only [R']; nlinarith [norm_nonneg (iv u)]) t
  have hsub : ((ballPts (n := n) R).filter fun w => ∑ i, w i * u i = t) ⊆
      ((ballPts (n := n) R').filter fun w => ∑ i, w i * u i = t) :=
    Finset.filter_subset_filter _ (ballPts_mono hRR')
  calc (((ballPts (n := n) R).filter fun w => ∑ i, w i * u i = t).card : ℝ) ≤
      (((ballPts (n := n) R').filter fun w => ∑ i, w i * u i = t).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hc
    _ = cH n * R ^ n / ‖iv u‖ := by simp only [R', cH, mul_pow]; ring

open Classical in
/-- For `n ≥ 2`, primitive `u` with `|u| ≤ W` and integer `t`, an upper bound on the sum of `1/|w|`
over integer vectors `w` with `w · u = t` and `|u| ≤ |w| ≤ W`. -/
private lemma sum_slab_le {u : Fin (n + 1) → ℤ} (hu : Prim u) (hn : 2 ≤ n) {W : ℝ} (hW : ‖iv u‖ ≤ W)
    (t : ℤ) :
    ∑ w ∈ (ballPts (n := n) W).filter (fun w => ∑ i, w i * u i = t ∧ ‖iv u‖ ≤ ‖iv w‖),
        1 / ‖iv w‖ ^ 1 ≤ 4 * cH n * W ^ (n - 1) / ‖iv u‖ := by
  have hu1 := one_le_norm_iv (prim_ne hu)
  have hU0 : 0 < ‖iv u‖ := by linarith
  set S := (ballPts (n := n) W).filter (fun w => ∑ i, w i * u i = t ∧ ‖iv u‖ ≤ ‖iv w‖)
  have hd := FanoPack.dyadic_sum_pow S (fun w => ‖iv w‖) (m := ‖iv u‖) (t₀ := W)
    (C := cH n * ‖iv u‖ ^ (n - 1)) hU0 hW (by have := cH_pos (n := n); positivity)
    (k := n) (s := 1) (by omega)
    (fun w hw => ⟨(Finset.mem_filter.mp hw).2.2, mem_ballPts.mp (Finset.mem_filter.mp hw).1⟩)
    (fun τ hτ => by
      have hsub : S.filter (fun w => ‖iv w‖ ≤ τ) ⊆
          (ballPts (n := n) τ).filter fun w => ∑ i, w i * u i = t := by
        intro w hw
        obtain ⟨hwS, hwτ⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨mem_ballPts.mpr hwτ, (Finset.mem_filter.mp hwS).2.1⟩
      have hc := card_hyper_le' hu hτ t
      calc ((S.filter (fun w => ‖iv w‖ ≤ τ)).card : ℝ) ≤
          (((ballPts (n := n) τ).filter fun w => ∑ i, w i * u i = t).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ cH n * τ ^ n / ‖iv u‖ := hc
        _ = cH n * ‖iv u‖ ^ (n - 1) * (τ / ‖iv u‖) ^ n := by
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            rw [div_pow, Nat.add_sub_cancel, pow_succ]; field_simp; ring)
  refine hd.trans (le_of_eq ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hW0 : 0 < W := by linarith
  rw [Nat.add_sub_cancel, div_pow, pow_succ W k]
  field_simp
  ring

open Classical in
/-- For `n ≥ 2` and primitive `u` with `|u| ≤ W`, an upper bound on the sum of `1/|w|` over integer
vectors `w` with `|u| ≤ |w| ≤ W` and `|u · w| ≤ |u|²/2`. -/
lemma sum_w_le {u : Fin (n + 1) → ℤ} (hu : Prim u) (hn : 2 ≤ n) {W : ℝ} (hW : ‖iv u‖ ≤ W) :
    ∑ w ∈ (ballPts (n := n) W).filter
        (fun w => ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2), 1 / ‖iv w‖ ≤
      8 * cH n * W ^ (n - 1) * ‖iv u‖ := by
  have hu1 := one_le_norm_iv (prim_ne hu)
  have hU0 : 0 < ‖iv u‖ := by linarith
  set Sf := (ballPts (n := n) W).filter
    (fun w => ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2)
  set L := ⌊‖iv u‖ ^ 2 / 2⌋
  set T := Finset.Icc (-L) L
  have hmaps : ∀ w ∈ Sf, (∑ i, w i * u i) ∈ T := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2.2
    rw [real_inner_comm, inner_iv_int] at h
    rw [Finset.mem_Icc]
    rw [abs_le] at h
    constructor
    · have h1 : ((-(∑ i, w i * u i) : ℤ) : ℝ) ≤ ‖iv u‖ ^ 2 / 2 := by
        rw [Int.cast_neg]; linarith [h.1]
      have : -(∑ i, w i * u i) ≤ L := Int.le_floor.mpr h1
      omega
    · exact Int.le_floor.mpr h.2
  have hL0 : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  have hT : (T.card : ℝ) ≤ 2 * ‖iv u‖ ^ 2 := by
    rw [Int.card_Icc]
    have e : (((L + 1 - -L).toNat : ℕ) : ℝ) = 2 * L + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [e]
    have : (L : ℝ) ≤ ‖iv u‖ ^ 2 / 2 := Int.floor_le _
    nlinarith
  have hslab : ∀ t ∈ T, ∑ w ∈ Sf.filter (fun w => ∑ i, w i * u i = t), 1 / ‖iv w‖ ≤
      4 * cH n * W ^ (n - 1) / ‖iv u‖ := by
    intro t _
    refine le_trans ?_ (sum_slab_le hu hn hW t)
    have hsub : Sf.filter (fun w => ∑ i, w i * u i = t) ⊆
        (ballPts (n := n) W).filter (fun w => ∑ i, w i * u i = t ∧ ‖iv u‖ ≤ ‖iv w‖) := by
      intro w hw
      obtain ⟨hwS, hwt⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwB, hw1, -⟩ := Finset.mem_filter.mp hwS
      exact Finset.mem_filter.mpr ⟨hwB, hwt, hw1⟩
    calc ∑ w ∈ Sf.filter (fun w => ∑ i, w i * u i = t), 1 / ‖iv w‖ ≤
        ∑ w ∈ (ballPts (n := n) W).filter (fun w => ∑ i, w i * u i = t ∧ ‖iv u‖ ≤ ‖iv w‖),
          1 / ‖iv w‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => by positivity)
      _ = _ := Finset.sum_congr rfl fun w _ => by rw [pow_one]
  calc ∑ w ∈ Sf, 1 / ‖iv w‖ = ∑ t ∈ T, ∑ w ∈ Sf.filter (fun w => ∑ i, w i * u i = t),
        1 / ‖iv w‖ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _t ∈ T, 4 * cH n * W ^ (n - 1) / ‖iv u‖ := Finset.sum_le_sum hslab
    _ = T.card * (4 * cH n * W ^ (n - 1) / ‖iv u‖) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ‖iv u‖ ^ 2 * (4 * cH n * W ^ (n - 1) / ‖iv u‖) := by
        gcongr
        have := cH_pos (n := n)
        have : 0 ≤ W := by linarith
        positivity
    _ = 8 * cH n * W ^ (n - 1) * ‖iv u‖ := by field_simp; ring

open Classical in
/-- For `n ≥ 2` and `U ≥ 1`, an upper bound on the sum of `1/|u|^(n-1)` over nonzero integer vectors
of norm at most `U`. -/
lemma sum_u_le (hn : 2 ≤ n) {U : ℝ} (hU : 1 ≤ U) :
    ∑ u ∈ (ballPts (n := n) U).filter (fun u => u ≠ 0), 1 / ‖iv u‖ ^ (n - 1) ≤
      2 ^ n * 5 ^ (n + 1) * U ^ 2 := by
  set S := (ballPts (n := n) U).filter (fun u => u ≠ 0)
  have hd := FanoPack.dyadic_sum_pow S (fun u => ‖iv u‖) (m := 1) (t₀ := U)
    (C := 5 ^ (n + 1)) one_pos hU (by positivity) (k := n + 1) (s := n - 1) (by omega)
    (fun u hu => ⟨one_le_norm_iv (Finset.mem_filter.mp hu).2,
      mem_ballPts.mp (Finset.mem_filter.mp hu).1⟩)
    (fun τ hτ => by
      have hsub : S.filter (fun u => ‖iv u‖ ≤ τ) ⊆ ballPts (n := n) τ := fun u hu =>
        mem_ballPts.mpr (Finset.mem_filter.mp hu).2
      calc ((S.filter (fun u => ‖iv u‖ ≤ τ)).card : ℝ) ≤ ((ballPts (n := n) τ).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (5 * τ) ^ (n + 1) := card_ballPts_le hτ
        _ = 5 ^ (n + 1) * (τ / 1) ^ (n + 1) := by rw [div_one, mul_pow])
  refine hd.trans (le_of_eq ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hU0 : 0 < U := by linarith
  rw [Nat.add_sub_cancel, div_one]
  field_simp
  ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
