/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneCount

/-!
# Counting primitive points that admit an integer partner with small positive Gram determinant
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

variable {n : ℕ}

private lemma reduced_G_ge {u w : Fin (n + 1) → ℤ} (huw : ‖iv u‖ ≤ ‖iv w‖)
    (hred : |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2) :
    3 / 4 * (‖iv u‖ ^ 2 * ‖iv w‖ ^ 2) ≤ G (iv u) (iv w) := by
  have h2 : ⟪iv u, iv w⟫ ^ 2 ≤ (‖iv u‖ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have h3 : ‖iv u‖ ^ 2 ≤ ‖iv w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huw 2
  simp only [G, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖iv u‖), mul_le_mul_of_nonneg_left h3 (sq_nonneg (‖iv u‖))]

private lemma reduced_norm_ge {u w : Fin (n + 1) → ℤ} (huw : ‖iv u‖ ≤ ‖iv w‖)
    (hred : |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2) (a b : ℝ) :
    (a ^ 2 * ‖iv u‖ ^ 2 + b ^ 2 * ‖iv w‖ ^ 2) / 2 ≤ ‖a • iv u + b • iv w‖ ^ 2 := by
  have e : ⟪a • iv u + b • iv w, a • iv u + b • iv w⟫ =
      a ^ 2 * ‖iv u‖ ^ 2 + 2 * a * b * ⟪iv u, iv w⟫ + b ^ 2 * ‖iv w‖ ^ 2 := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (iv u) (iv w)]
    ring
  rw [← real_inner_self_eq_norm_sq (a • iv u + b • iv w), e]
  have h3 : ‖iv u‖ ^ 2 ≤ ‖iv w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huw 2
  have hab : |2 * a * b * ⟪iv u, iv w⟫| ≤ (a ^ 2 + b ^ 2) * (‖iv u‖ ^ 2 / 2) := by
    rw [abs_mul]
    have h1 : |2 * a * b| ≤ a ^ 2 + b ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    exact mul_le_mul h1 hred (abs_nonneg _) (by positivity)
  have hab' := (abs_le.mp hab).1
  have hb3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  nlinarith [hab', hb3]

open Classical in
/-- For `n ≥ 2`, there is a constant `C > 0` such that, whenever `1 ≤ D ≤ B`, at most `C B² D^n`
primitive integer points `x` of norm at most `B` admit an integer vector `z` with
`0 < G (iv x) (iv z) ≤ D²`. -/
theorem card_near_planes (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 1 ≤ D → D ≤ B →
    (((ballPts (n := n) B).filter fun x => Prim x ∧
      ∃ z : Fin (n + 1) → ℤ, 0 < G (iv x) (iv z) ∧ G (iv x) (iv z) ≤ D ^ 2).card : ℝ) ≤
      C * B ^ 2 * D ^ n := by
  have hcH := cH_pos (n := n)
  refine ⟨25 * (8 * cH n * 2 ^ (n - 1) * (2 ^ n * 5 ^ (n + 1) * 2)), by positivity,
    fun B D hD hDB => ?_⟩
  have hB : 1 ≤ B := hD.trans hDB
  have hB0 : 0 < B := by linarith
  set U := √(2 * D)
  have hU1 : 1 ≤ U := Real.one_le_sqrt.mpr (by linarith)
  have hUsq : U ^ 2 = 2 * D := Real.sq_sqrt (by linarith)
  set X := (ballPts (n := n) B).filter fun x => Prim x ∧
      ∃ z : Fin (n + 1) → ℤ, 0 < G (iv x) (iv z) ∧ G (iv x) (iv z) ≤ D ^ 2
  set cond : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ) → Prop := fun u w =>
    Prim u ∧ ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2 ∧ ‖iv u‖ * ‖iv w‖ ≤ 2 * D
  set P := ((ballPts (n := n) U) ×ˢ (ballPts (n := n) (2 * D))).filter fun p => cond p.1 p.2
  set mA : (Fin (n + 1) → ℤ) → ℤ := fun v => ⌊√2 * B / ‖iv v‖⌋
  set box : ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) → Finset (ℤ × ℤ) := fun p =>
    Finset.Icc (-mA p.1) (mA p.1) ×ˢ Finset.Icc (-mA p.2) (mA p.2)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsub : X ⊆ P.biUnion fun p => (box p).image fun ab => ab.1 • p.1 + ab.2 • p.2 := by
    intro x hx
    obtain ⟨hxB, -, z, hz1, hz2⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, w, hprim, huw, hred, hgpos, hgle, a, b, hxab⟩ := reduced_pair hz1
    have hu1 := one_le_norm_iv (prim_ne hprim)
    have hG := reduced_G_ge huw hred
    have huw2 : ‖iv u‖ * ‖iv w‖ ≤ 2 * D := by
      have h1 : (‖iv u‖ * ‖iv w‖) ^ 2 ≤ (2 * D) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : 2 ≠ 0)).mp h1
    have hw2 : ‖iv w‖ ≤ 2 * D := by nlinarith [norm_nonneg (iv w)]
    have hu2 : ‖iv u‖ ≤ U := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    refine Finset.mem_biUnion.mpr ⟨(u, w), ?_, Finset.mem_image.mpr ⟨(a, b), ?_, hxab.symm⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_ballPts.mpr hu2,
        mem_ballPts.mpr hw2⟩, hprim, huw, hred, huw2⟩
    · have hxn := reduced_norm_ge huw hred a b
      rw [← iv_comb, ← hxab] at hxn
      have hxB' : ‖iv x‖ ≤ B := mem_ballPts.mp hxB
      have hx2 : ‖iv x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxB' 2
      have hw1 : 1 ≤ ‖iv w‖ := hu1.trans huw
      have hbox : ∀ (c : ℤ) (v : Fin (n + 1) → ℤ), 1 ≤ ‖iv v‖ →
          (c : ℝ) ^ 2 * ‖iv v‖ ^ 2 ≤ 2 * B ^ 2 → c ∈ Finset.Icc (-mA v) (mA v) := by
        intro c v hv hc
        have hv0 : 0 < ‖iv v‖ := by linarith
        have habs : |(c : ℝ)| ≤ √2 * B / ‖iv v‖ := by
          rw [le_div_iff₀ hv0]
          have h1 : (|(c : ℝ)| * ‖iv v‖) ^ 2 ≤ (√2 * B) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; linarith
          exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp h1
        rw [abs_le] at habs
        rw [Finset.mem_Icc]
        constructor
        · have h1 : ((-c : ℤ) : ℝ) ≤ √2 * B / ‖iv v‖ := by rw [Int.cast_neg]; linarith
          have : -c ≤ mA v := Int.le_floor.mpr h1
          omega
        · exact Int.le_floor.mpr habs.2
      refine Finset.mem_product.mpr ⟨hbox a u hu1 ?_, hbox b w hw1 ?_⟩
      · nlinarith [mul_nonneg (sq_nonneg (b : ℝ)) (sq_nonneg ‖iv w‖)]
      · nlinarith [mul_nonneg (sq_nonneg (a : ℝ)) (sq_nonneg ‖iv u‖)]
  -- the count of each box
  have hboxcard : ∀ p ∈ P, ((box p).card : ℝ) ≤ 25 * B ^ 2 / (‖iv p.1‖ * ‖iv p.2‖) := by
    intro p hp
    obtain ⟨hpm, hprim, huw, -, huw2⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hw⟩ := Finset.mem_product.mp hpm
    have hu1 := one_le_norm_iv (prim_ne hprim)
    have hw1 : 1 ≤ ‖iv p.2‖ := hu1.trans huw
    have hw2 : ‖iv p.2‖ ≤ 2 * B := by linarith [mem_ballPts.mp hw]
    have hone : ∀ v : Fin (n + 1) → ℤ, 1 ≤ ‖iv v‖ → ‖iv v‖ ≤ 2 * B →
        (((Finset.Icc (-mA v) (mA v)).card : ℕ) : ℝ) ≤ 5 * B / ‖iv v‖ := by
      intro v hv hvB
      have hv0 : 0 < ‖iv v‖ := by linarith
      have hm0 : 0 ≤ mA v := Int.floor_nonneg.mpr (by positivity)
      rw [Int.card_Icc]
      have e : (((mA v + 1 - -mA v).toNat : ℕ) : ℝ) = 2 * mA v + 1 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      rw [e]
      have h1 : (mA v : ℝ) ≤ √2 * B / ‖iv v‖ := Int.floor_le _
      have h2 : √2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : 1 ≤ 2 * B / ‖iv v‖ := by rw [le_div_iff₀ hv0]; linarith
      have h4 : √2 * B / ‖iv v‖ ≤ 3 / 2 * B / ‖iv v‖ := by gcongr
      have h5 : 3 / 2 * B / ‖iv v‖ + (3 / 2 * B / ‖iv v‖) + 2 * B / ‖iv v‖ = 5 * B / ‖iv v‖ := by
        field_simp; ring
      linarith
    simp only [box]
    rw [Finset.card_product, Nat.cast_mul]
    calc (((Finset.Icc (-mA p.1) (mA p.1)).card : ℕ) : ℝ) *
          (((Finset.Icc (-mA p.2) (mA p.2)).card : ℕ) : ℝ) ≤
        (5 * B / ‖iv p.1‖) * (5 * B / ‖iv p.2‖) := by
          apply mul_le_mul (hone p.1 hu1 (huw.trans hw2)) (hone p.2 hw1 hw2)
            (Nat.cast_nonneg _) (by positivity)
      _ = 25 * B ^ 2 / (‖iv p.1‖ * ‖iv p.2‖) := by field_simp; ring
  -- the sum over pairs
  have hpair : ∑ p ∈ P, 25 * B ^ 2 / (‖iv p.1‖ * ‖iv p.2‖) ≤
      ∑ u ∈ (ballPts (n := n) U).filter (fun u => u ≠ 0),
        25 * B ^ 2 * (8 * cH n * (2 * D) ^ (n - 1)) * (1 / ‖iv u‖ ^ (n - 1)) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hpu : Prim u
    · have hu0 := prim_ne hpu
      have hu1 := one_le_norm_iv hu0
      have hU0 : 0 < ‖iv u‖ := by linarith
      have hu2 : ‖iv u‖ ^ 2 ≤ 2 * D := by
        rw [← hUsq]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_ballPts.mp hu) 2
      have hW : ‖iv u‖ ≤ 2 * D / ‖iv u‖ := by rw [le_div_iff₀ hU0]; nlinarith
      rw [ite_eq_left hu0]
      have hinner : ∑ w ∈ ballPts (n := n) (2 * D),
          (if cond (u, w).1 (u, w).2 then 25 * B ^ 2 / (‖iv (u, w).1‖ * ‖iv (u, w).2‖) else 0) ≤
          25 * B ^ 2 / ‖iv u‖ * ∑ w ∈ (ballPts (n := n) (2 * D / ‖iv u‖)).filter
            (fun w => ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2), 1 / ‖iv w‖ := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hsub2 : (ballPts (n := n) (2 * D)).filter (fun w => cond (u, w).1 (u, w).2) ⊆
            (ballPts (n := n) (2 * D / ‖iv u‖)).filter
              (fun w => ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2) := by
          intro w hw
          obtain ⟨-, -, huw, hred, huw2⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨mem_ballPts.mpr ?_, huw, hred⟩
          rw [le_div_iff₀ hU0]; linarith
        calc ∑ w ∈ (ballPts (n := n) (2 * D)).filter (fun w => cond (u, w).1 (u, w).2),
              25 * B ^ 2 / (‖iv (u, w).1‖ * ‖iv (u, w).2‖)
            = ∑ w ∈ (ballPts (n := n) (2 * D)).filter (fun w => cond (u, w).1 (u, w).2),
              25 * B ^ 2 / ‖iv u‖ * (1 / ‖iv w‖) :=
              Finset.sum_congr rfl fun w _ => by simp only; field_simp
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun w _ _ => by positivity)
      refine hinner.trans ?_
      have hsw := sum_w_le hpu hn hW
      calc 25 * B ^ 2 / ‖iv u‖ * ∑ w ∈ (ballPts (n := n) (2 * D / ‖iv u‖)).filter
            (fun w => ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2), 1 / ‖iv w‖ ≤
          25 * B ^ 2 / ‖iv u‖ * (8 * cH n * (2 * D / ‖iv u‖) ^ (n - 1) * ‖iv u‖) := by
            gcongr
        _ = 25 * B ^ 2 * (8 * cH n * (2 * D) ^ (n - 1)) * (1 / ‖iv u‖ ^ (n - 1)) := by
            rw [div_pow]; field_simp
    · have hzero : ∑ w ∈ ballPts (n := n) (2 * D),
          (if cond (u, w).1 (u, w).2 then 25 * B ^ 2 / (‖iv (u, w).1‖ * ‖iv (u, w).2‖)
            else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hpu h.1
      rw [hzero]
      split_ifs
      · positivity
      · exact le_rfl
  have hsu := sum_u_le (n := n) hn hU1
  have hK : 0 ≤ 25 * B ^ 2 * (8 * cH n * (2 * D) ^ (n - 1)) := by positivity
  calc (X.card : ℝ) ≤ ((P.biUnion fun p => (box p).image fun ab => ab.1 • p.1 + ab.2 • p.2).card :
        ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (((box p).image fun ab => ab.1 • p.1 + ab.2 • p.2).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, ((box p).card : ℝ) := by
        gcongr with p hp; exact_mod_cast Finset.card_image_le
    _ ≤ ∑ p ∈ P, 25 * B ^ 2 / (‖iv p.1‖ * ‖iv p.2‖) := Finset.sum_le_sum hboxcard
    _ ≤ _ := hpair
    _ = 25 * B ^ 2 * (8 * cH n * (2 * D) ^ (n - 1)) *
        ∑ u ∈ (ballPts (n := n) U).filter (fun u => u ≠ 0), 1 / ‖iv u‖ ^ (n - 1) := by
        rw [Finset.mul_sum]
    _ ≤ 25 * B ^ 2 * (8 * cH n * (2 * D) ^ (n - 1)) * (2 ^ n * 5 ^ (n + 1) * U ^ 2) := by
        gcongr
    _ = 25 * (8 * cH n * 2 ^ (n - 1) * (2 ^ n * 5 ^ (n + 1) * 2)) * B ^ 2 * D ^ n := by
        rw [hUsq]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_pow, pow_succ D k]
        ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
