/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneBasic

/-!
# Reduced pairs of integer vectors representing a given point
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

variable {n : ℕ}

/-- Membership of an integer point in the real span of `x` and `z`. -/
private def InPl (x z y : Fin (n + 1) → ℤ) : Prop := ∃ α β : ℝ, iv y = α • iv x + β • iv z

private lemma inPl_comb {x z u w : Fin (n + 1) → ℤ} (hu : InPl x z u) (hw : InPl x z w) (a b : ℤ) :
    InPl x z (a • u + b • w) := by
  obtain ⟨α, β, hu⟩ := hu
  obtain ⟨γ, δ, hw⟩ := hw
  refine ⟨a * α + b * γ, a * β + b * δ, ?_⟩
  rw [iv_comb, hu, hw]; module

/-- Each coordinate of an integer vector has absolute value at most its Euclidean norm. -/
lemma abs_le_norm_iv (y : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : |(y i : ℝ)| ≤ ‖iv y‖ := by
  simpa only [iv_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (iv y) i

open Classical in
/-- The integer points of norm at most `R`. -/
noncomputable def ballPts (R : ℝ) : Finset (Fin (n + 1) → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-⌈R⌉) ⌈R⌉).filter fun y => ‖iv y‖ ≤ R

/-- Membership in `ballPts R` means that the embedded vector has norm at most `R`. -/
lemma mem_ballPts {R : ℝ} {y : Fin (n + 1) → ℤ} : y ∈ ballPts R ↔ ‖iv y‖ ≤ R := by
  classical
  simp only [ballPts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i
  have h1 := (abs_le_norm_iv y i).trans h
  rw [abs_le] at h1
  constructor
  · have : -(y i) ≤ ⌈R⌉ := by
      have : (-(y i) : ℝ) ≤ ⌈R⌉ := by linarith [Int.le_ceil R]
      exact_mod_cast this
    omega
  · exact_mod_cast h1.2.trans (Int.le_ceil R)

private lemma G_smul_smul (p : EuclideanSpace ℝ (Fin (n + 1))) (c₁ c₂ : ℝ) :
    G (c₁ • p) (c₂ • p) = 0 := by
  simp only [G, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

private lemma G_zero_right (p : EuclideanSpace ℝ (Fin (n + 1))) : G p 0 = 0 := by simp [G]

/-- If `G (iv x) (iv z) > 0`, there is a pair of integer vectors `u,w` with `u` primitive,
`|u| ≤ |w|`, `|u · w| ≤ |u|²/2` and `0 < G (iv u) (iv w) ≤ G (iv x) (iv z)` such that `x` is an
integer linear combination of `u,w`. -/
theorem reduced_pair {x z : Fin (n + 1) → ℤ} (hg : 0 < G (iv x) (iv z)) :
    ∃ u w : Fin (n + 1) → ℤ, Prim u ∧ ‖iv u‖ ≤ ‖iv w‖ ∧ |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2 ∧
      0 < G (iv u) (iv w) ∧ G (iv u) (iv w) ≤ G (iv x) (iv z) ∧
      ∃ a b : ℤ, x = a • u + b • w := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [iv_zero] at hg; simp [G] at hg
  set T₁ := (ballPts (n := n) ‖iv x‖).filter fun y => y ≠ 0 ∧ InPl x z y
  have hxT : x ∈ T₁ := Finset.mem_filter.mpr ⟨mem_ballPts.mpr le_rfl, hx0, 1, 0, by simp⟩
  obtain ⟨u, huT, humin⟩ := T₁.exists_min_image (fun y => ‖iv y‖) ⟨x, hxT⟩
  obtain ⟨-, hu0, huP⟩ := Finset.mem_filter.mp huT
  have humin' : ∀ y, y ≠ 0 → InPl x z y → ‖iv u‖ ≤ ‖iv y‖ := by
    intro y hy hyP
    by_cases hyR : ‖iv y‖ ≤ ‖iv x‖
    · exact humin y (Finset.mem_filter.mpr ⟨mem_ballPts.mpr hyR, hy, hyP⟩)
    · push Not at hyR
      exact (humin x hxT).trans hyR.le
  have hU0 : iv u ≠ 0 := fun h => hu0 (iv_eq_zero.mp h)
  -- the second vector
  have hne2 : 0 < G (iv u) (iv x) ∨ 0 < G (iv u) (iv z) := by
    by_contra h
    push Not at h
    have h1 : G (iv u) (iv x) = 0 := le_antisymm h.1 (G_nonneg _ _)
    have h2 : G (iv u) (iv z) = 0 := le_antisymm h.2 (G_nonneg _ _)
    have ex := eq_smul_of_G_eq_zero hU0 h1
    have ez := eq_smul_of_G_eq_zero hU0 h2
    have : G (iv x) (iv z) = 0 := by rw [ex, ez, G_smul_smul]
    linarith
  set R₂ := max ‖iv x‖ ‖iv z‖
  set T₂ := (ballPts (n := n) R₂).filter fun y => InPl x z y ∧ 0 < G (iv u) (iv y)
  have hT₂ : T₂.Nonempty := by
    rcases hne2 with h | h
    · exact ⟨x, Finset.mem_filter.mpr ⟨mem_ballPts.mpr (le_max_left _ _), ⟨1, 0, by simp⟩, h⟩⟩
    · exact ⟨z, Finset.mem_filter.mpr ⟨mem_ballPts.mpr (le_max_right _ _), ⟨0, 1, by simp⟩, h⟩⟩
  obtain ⟨w, hwT, hwmin⟩ := T₂.exists_min_image (fun y => ‖iv y‖) hT₂
  obtain ⟨hwR, hwP, hgw⟩ := Finset.mem_filter.mp hwT
  have hwmin' : ∀ y, InPl x z y → 0 < G (iv u) (iv y) → ‖iv w‖ ≤ ‖iv y‖ := by
    intro y hyP hy
    by_cases hyR : ‖iv y‖ ≤ R₂
    · exact hwmin y (Finset.mem_filter.mpr ⟨mem_ballPts.mpr hyR, hyP, hy⟩)
    · push Not at hyR
      exact (mem_ballPts.mp hwR).trans hyR.le
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [iv_zero, G_zero_right] at hgw; exact lt_irrefl _ hgw
  -- primitivity of `u`
  have hprim : Prim u := by
    intro k hk
    obtain ⟨u', hu'⟩ : ∃ u' : Fin (n + 1) → ℤ, u = k • u' :=
      ⟨fun i => (hk i).choose, funext fun i => by simpa using (hk i).choose_spec⟩
    have hk0 : k ≠ 0 := by rintro rfl; apply hu0; rw [hu']; simp
    have hu'0 : u' ≠ 0 := by rintro rfl; apply hu0; rw [hu']; simp
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hu'P : InPl x z u' := by
      obtain ⟨α, β, h⟩ := huP
      refine ⟨α / k, β / k, ?_⟩
      have e : iv u = (k : ℝ) • iv u' := by rw [hu', iv_smul]
      rw [e] at h
      calc iv u' = (k : ℝ)⁻¹ • ((k : ℝ) • iv u') := by
            rw [smul_smul, inv_mul_cancel₀ hk', one_smul]
        _ = (α / k) • iv x + (β / k) • iv z := by rw [h]; module
    have hle := humin' u' hu'0 hu'P
    rw [hu', iv_smul, norm_smul, Real.norm_eq_abs] at hle
    have hpos : 0 < ‖iv u'‖ := norm_pos_iff.mpr fun h => hu'0 (iv_eq_zero.mp h)
    have hk1 : |(k : ℝ)| ≤ 1 := by
      by_contra hk1; push Not at hk1; nlinarith
    rw [Int.isUnit_iff]
    have h1 : |k| ≤ 1 := by exact_mod_cast hk1
    have h2 : 0 < |k| := abs_pos.mpr hk0
    rcases abs_eq (show (0 : ℤ) ≤ 1 by norm_num) |>.mp (by omega : |k| = 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have huw : ‖iv u‖ ≤ ‖iv w‖ := humin' w hw0 hwP
  -- size reduction
  have hgcomb : ∀ c : ℤ, G (iv u) (iv (c • u + (1 : ℤ) • w)) = G (iv u) (iv w) := by
    intro c
    rw [iv_comb]
    have h := G_comb (iv u) (iv w) 1 0 c 1
    simp only [one_smul, zero_smul, add_zero] at h
    push_cast
    rw [one_smul, h]; ring
  have hred : |⟪iv u, iv w⟫| ≤ ‖iv u‖ ^ 2 / 2 := by
    have h1 := hwmin' ((1 : ℤ) • u + (1 : ℤ) • w) (inPl_comb huP hwP 1 1)
      (by rw [hgcomb 1]; exact hgw)
    have h2 := hwmin' ((-1 : ℤ) • u + (1 : ℤ) • w) (inPl_comb huP hwP (-1) 1)
      (by rw [hgcomb (-1)]; exact hgw)
    rw [iv_comb] at h1 h2
    have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at s1 s2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (iv u) (iv w)] at s1 s2
    rw [← real_inner_self_eq_norm_sq, abs_le]
    push_cast at s1 s2
    constructor <;> nlinarith
  -- every point of the plane is an integral combination of `u` and `w`
  have hcomb : ∀ y, InPl x z y → ∃ a b : ℤ, y = a • u + b • w := by
    intro y hyP
    obtain ⟨α, β, hy⟩ := hyP
    obtain ⟨a₁, b₁, hu⟩ := huP
    obtain ⟨a₂, b₂, hw⟩ := hwP
    set D := a₁ * b₂ - b₁ * a₂ with hDdef
    have hD : D ≠ 0 := by
      intro h0
      have := G_comb (iv x) (iv z) a₁ b₁ a₂ b₂
      rw [← hu, ← hw, ← hDdef, h0] at this
      rw [this] at hgw; simp at hgw
    have hDx : D • iv x = b₂ • iv u - b₁ • iv w := by rw [hu, hw]; module
    have hDz : D • iv z = a₁ • iv w - a₂ • iv u := by rw [hu, hw]; module
    set γ := (α * b₂ - β * a₂) / D
    set δ := (β * a₁ - α * b₁) / D
    have hDy : D • iv y = (α * b₂ - β * a₂) • iv u + (β * a₁ - α * b₁) • iv w := by
      calc D • iv y = α • (D • iv x) + β • (D • iv z) := by rw [hy]; module
        _ = _ := by rw [hDx, hDz]; module
    have hY : iv y = γ • iv u + δ • iv w := by
      calc iv y = D⁻¹ • (D • iv y) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
        _ = γ • iv u + δ • iv w := by rw [hDy]; simp only [γ, δ]; module
    set a := round γ
    set b := round δ
    have hga : |γ - a| ≤ 1 / 2 := abs_sub_round γ
    have hdb : |δ - b| ≤ 1 / 2 := abs_sub_round δ
    set y₂ := y + (-a) • u + (-b) • w
    have hy₂ : iv y₂ = (γ - a) • iv u + (δ - b) • iv w := by
      simp only [y₂, iv_add, iv_smul, hY]
      push_cast
      module
    have hy₂P : InPl x z y₂ := by
      obtain ⟨c₁, c₂, hc⟩ := inPl_comb (x := x) (z := z) ⟨a₁, b₁, hu⟩ ⟨a₂, b₂, hw⟩ (-a) (-b)
      refine ⟨α + c₁, β + c₂, ?_⟩
      have : iv y₂ = iv y + iv ((-a) • u + (-b) • w) := by
        simp only [y₂, add_assoc, iv_add]
      rw [this, hy, hc]; module
    have hδ : δ = b := by
      by_contra hne
      have hg2 : 0 < G (iv u) (iv y₂) := by
        rw [hy₂]
        have h := G_comb (iv u) (iv w) 1 0 (γ - a) (δ - b)
        simp only [one_smul, zero_smul, add_zero] at h
        rw [h]
        have : (δ - b) ≠ 0 := sub_ne_zero.mpr hne
        have h3 : 0 < (1 * (δ - b) - 0 * (γ - a)) ^ 2 := by
          simp only [one_mul, zero_mul, sub_zero]; positivity
        exact mul_pos h3 hgw
      have hle := hwmin' y₂ hy₂P hg2
      rw [hy₂] at hle
      have s1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at s1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm (iv u) (iv w)] at s1
      have huw2 : ⟪iv u, iv u⟫ ≤ ⟪iv w, iv w⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) huw 2
      have hW0 : 0 < ⟪iv w, iv w⟫ := real_inner_self_pos.mpr fun h => hw0 (iv_eq_zero.mp h)
      rw [← real_inner_self_eq_norm_sq] at hred
      have hga2 : (γ - a) ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hga 2; rw [sq_abs] at this; linarith
      have hdb2 : (δ - b) ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdb 2; rw [sq_abs] at this; linarith
      have hcross : |(γ - a) * (δ - b) * ⟪iv u, iv w⟫| ≤ 1 / 4 * (⟪iv u, iv u⟫ / 2) := by
        rw [abs_mul, abs_mul]
        have h1 : |γ - a| * |δ - b| ≤ 1 / 4 := by
          have := mul_le_mul hga hdb (abs_nonneg _) (by norm_num); linarith
        exact mul_le_mul h1 hred (abs_nonneg _) (by norm_num)
      have hUpos : 0 ≤ ⟪iv u, iv u⟫ := real_inner_self_nonneg
      nlinarith [abs_le.mp hcross, mul_le_mul_of_nonneg_right hga2 hUpos,
        mul_le_mul_of_nonneg_right hdb2 hW0.le]
    have hγ : γ = a := by
      by_contra hne
      have hy₂0 : y₂ ≠ 0 := by
        intro h0
        have : iv y₂ = 0 := by rw [h0, iv_zero]
        rw [hy₂, hδ, sub_self, zero_smul, add_zero] at this
        exact hU0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne))
      have hle := humin' y₂ hy₂0 hy₂P
      rw [hy₂, hδ, sub_self, zero_smul, add_zero, norm_smul, Real.norm_eq_abs] at hle
      have hUn : 0 < ‖iv u‖ := norm_pos_iff.mpr hU0
      nlinarith
    refine ⟨a, b, ?_⟩
    have h0 : iv y₂ = 0 := by rw [hy₂, hγ, hδ, sub_self, sub_self, zero_smul, zero_smul, add_zero]
    have h0' : y₂ = 0 := iv_eq_zero.mp h0
    funext i
    have := congrFun h0' i
    simp only [y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  obtain ⟨a, b, hxab⟩ := hcomb x ⟨1, 0, by simp⟩
  obtain ⟨c, e, hzce⟩ := hcomb z ⟨0, 1, by simp⟩
  refine ⟨u, w, hprim, huw, hred, hgw, ?_, a, b, hxab⟩
  have hge := G_comb (iv u) (iv w) a b c e
  rw [← iv_comb, ← iv_comb, ← hxab, ← hzce] at hge
  have hne : (a * e - b * c : ℤ) ≠ 0 := by
    intro h0
    have : ((a : ℝ) * e - b * c) = 0 := by exact_mod_cast h0
    rw [this] at hge; simp at hge; linarith
  have h1 : (1 : ℝ) ≤ ((a : ℝ) * e - b * c) ^ 2 := by
    have : (1 : ℤ) ≤ (a * e - b * c) ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
    exact_mod_cast this
  rw [hge]; nlinarith

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
