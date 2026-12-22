/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerElliptic
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerNormDet

/-!
# Gram determinants of harmonic functions on word balls

Let `u₁, …, u_D : G → ℝ` and let `Φ_R` send a coefficient vector `a` to the restriction of
`∑ᵢ aᵢ uᵢ` to the word ball `B(1, R)`, viewed in the Euclidean space of functions on `B(1, R)`.
Its norm determinant `t(R) = normDet Φ_R` is the square root of the Gram determinant
`det (∑_{x ∈ B(R)} uᵢ(x) uⱼ(x))ᵢⱼ`. We show that `t` is monotone, that it is bounded by the sup
norms of the `uᵢ` and the growth function, that it is eventually positive when the `uᵢ` are
linearly independent, and that it gains the factor `c ^ (D - |Z|)` from `R` to `4R` at scales where
the elliptic estimate applies with constant `c` and `|Z|` centres. These are the determinant
estimates of B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*,
J. Amer. Math. Soc. 23 (2010), 815–829, §3.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.evalBall`: the map `Φ_R`.
* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.gramDet`: `t(R) = normDet Φ_R`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Group Module

variable {G ι : Type*} [Group G]

/-- The linear map sending a coefficient vector `a` to the restriction of `∑ᵢ aᵢ uᵢ` to the word
ball `B(1, R)`, as a vector of the Euclidean space of real functions on `B(1, R)`. -/
noncomputable def evalBall [Finite ι] (P : Generators G ι) {D : ℕ} (u : Fin D → G → ℝ)
    (R : ℕ) : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (ball P R) where
  toFun a := WithLp.toLp 2 fun x => ∑ i, a i * u i x
  map_add' a b := by
    ext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x
    simp [Finset.mul_sum, mul_assoc]

theorem evalBall_apply [Finite ι] (P : Generators G ι) {D : ℕ} (u : Fin D → G → ℝ) (R : ℕ)
    (a : EuclideanSpace ℝ (Fin D)) (x : ball P R) :
    evalBall P u R a x = ∑ i, a i * u i x :=
  rfl

/-- Kleiner's volume quantity `t(R)`: the norm determinant of `evalBall P u R`, the square root
of the Gram determinant `det (∑_{x ∈ B(R)} uᵢ(x) uⱼ(x))ᵢⱼ`. -/
noncomputable def gramDet [Finite ι] (P : Generators G ι) {D : ℕ} (u : Fin D → G → ℝ)
    (R : ℕ) : ℝ :=
  (evalBall P u R).normDet

variable {D : ℕ} (u : Fin D → G → ℝ)

/-- Restriction of functions from `B(1, R')` to the smaller ball `B(1, R)`. -/
private noncomputable def res [Finite ι] (P : Generators G ι) {R R' : ℕ} (h : R ≤ R') :
    EuclideanSpace ℝ (ball P R') →ₗ[ℝ] EuclideanSpace ℝ (ball P R) where
  toFun v := WithLp.toLp 2 fun x => v ⟨x, ball_mono h x.2⟩
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

private theorem evalBall_eq_res_comp [Finite ι] (P : Generators G ι) {R R' : ℕ} (h : R ≤ R') :
    evalBall P u R = res P h ∘ₗ evalBall P u R' :=
  LinearMap.ext fun _ => rfl

private theorem norm_res_le [Finite ι] (P : Generators G ι) {R R' : ℕ} (h : R ≤ R')
    (v : EuclideanSpace ℝ (ball P R')) : ‖res P h v‖ ≤ ‖v‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let e : ball P R ↪ ball P R' := ⟨fun x => ⟨x, ball_mono h x.2⟩, fun x y hxy =>
    Subtype.ext (congrArg Subtype.val hxy :)⟩
  calc ∑ x, (res P h v) x ^ 2 = ∑ x, v (e x) ^ 2 := rfl
    _ = ∑ y ∈ Finset.univ.map e, v y ^ 2 := (Finset.sum_map Finset.univ e fun y => v y ^ 2).symm
    _ ≤ ∑ y, v y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- A linear contraction between finite-dimensional real inner product spaces has norm
determinant at most `1`. -/
private theorem normDet_sq_le_one {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (g : W →ₗ[ℝ] F) (hg : ∀ w, ‖g w‖ ≤ ‖w‖) : g.normDet ^ 2 ≤ 1 := by
  have := normDet_sq_le_pow g hg ⊤ zero_le_one le_rfl
    (fun w _ => by
      rw [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg w) 2)
    (N := 0) (by simp)
  simpa using this

private theorem norm_evalBall_sq [Finite ι] (P : Generators G ι) (R : ℕ)
    (a : EuclideanSpace ℝ (Fin D)) :
    ‖evalBall P u R a‖ ^ 2 = ∑ x ∈ ball P R, (∑ i, a i * u i x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort (ball P R)]
  rfl

theorem gramDet_nonneg [Finite ι] (P : Generators G ι) (R : ℕ) : 0 ≤ gramDet P u R :=
  LinearMap.normDet_nonneg _

/-- `t(R)` is monotone in `R`. -/
theorem gramDet_mono [Finite ι] (P : Generators G ι) {R R' : ℕ} (h : R ≤ R') :
    gramDet P u R ≤ gramDet P u R' := by
  have hk := normDet_sq_le_one ((res P h).domRestrict (LinearMap.range (evalBall P u R')))
    fun w => norm_res_le P h (w : EuclideanSpace ℝ (ball P R'))
  have hk1 : ((res P h).domRestrict (LinearMap.range (evalBall P u R'))).normDet ≤ 1 :=
    (pow_le_one_iff_of_nonneg (LinearMap.normDet_nonneg _) two_ne_zero).mp hk
  rw [gramDet, gramDet, evalBall_eq_res_comp u P h, LinearMap.normDet_comp]
  exact mul_le_of_le_one_left (LinearMap.normDet_nonneg _) hk1

/-- **Upper bound for `t(R)`.** If `|uᵢ(x)| ≤ B` for all `i` and `x ∈ B(1, R)`, then
`t(R)² ≤ (D γ(R) B² + 1) ^ D`. -/
theorem gramDet_sq_le [Finite ι] (P : Generators G ι) {R : ℕ} {B : ℝ}
    (hB : ∀ i, ∀ x ∈ ball P R, |u i x| ≤ B) :
    gramDet P u R ^ 2 ≤ (D * P.growth R * B ^ 2 + 1) ^ D := by
  set M : ℝ := D * P.growth R * B ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hbound : ∀ a, ‖evalBall P u R a‖ ^ 2 ≤ M * ‖a‖ ^ 2 := by
    intro a
    rw [norm_evalBall_sq, EuclideanSpace.real_norm_sq_eq]
    set S := ∑ i, a i ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∀ x ∈ ball P R, (∑ i, a i * u i x) ^ 2 ≤ S * (D * B ^ 2) := by
      intro x hx
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ hS)
      calc ∑ i, u i x ^ 2 ≤ ∑ _i : Fin D, B ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB i x hx) 2
        _ = D * B ^ 2 := by simp
    calc ∑ x ∈ ball P R, (∑ i, a i * u i x) ^ 2 ≤ ∑ _x ∈ ball P R, S * (D * B ^ 2) :=
          Finset.sum_le_sum h1
      _ = P.growth R * (S * (D * B ^ 2)) := by simp [card_ball]
      _ ≤ M * S := by nlinarith
  set h := (Real.sqrt M)⁻¹ • evalBall P u R
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hcontr : ∀ a, ‖h a‖ ≤ ‖a‖ := by
    intro a
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    simp only [h, LinearMap.smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
      abs_of_pos hsqrt, inv_pow, hsq]
    rw [inv_mul_le_iff₀ hM0]
    exact hbound a
  have hh := normDet_sq_le_one h hcontr
  simp only [h, LinearMap.normDet_smul, finrank_euclideanSpace_fin, norm_inv, Real.norm_eq_abs,
    abs_of_pos hsqrt, mul_pow, inv_pow, ← pow_mul] at hh
  rw [mul_comm D 2, pow_mul, hsq, inv_mul_le_iff₀ (pow_pos hM0 D), mul_one] at hh
  exact hh

/-- **Eventual positivity of `t(R)`.** If `u₁, …, u_D` are linearly independent, then `t(R₀) > 0`
for some `R₀`. -/
theorem exists_gramDet_pos [Finite ι] (P : Generators G ι) (hu : LinearIndependent ℝ u) :
    ∃ R₀, 0 < gramDet P u R₀ := by
  classical
  have hker : ∀ {R R' : ℕ}, R ≤ R' →
      LinearMap.ker (evalBall P u R') ≤ LinearMap.ker (evalBall P u R) := fun h => by
    rw [evalBall_eq_res_comp u P h]
    exact LinearMap.ker_le_ker_comp _ _
  have hex : ∃ m, ∃ R, finrank ℝ (LinearMap.ker (evalBall P u R)) = m := ⟨_, 0, rfl⟩
  obtain ⟨R₀, hR₀⟩ := Nat.find_spec hex
  refine ⟨R₀, lt_of_le_of_ne (gramDet_nonneg u P R₀) (Ne.symm fun h0 => ?_)⟩
  rw [gramDet, LinearMap.normDet_eq_zero_iff_ker_ne_bot] at h0
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  apply ha0
  have hall : ∀ R, R₀ ≤ R → a ∈ LinearMap.ker (evalBall P u R) := fun R hR => by
    have heq : LinearMap.ker (evalBall P u R) = LinearMap.ker (evalBall P u R₀) :=
      Submodule.eq_of_le_of_finrank_le (hker hR) (by rw [hR₀]; exact Nat.find_min' hex ⟨R, rfl⟩)
    rwa [heq]
  have hzero : ∑ i, a i • u i = 0 := by
    funext x
    have hx : x ∈ ball P (max R₀ (P.wordLength x)) := mem_ball.2 (le_max_right _ _)
    have := congrArg (fun v => v ⟨x, hx⟩)
      (LinearMap.mem_ker.mp (hall (max R₀ (P.wordLength x)) (le_max_left _ _)))
    simpa [evalBall_apply] using this
  ext i
  exact Fintype.linearIndependent_iff.mp hu (fun i => a i) hzero i

/-- **Determinant gain at a good scale.** Let `u₁, …, u_D` be harmonic for a finite generating
family `P`, let `0 < ρ`, `6ρ ≤ R`, `γ(8ρ) ≤ K γ(ρ)` and `c = 16 |ι × Bool| K² ρ² / R² ≤ 1`. Let
`Z ⊆ B(1, R)` be `2ρ`-separated with `B(1, R) ⊆ ⋃_{z ∈ Z} B(z, 2ρ)`. Then
`t(R)² ≤ c ^ (D - |Z|) t(4R)²`. -/
theorem gramDet_sq_le_of_elliptic [Fintype ι] (P : Generators G ι)
    (hu : ∀ i, IsHarmonic P (u i)) {ρ R : ℕ} (hρ : 0 < ρ) (hR : 6 * ρ ≤ R) {K : ℝ}
    (hK : (P.growth (8 * ρ) : ℝ) ≤ K * P.growth ρ) {Z : Finset G} (hZR : Z ⊆ ball P R)
    (hZ : IsSeparated P (2 * ρ) Z) (hcov : ∀ x ∈ ball P R, ∃ z ∈ Z, z⁻¹ * x ∈ ball P (2 * ρ))
    (hc : 16 * Fintype.card (ι × Bool) * K ^ 2 * (ρ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2) :
    gramDet P u R ^ 2 ≤
      (16 * Fintype.card (ι × Bool) * K ^ 2 * (ρ : ℝ) ^ 2 / (R : ℝ) ^ 2) ^ (D - Z.card) *
        gramDet P u (4 * R) ^ 2 := by
  classical
  set c : ℝ := 16 * Fintype.card (ι × Bool) * K ^ 2 * (ρ : ℝ) ^ 2 / (R : ℝ) ^ 2 with hcdef
  have hR0 : 0 < R := by omega
  have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hR2).2 hc
  have h4 : R ≤ 4 * R := by omega
  set Φ := evalBall P u (4 * R) with hΦ
  set g := (res P h4).domRestrict (LinearMap.range Φ) with hg
  have hfac : gramDet P u R = g.normDet * gramDet P u (4 * R) := by
    rw [gramDet, gramDet, evalBall_eq_res_comp u P h4, LinearMap.normDet_comp]
  rw [hfac, mul_pow]
  by_cases ht : gramDet P u (4 * R) = 0
  · simp [ht]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hinj : Function.Injective Φ := by
    have : LinearMap.ker Φ = ⊥ := by
      by_contra hne
      exact ht (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne)
    exact LinearMap.ker_eq_bot.mp this
  have hrank : finrank ℝ (LinearMap.range Φ) = D := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  -- the sums over the small balls `B(z, 2ρ)`, `z ∈ Z`, as a linear map
  let μ : EuclideanSpace ℝ (ball P (4 * R)) →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun w z => ∑ x ∈ Finset.univ.filter
          (fun x : ball P (4 * R) => (z : G)⁻¹ * x ∈ ball P (2 * ρ)), w x
      map_add' := fun v w => by
        ext z
        simp [Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext z
        simp [Finset.mul_sum] }
  set W' := LinearMap.ker (μ ∘ₗ (LinearMap.range Φ).subtype)
  have hN : finrank ℝ (LinearMap.range Φ) ≤ finrank ℝ W' + Z.card := by
    have h1 : finrank ℝ (LinearMap.range (μ ∘ₗ (LinearMap.range Φ).subtype)) + finrank ℝ W' =
        finrank ℝ (LinearMap.range Φ) :=
      (μ ∘ₗ (LinearMap.range Φ).subtype).finrank_range_add_finrank_ker
    have h2 : finrank ℝ (LinearMap.range (μ ∘ₗ (LinearMap.range Φ).subtype)) ≤ Z.card := by
      calc _ ≤ finrank ℝ (Z → ℝ) := Submodule.finrank_le _
        _ = Z.card := by simp
    omega
  have hW' : ∀ w ∈ W', ‖g w‖ ^ 2 ≤ c * ‖w‖ ^ 2 := by
    rintro ⟨_, a, rfl⟩ hw
    set f : G → ℝ := fun x => ∑ i, a i * u i x with hf
    have hfh : IsHarmonic P f := fun x => by
      have : laplacian P f x = ∑ i, a i * laplacian P (u i) x := by
        simp only [laplacian, f, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_comm
      simp [this, hu _ x]
    have hmean : ∀ z ∈ Z, ∑ y ∈ ball P (2 * ρ), f (z * y) = 0 := by
      intro z hz
      have hz0 : μ (Φ a) ⟨z, hz⟩ = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨z, hz⟩
      rw [← hz0]
      have hmem : ∀ y ∈ ball P (2 * ρ), z * y ∈ ball P (4 * R) := fun y hy =>
        ball_mono (by omega) (mul_mem_ball (hZR hz) hy)
      refine Finset.sum_bij' (fun y hy => ⟨z * y, hmem y hy⟩) (fun x _ => z⁻¹ * x)
        ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simpa using hy
      · intro x hx
        simpa using hx
      · intro y _
        simp
      · intro x _
        ext
        simp
      · intro y _
        rfl
    have hell := elliptic P hfh hρ hR hK hZR hZ hcov hmean
    have hgw : g ⟨Φ a, a, rfl⟩ = evalBall P u R a := by
      rw [evalBall_eq_res_comp u P h4]
      rfl
    rw [hgw]
    change ‖evalBall P u R a‖ ^ 2 ≤ c * ‖Φ a‖ ^ 2
    rw [norm_evalBall_sq, hΦ, norm_evalBall_sq, hcdef,
      div_mul_eq_mul_div, le_div_iff₀ hR2]
    linarith
  have := normDet_sq_le_pow g (fun w => norm_res_le P h4 (w : EuclideanSpace ℝ (ball P (4 * R))))
    W' hc0 hc1 hW' hN
  rwa [hrank] at this

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic
