/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

namespace MathlibExt.Geometry.PeriodicApproximation

section Cube

/- The basis `a e₁, …, a e₄` of `ℝ⁴`, whose lattice is `a ℤ⁴`. -/
def cubeBasis (a : ℝ) (ha : 0 < a) : Module.Basis (Fin 4) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul (w := fun _ => a)
    (fun _ => IsUnit.mk0 a ha.ne')

theorem cubeBasis_repr (a : ℝ) (ha : 0 < a) (x : Space) (i : Fin 4) :
    (cubeBasis a ha).repr x i = x i / a := by
  rw [cubeBasis, Module.Basis.repr_isUnitSMul]
  simp [Units.smul_def, div_eq_inv_mul]

/- The fundamental domain of `a ℤ⁴` is the half-open cube `[0, a)⁴`. -/
theorem mem_cube {a : ℝ} (ha : 0 < a) (x : Space) :
    x ∈ ZSpan.fundamentalDomain (cubeBasis a ha) ↔ ∀ i, 0 ≤ x i ∧ x i < a := by
  simp only [ZSpan.mem_fundamentalDomain, cubeBasis_repr, Set.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [div_nonneg_iff, div_lt_one ha]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨h.1, h'⟩
    · exact absurd h.2 (not_le.2 ha)
  · rintro ⟨h, h'⟩
    exact ⟨Or.inl ⟨h, ha.le⟩, h'⟩

theorem cube_subset_closedBall {a : ℝ} (ha : 0 < a) :
    ZSpan.fundamentalDomain (cubeBasis a ha) ⊆ closedBall 0 (2 * a) := by
  intro x hx
  rw [mem_cube] at hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h4 : ∑ i, ‖x i‖ ^ 2 ≤ (2 * a) * (2 * a) := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 4, a ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hx i]
      _ = (2 * a) * (2 * a) := by simp; ring
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((2 * a) * (2 * a)) := Real.sqrt_le_sqrt h4
    _ = 2 * a := Real.sqrt_mul_self (by linarith)

theorem volume_cube {a : ℝ} (ha : 0 < a) :
    volume (ZSpan.fundamentalDomain (cubeBasis a ha)) = ENNReal.ofReal (a ^ 4) := by
  have hD : ZSpan.fundamentalDomain (cubeBasis a ha) =
      (WithLp.ofLp (p := 2) (V := Fin 4 → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) a) := by
    ext x
    rw [mem_cube]
    simp
  rw [hD, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi, Real.volume_Ico, ENNReal.ofReal_pow ha.le]

end Cube

section Lattice

variable (b : Module.Basis (Fin 4) ℝ Space)

/- Every point lies in a lattice translate of the fundamental domain. -/
theorem exists_sub_mem (x : Space) :
    ∃ w ∈ (Submodule.span ℤ (Set.range b) : Set Space), x - w ∈ ZSpan.fundamentalDomain b :=
  ⟨ZSpan.floor b x, (ZSpan.floor b x).2, by
    rw [← ZSpan.fract_apply]; exact ZSpan.fract_mem_fundamentalDomain b x⟩

/- Lattice translates of the fundamental domain are disjoint. -/
theorem eq_of_sub_mem {w₁ w₂ : Space} (h₁ : w₁ ∈ Submodule.span ℤ (Set.range b))
    (h₂ : w₂ ∈ Submodule.span ℤ (Set.range b)) {z : Space}
    (hz₁ : z - w₁ ∈ ZSpan.fundamentalDomain b) (hz₂ : z - w₂ ∈ ZSpan.fundamentalDomain b) :
    w₁ = w₂ := by
  have hu := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  have e₁ : (⟨-w₁, neg_mem h₁⟩ : Submodule.span ℤ (Set.range b)) +ᵥ z = z - w₁ := by
    rw [Submodule.vadd_def, vadd_eq_add, sub_eq_neg_add]
  have e₂ : (⟨-w₂, neg_mem h₂⟩ : Submodule.span ℤ (Set.range b)) +ᵥ z = z - w₂ := by
    rw [Submodule.vadd_def, vadd_eq_add, sub_eq_neg_add]
  have := hu.unique (e₁ ▸ hz₁) (e₂ ▸ hz₂)
  simpa using congrArg Subtype.val this

theorem volume_cell (w : Space) :
    volume {x : Space | x - w ∈ ZSpan.fundamentalDomain b} =
      volume (ZSpan.fundamentalDomain b) := by
  have : {x : Space | x - w ∈ ZSpan.fundamentalDomain b} =
      (fun x => x + -w) ⁻¹' ZSpan.fundamentalDomain b := by
    ext x; simp [sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

theorem measurableSet_cell (w : Space) :
    MeasurableSet {x : Space | x - w ∈ ZSpan.fundamentalDomain b} :=
  (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_id.sub_const w)

end Lattice


section Packing

/- The volume of a ball in `ℝ⁴` in terms of the unit ball. -/
theorem volume_ball_eq (x : Space) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball x ρ) = ENNReal.ofReal (ρ ^ 4 * (volume (ball (0 : Space) 1)).toReal) := by
  rw [Measure.addHaar_ball volume x hρ, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hρ 4), ENNReal.ofReal_toReal measure_ball_ne_top]

/- **Disjoint balls inside a ball.** If `T` is a finite set of centers of a packing whose open
balls lie in `B(p, R)`, then `#T · vol(B_ρ) ≤ vol(U ∩ B(p, R))`. -/
theorem card_mul_volume_le (P : Packing) (T : Finset Space) (hT : (T : Set Space) ⊆ P.centers)
    (p : Space) (R : ℝ) (hin : ∀ c ∈ T, ball c P.radius ⊆ ball p R) :
    (T.card : ENNReal) * volume (ball (0 : Space) P.radius) ≤
      volume (packingRegion P ∩ ball p R) := by
  calc (T.card : ENNReal) * volume (ball (0 : Space) P.radius)
      = ∑ c ∈ T, volume (ball c P.radius) := by
        simp [Measure.addHaar_ball_center]
    _ = volume (⋃ c ∈ T, ball c P.radius) :=
        (measure_biUnion_finset (P.interior_disjoint.subset hT)
          (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume (packingRegion P ∩ ball p R) := by
        refine measure_mono (Set.iUnion₂_subset fun c hc => Set.subset_inter ?_ (hin c hc))
        intro x hx
        exact Set.mem_biUnion (hT hc) (ball_subset_closedBall hx)

/- A packing has finitely many centers in a bounded set. -/
theorem centers_inter_closedBall_finite (P : Packing) (q : Space) (M : ℝ) :
    (P.centers ∩ closedBall q M).Finite := by
  set S := P.centers ∩ closedBall q M
  have hpos : 0 < volume (ball (0 : Space) P.radius) := measure_ball_pos volume _ P.radius_pos
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion₀ (volume : Measure Space) hpos
    (As := fun c : S => ball (c : Space) P.radius)
    (fun _ => measurableSet_ball.nullMeasurableSet)
    (fun c c' hne => (P.interior_disjoint c.2.1 c'.2.1
      (fun h => hne (Subtype.ext h))).aedisjoint)
    (ne_top_of_le_ne_top (measure_ball_ne_top (x := q) (r := M + P.radius))
      (measure_mono (Set.iUnion_subset fun c => ball_subset_ball' (by
        have := c.2.2
        rw [mem_closedBall] at this
        linarith))))
  have hu : {c : S | volume (ball (0 : Space) P.radius) ≤ volume (ball (c : Space) P.radius)} =
      Set.univ := by
    ext c; simp [Measure.addHaar_ball_center]
  rw [hu] at h
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp h)

/- **Step 1: a dense cell.** If a packing `Q` meets `B(p, R)` in volume `m`, then some translate
of the cube `[0, s)⁴` is met by the closed balls of a finite set `S` of centers of `Q` with
`m · s⁴ ≤ #S · vol(B_ρ) · vol(B(p, R + 4s))`, and every center of `S` lies within `ρ` of the cube
in each coordinate. -/
theorem exists_dense_cell (Q : Packing) {s : ℝ} (hs : 0 < s) (p : Space) {R : ℝ} (hR : 0 < R) :
    ∃ (S : Finset Space) (w : Space), (S : Set Space) ⊆ Q.centers ∧
      (∀ c ∈ S, ∀ i, -Q.radius ≤ c i - w i ∧ c i - w i ≤ s + Q.radius) ∧
      volume (packingRegion Q ∩ ball p R) * ENNReal.ofReal (s ^ 4) ≤
        ((S.card : ENNReal) * volume (ball (0 : Space) Q.radius)) *
          volume (ball p (R + 4 * s)) := by
  classical
  set b := cubeBasis s hs
  set F := ZSpan.fundamentalDomain b
  set Λ : Set Space := (Submodule.span ℤ (Set.range b) : Set Space)
  set cell : Space → Set Space := fun w => {x | x - w ∈ F}
  have hF : F ⊆ closedBall 0 (2 * s) := cube_subset_closedBall hs
  have hnorm : ∀ {x w : Space}, x - w ∈ F → dist x w ≤ 2 * s := fun h => by
    simpa [dist_eq_norm] using hF h
  have hfin : (ball p (R + 2 * s) ∩ Λ).Finite := ZSpan.setFinite_inter b isBounded_ball
  set K := hfin.toFinset
  have hK : ∀ w, w ∈ K ↔ w ∈ ball p (R + 2 * s) ∧ w ∈ Λ := fun w => by simp [K]
  have hcov : packingRegion Q ∩ ball p R ⊆ ⋃ w ∈ K, packingRegion Q ∩ cell w := by
    rintro x ⟨hx, hxp⟩
    obtain ⟨w, hw, hxw⟩ := exists_sub_mem b x
    refine Set.mem_biUnion ((hK w).2 ⟨?_, hw⟩) ⟨hx, hxw⟩
    rw [mem_ball] at hxp ⊢
    have := hnorm hxw
    calc dist w p ≤ dist x w + dist x p := dist_triangle_left _ _ _
      _ < R + 2 * s := by linarith
  have hcount : (K.card : ENNReal) * ENNReal.ofReal (s ^ 4) ≤ volume (ball p (R + 4 * s)) := by
    rw [← volume_cube hs]
    calc (K.card : ENNReal) * volume F = ∑ w ∈ K, volume (cell w) := by
          rw [Finset.sum_congr rfl fun w _ => volume_cell b w, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ w ∈ K, cell w) :=
          (measure_biUnion_finset (fun w hw w' hw' hne => Set.disjoint_left.2 fun z hz hz' =>
            hne (eq_of_sub_mem b ((hK w).1 hw).2 ((hK w').1 hw').2 hz hz'))
            (fun w _ => measurableSet_cell b w)).symm
      _ ≤ _ := measure_mono (Set.iUnion₂_subset fun w hw z hz => by
          have h1 := ((hK w).1 hw).1
          have h2 := hnorm hz
          rw [mem_ball] at h1 ⊢
          calc dist z p ≤ dist z w + dist w p := dist_triangle _ _ _
            _ < R + 4 * s := by linarith)
  have hKne : K.Nonempty := by
    obtain ⟨w, hw, hpw⟩ := exists_sub_mem b p
    refine ⟨w, (hK w).2 ⟨?_, hw⟩⟩
    rw [mem_ball, dist_comm]
    linarith [hnorm hpw]
  obtain ⟨w, -, hwmax⟩ :=
    K.exists_max_image (fun w => volume (packingRegion Q ∩ cell w)) hKne
  have hpig : volume (packingRegion Q ∩ ball p R) ≤
      K.card * volume (packingRegion Q ∩ cell w) :=
    calc _ ≤ ∑ w' ∈ K, volume (packingRegion Q ∩ cell w') :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _w' ∈ K, volume (packingRegion Q ∩ cell w) := Finset.sum_le_sum hwmax
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  set S0 : Set Space := Q.centers ∩ {c | ∃ y ∈ cell w, dist c y ≤ Q.radius}
  have hS0fin : S0.Finite := (centers_inter_closedBall_finite Q w (2 * s + Q.radius)).subset (by
    rintro c ⟨hc, y, hy, hcy⟩
    refine ⟨hc, ?_⟩
    rw [mem_closedBall]
    have := hnorm hy
    calc dist c w ≤ dist c y + dist y w := dist_triangle _ _ _
      _ ≤ 2 * s + Q.radius := by linarith)
  set S := hS0fin.toFinset
  refine ⟨S, w, fun c hc => ((hS0fin.mem_toFinset).1 hc).1, ?_, ?_⟩
  · intro c hc i
    obtain ⟨-, y, hy, hcy⟩ := (hS0fin.mem_toFinset).1 hc
    have hyi := (mem_cube hs _).1 hy i
    have hci : |c i - y i| ≤ Q.radius := by
      have h := PiLp.norm_apply_le (c - y) i
      rw [← dist_eq_norm] at h
      simpa [Real.norm_eq_abs] using h.trans hcy
    have := abs_le.1 hci
    simp only [PiLp.sub_apply] at hyi
    constructor <;> linarith [hyi.1, hyi.2]
  · have hcellS : packingRegion Q ∩ cell w ⊆ ⋃ c ∈ S, closedBall c Q.radius := by
      rintro x ⟨hx, hxw⟩
      simp only [packingRegion, packedBall, Set.mem_iUnion] at hx
      obtain ⟨c, hc, hxc⟩ := hx
      refine Set.mem_biUnion ((hS0fin.mem_toFinset).2 ⟨hc, x, hxw, ?_⟩) hxc
      rw [mem_closedBall] at hxc
      rwa [dist_comm]
    have hvS : volume (packingRegion Q ∩ cell w) ≤
        S.card * volume (ball (0 : Space) Q.radius) :=
      calc _ ≤ ∑ c ∈ S, volume (closedBall c Q.radius) :=
            (measure_mono hcellS).trans (measure_biUnion_finset_le _ _)
        _ = _ := by
            simp [Measure.addHaar_closedBall_center,
              Measure.addHaar_closedBall_eq_addHaar_ball]
    calc volume (packingRegion Q ∩ ball p R) * ENNReal.ofReal (s ^ 4)
        ≤ (K.card * (S.card * volume (ball (0 : Space) Q.radius))) *
            ENNReal.ofReal (s ^ 4) := by
          gcongr
          exact hpig.trans (by gcongr)
      _ = (S.card * volume (ball (0 : Space) Q.radius)) *
            (K.card * ENNReal.ofReal (s ^ 4)) := by ring
      _ ≤ _ := by gcongr

/- **Step 2: periodize a dense cell.** Translate the finite center set `S` into the cube
`[0, s + 4ρ)⁴` and repeat it along `(s + 4ρ) ℤ⁴`. The result is a periodic packing of the same
radius whose upper density is at least `#S · vol(B_ρ) / (s + 4ρ)⁴ · (1 - η)`, for any `η > 0`. -/
theorem exists_periodic_of_cell (Q : Packing) {s : ℝ} (hs : 0 < s) (S : Finset Space)
    (w : Space) (hS : (S : Set Space) ⊆ Q.centers)
    (hcoord : ∀ c ∈ S, ∀ i, -Q.radius ≤ c i - w i ∧ c i - w i ≤ s + Q.radius)
    {η : ℝ} (hη : 0 < η) :
    ∃ P : Packing, P.IsPeriodic ∧
      ENNReal.ofReal (S.card * (Q.radius ^ 4 * (volume (ball (0 : Space) 1)).toReal) /
        (s + 4 * Q.radius) ^ 4 * (1 - η)) ≤ upperDensity P := by
  classical
  set r := Q.radius
  have hr : 0 < r := Q.radius_pos
  set L := s + 4 * r
  have hL : 0 < L := by positivity
  set b := cubeBasis L hL
  set F := ZSpan.fundamentalDomain b
  set Λ : Set Space := (Submodule.span ℤ (Set.range b) : Set Space)
  have hF : F ⊆ closedBall 0 (2 * L) := cube_subset_closedBall hL
  have hnorm : ∀ {x w : Space}, x - w ∈ F → dist x w ≤ 2 * L := fun h => by
    simpa [dist_eq_norm] using hF h
  set v : Space := WithLp.toLp 2 (fun _ : Fin 4 => 2 * r) - w
  set O : Finset Space := S.image (· + v)
  have hOcard : O.card = S.card := Finset.card_image_of_injective _ (add_left_injective v)
  have hOball : ∀ c ∈ O, ball c r ⊆ F := by
    intro c hc z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [mem_cube]
    intro i
    have h1 := hcoord d hd i
    have h2 : |z i - (d + v) i| < r := by
      have h := PiLp.norm_apply_le (z - (d + v)) i
      rw [mem_ball, dist_eq_norm] at hz
      simpa [Real.norm_eq_abs] using h.trans_lt hz
    have := abs_lt.1 h2
    simp only [v, PiLp.add_apply, PiLp.sub_apply] at this
    constructor <;> linarith [this.1, this.2]
  have hOF : ∀ c ∈ O, c ∈ F := fun c hc => hOball c hc (mem_ball_self hr)
  have hshift : ∀ {z c u : Space}, z ∈ ball (c + u) r → z - u ∈ ball c r := by
    intro z c u hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    abel
  have hdisj : (⋃ c ∈ O, (fun u : Space => c + u) '' Λ).PairwiseDisjoint
      (fun c => ball c r) := by
    intro x hx x' hx' hne
    simp only [Set.mem_iUnion, Set.mem_image] at hx hx'
    obtain ⟨c₁, hc₁, u₁, hu₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, u₂, hu₂, rfl⟩ := hx'
    change Disjoint (ball (c₁ + u₁) r) (ball (c₂ + u₂) r)
    rw [Set.disjoint_left]
    intro z hz hz'
    by_cases hu : u₁ = u₂
    · obtain ⟨d₁, hd₁, e₁⟩ := Finset.mem_image.1 hc₁
      obtain ⟨d₂, hd₂, e₂⟩ := Finset.mem_image.1 hc₂
      have hd : d₁ ≠ d₂ := by
        rintro rfl
        exact hne (by rw [← e₁, ← e₂, hu])
      have hQ := Set.disjoint_left.1 (Q.interior_disjoint (hS hd₁) (hS hd₂) hd)
      have hz₁ : z ∈ ball (d₁ + (v + u₁)) r := by
        rw [← add_assoc]; rw [← e₁] at hz; exact hz
      have hz₂ : z ∈ ball (d₂ + (v + u₁)) r := by
        rw [← add_assoc, hu]; rw [← e₂] at hz'; exact hz'
      exact hQ (hshift hz₁) (hshift hz₂)
    · exact hu (eq_of_sub_mem b hu₁ hu₂ (hOball c₁ hc₁ (hshift hz)) (hOball c₂ hc₂ (hshift hz')))
  let P : Packing := ⟨r, hr, ⋃ c ∈ O, (fun u : Space => c + u) '' Λ, hdisj⟩
  refine ⟨P, ⟨b, O, rfl⟩, ?_⟩
  set u := (volume (ball (0 : Space) 1)).toReal
  have hu : 0 < u := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  set a : ℝ := S.card * (r ^ 4 * u) / L ^ 4
  have ha : 0 ≤ a := by positivity
  set R₀ : ℝ := 16 * L / η + 4 * L
  have hR₀ : 0 < R₀ := by positivity
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hev : ∀ᶠ R' : PositiveRadius in atTop,
      ENNReal.ofReal (a * (1 - η)) ≤ centeredRadiusDensity P R' := by
    filter_upwards [eventually_ge_atTop (⟨R₀, hR₀⟩ : PositiveRadius)] with R' hR'
    have hρR₀ : R₀ ≤ (R' : ℝ) := hR'
    set ρ : ℝ := (R' : ℝ)
    have hρ : 0 < ρ := R'.2
    refine le_trans ?_ (le_iSup (fun q => finiteRadiusDensity P q R') 0)
    -- lattice points well inside the ball
    have hWfin : (ball (0 : Space) (ρ - 2 * L) ∩ Λ).Finite :=
      ZSpan.setFinite_inter b isBounded_ball
    set W := hWfin.toFinset
    have hW : ∀ u, u ∈ W ↔ u ∈ ball (0 : Space) (ρ - 2 * L) ∧ u ∈ Λ := fun u => by simp [W]
    set T : Finset Space := (O ×ˢ W).image (fun q => q.1 + q.2)
    have hinj : Set.InjOn (fun q : Space × Space => q.1 + q.2) (O ×ˢ W : Finset _) := by
      rintro ⟨c₁, u₁⟩ hq₁ ⟨c₂, u₂⟩ hq₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq₁ hq₂ heq
      have hu : u₁ = u₂ := eq_of_sub_mem b ((hW u₁).1 hq₁.2).2 ((hW u₂).1 hq₂.2).2
        (z := c₁ + u₁) (by rw [add_sub_cancel_right]; exact hOF c₁ hq₁.1)
        (by rw [heq, add_sub_cancel_right]; exact hOF c₂ hq₂.1)
      subst hu
      simp only [Prod.mk.injEq, and_true]
      exact add_right_cancel heq
    have hTcard : T.card = O.card * W.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hTsub : (T : Set Space) ⊆ P.centers := by
      intro x hx
      obtain ⟨⟨c, u'⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product] at hq
      exact Set.mem_biUnion hq.1 ⟨u', ((hW u').1 hq.2).2, rfl⟩
    have hTin : ∀ c ∈ T, ball c P.radius ⊆ ball 0 ρ := by
      intro x hx z hz
      obtain ⟨⟨c, u'⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product] at hq
      have h1 := hnorm (hOball c hq.1 (hshift hz))
      have h2 := ((hW u').1 hq.2).1
      rw [mem_ball] at h2 ⊢
      calc dist z 0 ≤ dist z u' + dist u' 0 := dist_triangle _ _ _
        _ < ρ := by linarith
    have hA := card_mul_volume_le P T hTsub 0 ρ hTin
    have hcov : ball (0 : Space) (ρ - 4 * L) ⊆ ⋃ u' ∈ W, {x : Space | x - u' ∈ F} := by
      intro x hx
      obtain ⟨u', hu', hxu⟩ := exists_sub_mem b x
      refine Set.mem_biUnion ((hW u').2 ⟨?_, hu'⟩) hxu
      have := hnorm hxu
      rw [mem_ball] at hx ⊢
      calc dist u' 0 ≤ dist x u' + dist x 0 := dist_triangle_left _ _ _
        _ < ρ - 2 * L := by linarith
    have hcovv : volume (ball (0 : Space) (ρ - 4 * L)) ≤ W.card * ENNReal.ofReal (L ^ 4) := by
      rw [← volume_cube hL]
      calc _ ≤ ∑ u' ∈ W, volume {x : Space | x - u' ∈ F} :=
            (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ = _ := by
            rw [Finset.sum_congr rfl fun u' _ => volume_cell b u', Finset.sum_const,
              nsmul_eq_mul]
    have hmain : volume (ball (0 : Space) (ρ - 4 * L)) *
        ((O.card : ENNReal) * volume (ball (0 : Space) r)) ≤
          ENNReal.ofReal (L ^ 4) * volume (packingRegion P ∩ ball 0 ρ) :=
      calc _ ≤ (W.card * ENNReal.ofReal (L ^ 4)) *
            ((O.card : ENNReal) * volume (ball (0 : Space) r)) := by gcongr
        _ = ENNReal.ofReal (L ^ 4) * ((T.card : ENNReal) * volume (ball (0 : Space) P.radius)) := by
            rw [hTcard]; push_cast; ring
        _ ≤ _ := by gcongr
    -- pass to real numbers
    have hρL : 0 ≤ ρ - 4 * L := by
      have : 0 ≤ 16 * L / η := by positivity
      linarith
    set m := volume (packingRegion P ∩ ball (0 : Space) ρ)
    have hm : m ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
    rw [volume_ball_eq 0 hρL, volume_ball_eq 0 hr.le, ← ENNReal.ofReal_toReal hm,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
    rw [finiteRadiusDensity]
    change ENNReal.ofReal (a * (1 - η)) ≤ m / volume (ball (0 : Space) ρ)
    rw [← ENNReal.ofReal_toReal hm, volume_ball_eq 0 hρ.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Bernoulli
    have hb1 : 16 * L / ρ ≤ η := by
      rw [div_le_iff₀ hρ]
      have h := (div_le_iff₀ hη).1 (show 16 * L / η ≤ ρ by linarith)
      linarith
    have hb2 : -2 ≤ -(4 * L / ρ) := by
      have : 4 * L / ρ ≤ 2 := by
        rw [div_le_iff₀ hρ]
        have : 0 ≤ 16 * L / η := by positivity
        linarith
      linarith
    have hbern := one_add_mul_le_pow hb2 4
    have hratio : 1 + -(4 * L / ρ) = (ρ - 4 * L) / ρ := by field_simp; ring
    rw [hratio] at hbern
    have hfac : 1 - η ≤ ((ρ - 4 * L) / ρ) ^ 4 := by
      have : (4 : ℝ) * -(4 * L / ρ) = -(16 * L / ρ) := by ring
      push_cast at hbern
      linarith
    rw [hOcard] at hmain
    calc a * (1 - η) ≤ a * ((ρ - 4 * L) / ρ) ^ 4 := mul_le_mul_of_nonneg_left hfac ha
      _ = (ρ - 4 * L) ^ 4 * u * (S.card * (r ^ 4 * u)) / (L ^ 4 * (ρ ^ 4 * u)) := by
          simp only [a]; field_simp
      _ ≤ L ^ 4 * m.toReal / (L ^ 4 * (ρ ^ 4 * u)) := by gcongr
      _ = m.toReal / (ρ ^ 4 * u) := by field_simp
  exact le_limsup_of_frequently_le hev.frequently

end Packing

section Assembly

/- The packing with no balls. -/
def emptyPacking : Packing := ⟨1, one_pos, ∅, Set.pairwiseDisjoint_empty⟩

/- The packing with no balls is periodic, with no offsets. -/
theorem emptyPacking_isPeriodic : emptyPacking.IsPeriodic :=
  ⟨cubeBasis 1 one_pos, ∅, by simp [emptyPacking]⟩

/- For `d, x, y, z ∈ [0, 1]`, `d x y z ≥ d - (1 - x) - (1 - y) - (1 - z)`. -/
theorem sub_sub_sub_le_mul {d x y z : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz1 : z ≤ 1) :
    d - (1 - x) - (1 - y) - (1 - z) ≤ d * x * y * z := by
  have h1 : d - (1 - x) ≤ d * x := by nlinarith [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.2 hx1)]
  have hdx0 : 0 ≤ d * x := mul_nonneg hd0 hx0
  have hdx1 : d * x ≤ 1 := by nlinarith
  have h2 : d * x - (1 - y) ≤ d * x * y := by
    nlinarith [mul_le_mul_of_nonneg_right hdx1 (sub_nonneg.2 hy1)]
  have hdxy0 : 0 ≤ d * x * y := mul_nonneg hdx0 hy0
  have hdxy1 : d * x * y ≤ 1 := by nlinarith
  have h3 : d * x * y - (1 - z) ≤ d * x * y * z := by
    nlinarith [mul_le_mul_of_nonneg_right hdxy1 (sub_nonneg.2 hz1)]
  linarith

/- Bernoulli for a ratio: `(t / (t + c))⁴ ≥ 1 - 4c/t`. -/
theorem one_sub_le_ratio_pow {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    1 - 4 * c / t ≤ (t / (t + c)) ^ 4 := by
  have htc : 0 < t + c := by linarith
  have hq : c / (t + c) ≤ c / t := div_le_div_of_nonneg_left hc ht (by linarith)
  have hq1 : c / (t + c) ≤ 1 := (div_le_one htc).2 (by linarith)
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(c / (t + c)) by linarith) 4
  have he : 1 + -(c / (t + c)) = t / (t + c) := by field_simp; ring
  rw [he] at hb
  have : 4 * c / t = 4 * (c / t) := by ring
  push_cast at hb
  linarith

theorem ratio_pow_le_one {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) : (t / (t + c)) ^ 4 ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith))

end Assembly

end MathlibExt.Geometry.PeriodicApproximation

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- **Statement that periodic packings approach the optimal density in dimension four.** For a
packing $Q$ of congruent balls in $\mathbb{R}^4$, let its upper density $\overline{\delta}(Q)$ be
the limit superior, as $R \to \infty$, of the supremum over all points $p$ of the fraction of the
volume of the open ball $B(p, R)$ covered by the closed balls of $Q$, and let the sphere packing
density $\Delta_4$ of $\mathbb{R}^4$ be the supremum of $\overline{\delta}(Q)$ over all such
packings $Q$. This is the proposition that for every real $\varepsilon > 0$ there is a periodic
packing $P$ of congruent balls in $\mathbb{R}^4$, meaning that its set of centers is a finite
union of translates of the lattice $\mathbb{Z}b_1 + \mathbb{Z}b_2 + \mathbb{Z}b_3 + \mathbb{Z}b_4$
for some basis $b_1, \dots, b_4$ of $\mathbb{R}^4$, such that
$\Delta_4 \le \overline{\delta}(P) + \varepsilon$.

Source: CE2003 introduction and Appendix A, periodic packings come arbitrarily
close to the greatest density. Positive error does not assert attainment. -/
def periodicApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Packing,
    P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε

open MathlibExt.Geometry.PeriodicApproximation in
/-- **Periodic packings approach the optimal density in dimension four.** For a packing $Q$ of
congruent balls in $\mathbb{R}^4$, let its upper density $\overline{\delta}(Q)$ be the limit
superior, as $R \to \infty$, of the supremum over all points $p$ of the fraction of the volume of
the open ball $B(p, R)$ covered by the closed balls of $Q$, and let the sphere packing density
$\Delta_4$ of $\mathbb{R}^4$ be the supremum of $\overline{\delta}(Q)$ over all such packings $Q$.
Then for every real $\varepsilon > 0$ there is a periodic packing $P$ of congruent balls in
$\mathbb{R}^4$, meaning that its set of centers is a finite union of translates of the lattice
$\mathbb{Z}b_1 + \mathbb{Z}b_2 + \mathbb{Z}b_3 + \mathbb{Z}b_4$ for some basis $b_1, \dots, b_4$ of
$\mathbb{R}^4$, such that $\Delta_4 \le \overline{\delta}(P) + \varepsilon$.

Source: CE2003 introduction and Appendix A. No exact optimum-attainment claim. -/
theorem periodicApproximation_wanted : periodicApproximation := by
  intro ε hε
  by_cases hΔ : spherePackingDensity4 ≤ ENNReal.ofReal ε
  · exact ⟨emptyPacking, emptyPacking_isPeriodic, hΔ.trans le_add_self⟩
  push Not at hΔ
  have hΔ1 : spherePackingDensity4 ≤ 1 := upperBound_trivial_proved
  have hΔtop : spherePackingDensity4 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hΔ1
  set Δ := spherePackingDensity4.toReal
  have hΔeq : ENNReal.ofReal Δ = spherePackingDensity4 := ENNReal.ofReal_toReal hΔtop
  have hεΔ : ε < Δ := by
    rw [← hΔeq] at hΔ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 hΔ
  have hΔle1 : Δ ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hΔ1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Δ - ε / 4 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Packing, ENNReal.ofReal δ < upperDensity Q := by
    have : ENNReal.ofReal δ < spherePackingDensity4 := by
      rw [← hΔeq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).2 (by rw [hδdef]; linarith)
    exact lt_iSup_iff.1 this
  set r := Q.radius
  have hr : 0 < r := Q.radius_pos
  set s := 64 * r / ε
  have hs : 0 < s := by positivity
  set R₀ := 64 * s / ε
  have hR₀ : 0 < R₀ := by positivity
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hfreq : ∃ᶠ R in atTop, ENNReal.ofReal δ < centeredRadiusDensity Q R :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hQ
  obtain ⟨R, hRge, hRδ⟩ :=
    ((eventually_ge_atTop (⟨R₀, hR₀⟩ : PositiveRadius)).and_frequently hfreq).exists
  obtain ⟨p, hp⟩ := lt_iSup_iff.1 hRδ
  have hRpos : (0 : ℝ) < R := R.2
  have hRR₀ : R₀ ≤ (R : ℝ) := hRge
  obtain ⟨S, w, hS, hcoord, hcell⟩ := exists_dense_cell Q hs p hRpos
  obtain ⟨P, hPper, hPdens⟩ :=
    exists_periodic_of_cell Q hs S w hS hcoord (η := ε / 4) (by positivity)
  refine ⟨P, hPper, ?_⟩
  set u := (volume (ball (0 : Space) 1)).toReal
  have hu : 0 < u :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  set m := volume (packingRegion Q ∩ ball p (R : ℝ))
  have hm : m ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
  have hd0 : δ < m.toReal / ((R : ℝ) ^ 4 * u) := by
    rw [finiteRadiusDensity] at hp
    change ENNReal.ofReal δ < m / volume (ball p (R : ℝ)) at hp
    rw [← ENNReal.ofReal_toReal hm, volume_ball_eq p hRpos.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)] at hp
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).1 hp
  have hcellR : m.toReal * s ^ 4 ≤ S.card * (r ^ 4 * u) * (((R : ℝ) + 4 * s) ^ 4 * u) := by
    rw [volume_ball_eq 0 hr.le, volume_ball_eq p (by positivity), ← ENNReal.ofReal_toReal hm,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcell
    exact hcell
  set a := S.card * (r ^ 4 * u) / (s + 4 * r) ^ 4
  set x := ((R : ℝ) / (R + 4 * s)) ^ 4
  set y := (s / (s + 4 * r)) ^ 4
  have hax : m.toReal / ((R : ℝ) ^ 4 * u) * x * y ≤ a := by
    calc m.toReal / ((R : ℝ) ^ 4 * u) * x * y
        = (m.toReal * s ^ 4) / (u * ((R : ℝ) + 4 * s) ^ 4 * (s + 4 * r) ^ 4) := by
          simp only [x, y, div_pow]; field_simp
      _ ≤ (S.card * (r ^ 4 * u) * (((R : ℝ) + 4 * s) ^ 4 * u)) /
            (u * ((R : ℝ) + 4 * s) ^ 4 * (s + 4 * r) ^ 4) := by gcongr
      _ = a := by simp only [a]; field_simp
  have hx1 : x ≤ 1 := ratio_pow_le_one hRpos (by positivity)
  have hy1 : y ≤ 1 := ratio_pow_le_one hs (by positivity)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxε : 1 - ε / 4 ≤ x := by
    refine le_trans ?_ (one_sub_le_ratio_pow hRpos (by positivity : (0 : ℝ) ≤ 4 * s))
    have : 4 * (4 * s) / (R : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hRpos]
      have h := (div_le_iff₀ hε).1 hRR₀
      nlinarith
    linarith
  have hyε : 1 - ε / 4 ≤ y := by
    refine le_trans ?_ (one_sub_le_ratio_pow hs (by positivity : (0 : ℝ) ≤ 4 * r))
    have : 4 * (4 * r) / s = ε / 4 := by simp only [s]; field_simp; ring
    linarith
  have hfinal : Δ - ε ≤ a * (1 - ε / 4) := by
    have hkey := sub_sub_sub_le_mul hδ0 (by rw [hδdef]; linarith : δ ≤ 1) hx0 hx1 hy0 hy1
      (by linarith : 1 - ε / 4 ≤ 1)
    have hz : 0 ≤ 1 - ε / 4 := by linarith
    have hmono : δ * x * y * (1 - ε / 4) ≤ a * (1 - ε / 4) := by
      refine mul_le_mul_of_nonneg_right ?_ hz
      calc δ * x * y ≤ m.toReal / ((R : ℝ) ^ 4 * u) * x * y := by gcongr
        _ ≤ a := hax
    rw [hδdef] at hkey hmono
    linarith
  calc spherePackingDensity4 = ENNReal.ofReal ((Δ - ε) + ε) := by rw [sub_add_cancel, hΔeq]
    _ ≤ ENNReal.ofReal (Δ - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ upperDensity P + ENNReal.ofReal ε := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal hfinal).trans hPdens

end MathlibExt.Geometry.SpherePackingDensityFourWanted
