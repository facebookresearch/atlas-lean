/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CohnElkiesLP

/-!
# Upper density of periodic packings

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Appendix A (density of a periodic
packing).

A periodic packing in `ℝ⁴` with centers `⋃_{c ∈ F} (c + Λ)`, `Λ = span ℤ {bᵢ}`, has upper
density at most `N · vol(B_ρ) / covol(Λ)`, where `N` is the number of cosets of `Λ` met by `F`.

* `volume_fundamentalDomain`: the half-open parallelepiped of `b` has volume `|det A|`, where
  `A = basisEquiv b`.
* `card_mul_volume_fundamentalDomain_le`: `#(Λ ∩ B(q, S)) · covol(Λ) ≤ vol(B(q, S + D))` when the
  fundamental domain lies in `closedBall 0 D` (disjoint translates of the fundamental domain).
* `periodicUpperDensityLe`: the upper density of such a packing is at most
  `N · vol(B_ρ) / covol(Λ)`.
* `upperDensity_le_of_isPeriodic_cohnElkies`: the Cohn–Elkies density bound for periodic
  packings, with no extra hypothesis.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open scoped Pointwise
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Analysis.Fourier.CohnElkiesLP

noncomputable section

namespace MathlibExt.Geometry.PeriodicPackingDensity

section Lattice

variable {ι : Type*} [Fintype ι]

/- The unit cube `[0,1)^ι` of `EuclideanSpace ℝ ι` has volume one. -/
theorem volume_fundamentalDomain_basisFun :
    volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun ι ℝ).toBasis) = 1 := by
  have hD : ZSpan.fundamentalDomain (EuclideanSpace.basisFun ι ℝ).toBasis =
      (WithLp.ofLp (p := 2) (V := ι → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.fundamentalDomain]
  rw [hD, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi, Real.volume_Ico]

/- **Covolume of a basis lattice.** The fundamental domain of `span ℤ {bᵢ}` has volume
`|det A|` with `A = basisEquiv b`, i.e. `latticeDet (basisEquiv b)`. -/
theorem volume_fundamentalDomain (b : Module.Basis ι ℝ (EuclideanSpace ℝ ι)) :
    volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (latticeDet (basisEquiv b)) := by
  classical
  rw [ZSpan.measure_fundamentalDomain b volume (EuclideanSpace.basisFun ι ℝ).toBasis,
    volume_fundamentalDomain_basisFun, mul_one, latticeDet]
  congr 2
  have hb : ⇑b = ⇑(basisEquiv b).toLinearEquiv.toLinearMap ∘
      (EuclideanSpace.basisFun ι ℝ).toBasis := by
    funext i
    simp only [basisEquiv, Function.comp_apply]
    exact ((EuclideanSpace.basisFun ι ℝ).toBasis.equiv_apply i b (Equiv.refl ι)).symm
  rw [hb, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/- **Lattice points in a ball.** If the fundamental domain of `Λ = span ℤ {bᵢ}` lies in
`closedBall 0 D`, then any finite set of lattice points in `B(q, S)` has
`#s · covol(Λ) ≤ vol(B(q, S + D))`. -/
theorem card_mul_volume_fundamentalDomain_le (b : Module.Basis ι ℝ (EuclideanSpace ℝ ι))
    {D : ℝ} (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (q : EuclideanSpace ℝ ι) (S : ℝ)
    (s : Finset (Submodule.span ℤ (Set.range b)))
    (hs : ∀ g ∈ s, dist (g : EuclideanSpace ℝ ι) q < S) :
    (s.card : ENNReal) * volume (ZSpan.fundamentalDomain b) ≤ volume (ball q (S + D)) := by
  set F := ZSpan.fundamentalDomain b
  have hfd := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ ι))
  have hdisj : (s : Set (Submodule.span ℤ (Set.range b))).Pairwise
      (Function.onFun (AEDisjoint volume) fun g => (g : EuclideanSpace ℝ ι) +ᵥ F) :=
    fun g _ g' _ hne => hfd.aedisjoint hne
  calc (s.card : ENNReal) * volume F
      = ∑ g ∈ s, volume ((g : EuclideanSpace ℝ ι) +ᵥ F) := by
        have h1 : ∀ g : Submodule.span ℤ (Set.range b),
            volume ((g : EuclideanSpace ℝ ι) +ᵥ F) = volume F :=
          fun g => measure_vadd volume (g : EuclideanSpace ℝ ι) F
        simp only [h1, Finset.sum_const, nsmul_eq_mul]
    _ = volume (⋃ g ∈ s, (g : EuclideanSpace ℝ ι) +ᵥ F) :=
        (measure_biUnion_finset₀ hdisj fun g _ =>
          (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet.vadd
            (g : EuclideanSpace ℝ ι)).symm
    _ ≤ volume (ball q (S + D)) := by
        refine measure_mono (Set.iUnion₂_subset fun g hg => ?_)
        rintro y ⟨x, hx, rfl⟩
        have hxD : ‖x‖ ≤ D := by simpa using hD hx
        change dist ((g : EuclideanSpace ℝ ι) + x) q < S + D
        rw [dist_eq_norm, add_sub_right_comm]
        calc ‖(g : EuclideanSpace ℝ ι) - q + x‖
            ≤ ‖(g : EuclideanSpace ℝ ι) - q‖ + ‖x‖ := norm_add_le _ _
          _ < S + D := by linarith [hs g hg, dist_eq_norm (g : EuclideanSpace ℝ ι) q]

end Lattice

section Packing

/- **One coset, one ball.** Fix a translate `c + Λ` of `Λ = span ℤ {bᵢ}` whose fundamental
domain lies in `closedBall 0 D`. The closed `ρ`-balls about its points cover at most
`vol(closedBall 0 ρ) · vol(B(0, R + ρ + D)) / covol(Λ)` of any ball `B(p, R)`. -/
theorem volume_coset_balls_inter_ball_mul_le (b : Module.Basis (Fin 4) ℝ Space) {D : ℝ}
    (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (ρ : ℝ) (c p : Space) (R : ℝ) :
    volume ((⋃ w ∈ (Submodule.span ℤ (Set.range b) : Set Space), closedBall (c + w) ρ) ∩
        ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) ≤
      volume (closedBall (0 : Space) ρ) * volume (ball (0 : Space) (R + ρ + D)) := by
  set L := Submodule.span ℤ (Set.range b)
  have hfin : (ball (p - c) (R + ρ) ∩ (L : Set Space)).Finite :=
    ZSpan.setFinite_inter b isBounded_ball
  set s : Finset L := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hmem : ∀ g : L, g ∈ s ↔ dist (g : Space) (p - c) < R + ρ := by
    intro g
    simp [s]
  have hsub : (⋃ w ∈ (L : Set Space), closedBall (c + w) ρ) ∩ ball p R ⊆
      ⋃ g ∈ s, closedBall (c + (g : Space)) ρ := by
    rintro x ⟨hx, hxp⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨⟨w, hw⟩, (hmem _).2 ?_, hxw⟩
    rw [mem_closedBall, dist_eq_norm] at hxw
    rw [mem_ball, dist_eq_norm] at hxp
    rw [dist_eq_norm]
    calc ‖w - (p - c)‖ = ‖(x - p) - (x - (c + w))‖ := by congr 1; abel
      _ ≤ ‖x - p‖ + ‖x - (c + w)‖ := norm_sub_le _ _
      _ < R + ρ := by linarith
  have hcard := card_mul_volume_fundamentalDomain_le b hD (p - c) (R + ρ) s
    fun g hg => (hmem g).1 hg
  rw [volume_fundamentalDomain, Measure.addHaar_ball_center] at hcard
  calc volume ((⋃ w ∈ (L : Set Space), closedBall (c + w) ρ) ∩ ball p R) *
        ENNReal.ofReal (latticeDet (basisEquiv b))
      ≤ (∑ g ∈ s, volume (closedBall (c + (g : Space)) ρ)) *
          ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        mul_le_mul_left ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)) _
    _ = volume (closedBall (0 : Space) ρ) *
          ((s.card : ENNReal) * ENNReal.ofReal (latticeDet (basisEquiv b))) := by
        simp only [Measure.addHaar_closedBall_center volume _ ρ, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ volume (closedBall (0 : Space) ρ) * volume (ball (0 : Space) (R + ρ + D)) :=
        mul_le_mul_right hcard _

open scoped Classical in
/- **Periodic packings, one ball.** For a packing with centers `⋃_{c ∈ F} (c + Λ)` and
fundamental domain of `Λ` inside `closedBall 0 D`, every ball `B(p, R)` meets the packed region
in volume at most `N · vol(closedBall 0 ρ) · vol(B(0, R + ρ + D)) / covol(Λ)`, where `N` is the
number of cosets of `Λ` met by `F`. -/
theorem volume_packingRegion_inter_ball_mul_le (P : Packing)
    (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space)
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
    {D : ℝ} (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (p : Space) (R : ℝ) :
    volume (packingRegion P ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) ≤
      ((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card :
          ENNReal) *
        (volume (closedBall (0 : Space) P.radius) *
          volume (ball (0 : Space) (R + P.radius + D))) := by
  set L := Submodule.span ℤ (Set.range b)
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup))
  set t : Finset Space := Q.image Quotient.out
  set A : Space → Set Space := fun r => ⋃ w ∈ (L : Set Space), closedBall (r + w) P.radius
  have hsub : packingRegion P ∩ ball p R ⊆ ⋃ r ∈ t, A r ∩ ball p R := by
    rintro x ⟨hx, hxp⟩
    simp only [packingRegion, packedBall, hcent, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨_, ⟨c, hc, w, hw, rfl⟩, hxw⟩ := hx
    set r := Quotient.out (QuotientAddGroup.mk (s := L.toAddSubgroup) c)
    have hrt : r ∈ t := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc)
    have hrc : -r + c ∈ L := by
      have : (QuotientAddGroup.mk (s := L.toAddSubgroup) r) = QuotientAddGroup.mk c :=
        QuotientAddGroup.out_eq' _
      exact QuotientAddGroup.eq.1 this
    refine Set.mem_biUnion hrt ⟨?_, hxp⟩
    simp only [A, Set.mem_iUnion]
    refine ⟨-r + c + w, L.add_mem hrc hw, ?_⟩
    have : r + (-r + c + w) = c + w := by abel
    rwa [this]
  have hcard : t.card ≤ Q.card := Finset.card_image_le
  calc volume (packingRegion P ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b))
      ≤ (∑ r ∈ t, volume (A r ∩ ball p R)) * ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        mul_le_mul_left ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)) _
    _ = ∑ r ∈ t, volume (A r ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _r ∈ t, volume (closedBall (0 : Space) P.radius) *
          volume (ball (0 : Space) (R + P.radius + D)) :=
        Finset.sum_le_sum fun r _ =>
          volume_coset_balls_inter_ball_mul_le b hD P.radius r p R
    _ = (t.card : ENNReal) * (volume (closedBall (0 : Space) P.radius) *
          volume (ball (0 : Space) (R + P.radius + D))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q.card : ENNReal) * (volume (closedBall (0 : Space) P.radius) *
          volume (ball (0 : Space) (R + P.radius + D))) :=
        mul_le_mul_left (by exact_mod_cast hcard) _

open scoped Classical in
/- **Periodic packings, density in one ball.** In the setting of
`volume_packingRegion_inter_ball_mul_le` with `D ≥ 0`, the density in `B(p, R)` is at most
`N · vol(B_ρ) / covol(Λ) · (1 + (ρ + D)/R)⁴`. -/
theorem finiteRadiusDensity_le (P : Packing)
    (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space)
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (p : Space)
    (R : PositiveRadius) :
    finiteRadiusDensity P p R ≤ ENNReal.ofReal
      (((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
        (volume (ball (0 : Space) P.radius)).toReal / latticeDet (basisEquiv b) *
        (1 + (P.radius + D) / R) ^ 4) := by
  set N : ℕ := (offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card
  set V : ℝ := (volume (ball (0 : Space) P.radius)).toReal
  set cv : ℝ := latticeDet (basisEquiv b)
  set u : ℝ := (volume (ball (0 : Space) 1)).toReal
  set a : ℝ := P.radius + D
  have hR : (0 : ℝ) < R := R.2
  have ha : 0 ≤ a := add_nonneg P.radius_pos.le hD0
  have hcv : 0 < cv := latticeDet_pos _
  have hu : 0 < u := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hball : ∀ (x : Space) {r : ℝ}, 0 ≤ r →
      volume (ball x r) = ENNReal.ofReal (r ^ 4 * u) := by
    intro x r hr
    rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hr 4), ENNReal.ofReal_toReal measure_ball_ne_top]
  have hcl : volume (closedBall (0 : Space) P.radius) = ENNReal.ofReal V := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, ENNReal.ofReal_toReal measure_ball_ne_top]
  have hmain := volume_packingRegion_inter_ball_mul_le P b offsets hcent hD p R
  rw [hcl, hball 0 (by linarith : (0 : ℝ) ≤ R + P.radius + D)] at hmain
  set m := volume (packingRegion P ∩ ball p R)
  have hm : m ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hV,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  rw [finiteRadiusDensity]
  change m / _ ≤ _
  rw [← ENNReal.ofReal_toReal hm, hball p hR.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have hfac : (1 + a / R) ^ 4 * R ^ 4 = (R + a) ^ 4 := by
    rw [← mul_pow]; congr 1; field_simp
  have hRa : R + P.radius + D = R + a := by ring
  rw [hRa] at hmain
  calc m.toReal = m.toReal * cv / cv := by field_simp
    _ ≤ N * (V * ((R + a) ^ 4 * u)) / cv := by gcongr
    _ = N * V / cv * (1 + a / R) ^ 4 * (R ^ 4 * u) := by
        rw [← hfac]; field_simp

open scoped Classical in
/- Every periodic packing in `ℝ⁴` with centers `⋃_{c ∈ F} (c + Λ)` has upper density at most
`N · vol(B_ρ) / covol(Λ)`, where `N` is the number of cosets of `Λ = span ℤ {bᵢ}` met by `F`. -/
theorem periodicUpperDensityLe (P : Packing) (b : Module.Basis (Fin 4) ℝ Space)
    (offsets : Finset Space)
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space)) :
    upperDensity P ≤ ENNReal.ofReal
      (((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
        (volume (Metric.ball (0 : Space) P.radius)).toReal / latticeDet (basisEquiv b)) := by
  obtain ⟨D₀, hD₀⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall (0 : Space)
  set D := max D₀ 0
  have hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D :=
    hD₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hD0 : 0 ≤ D := le_max_right _ _
  set K : ℝ := ((offsets.image
      (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
    (volume (ball (0 : Space) P.radius)).toReal / latticeDet (basisEquiv b)
  have hle : ∀ R : PositiveRadius, centeredRadiusDensity P R ≤
      ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ 4) := fun R =>
    iSup_le fun p => finiteRadiusDensity_le P b offsets hcent hD0 hD p R
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hcoe : Tendsto (fun R : PositiveRadius => (R : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun x => ⟨⟨max x 1, by positivity⟩, fun R hR =>
      (le_max_left x 1).trans (Subtype.coe_le_coe.2 hR)⟩
  have ht : Tendsto (fun R : PositiveRadius => ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ 4))
      atTop (nhds (ENNReal.ofReal K)) := by
    have h := (((tendsto_const_nhds (x := P.radius + D)).div_atTop hcoe).const_add 1).pow 4
      |>.const_mul K
    simpa using ENNReal.tendsto_ofReal h
  calc upperDensity P = limsup (centeredRadiusDensity P) atTop := rfl
    _ ≤ limsup (fun R : PositiveRadius =>
          ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ 4)) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = ENNReal.ofReal K := ht.limsup_eq

/-- **Cohn–Elkies density bound for periodic packings in dimension four.** For every
nonempty periodic sphere packing `P` in `ℝ⁴` of radius `ρ` and every Schwartz function
`f : 𝓢(ℝ⁴, ℂ)` with `Re f(y) ≤ 0` for `‖y‖ ≥ 2ρ`, `Re 𝓕 f ≥ 0` everywhere, and
`Re 𝓕 f(0) > 0`, the upper density of `P` satisfies
`upperDensity P ≤ vol(B_ρ) · Re f(0) / Re 𝓕 f(0)`.

Source: [H. Cohn and N. Elkies, *New upper bounds on sphere packings I* (Theorem 3.1,
pp. 694–695)][cohn2003sphere]. -/
theorem upperDensity_le_of_isPeriodic_cohnElkies {P : Packing}
    (hP : P.IsPeriodic) (hne : P.centers.Nonempty) (f : SchwartzMap Space ℂ)
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0)
    (hFf : ∀ ξ, 0 ≤ (FourierTransform.fourier (⇑f) ξ).re)
    (hF0 : 0 < (FourierTransform.fourier (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space) P.radius)).toReal * (f 0).re /
        (FourierTransform.fourier (⇑f) 0).re) := by
  classical
  obtain ⟨b, offsets, hcent, hbound⟩ := cohnElkies_bound_of_isPeriodic hP hne
  refine (periodicUpperDensityLe P b offsets hcent).trans (ENNReal.ofReal_le_ofReal ?_)
  set N : ℝ := ((offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ)
  set V := (volume (Metric.ball (0 : Space) P.radius)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hdet := latticeDet_pos (basisEquiv b)
  have h := hbound f hf hFf
  rw [div_le_div_iff₀ hdet hF0]
  calc N * V * (FourierTransform.fourier (⇑f) 0).re =
        V * (N * (FourierTransform.fourier (⇑f) 0).re) := by ring
    _ ≤ V * (latticeDet (basisEquiv b) * (f 0).re) := mul_le_mul_of_nonneg_left h hV
    _ = V * (f 0).re * latticeDet (basisEquiv b) := by ring

end Packing

end MathlibExt.Geometry.PeriodicPackingDensity
