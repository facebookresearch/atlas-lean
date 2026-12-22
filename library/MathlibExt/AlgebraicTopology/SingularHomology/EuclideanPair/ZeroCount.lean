/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanPair.Decomposition
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Counting zeros with the local degree

A continuous self-map `J` of `ℝˢ` whose zeros form a finite set `Z` inside the ball `B(p, R)`,
which is homotopic to `y ↦ y - p` through maps with no zeros outside `B(p, R)`, and which is
differentiable at each zero with injective derivatives joined by paths of injective linear maps,
has exactly one zero.

The proof computes the map induced by `J` on `H_s(ℝˢ, ℝˢ ∖ closedBall p R) → H_s(ℝˢ, ℝˢ ∖ {0})` in
two ways: by homotopy invariance it is that of `y ↦ y - p`, which carries a generator to a
generator; by additivity it is the number of zeros times one common local contribution.

## References

* [A. Hatcher, *Algebraic Topology* (§2.2, Proposition 2.30 and its proof, p.
  136)][hatcher2022online]
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology AlgebraicTopology Metric

namespace MathlibExt.AlgebraicTopology.EuclideanPair

variable {s : ℕ}

private theorem pairMap_comp (f g : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {A B C : Set (EuclideanSpace ℝ (Fin s))} (hf : MapsTo f A B) (hg : MapsTo g B C) :
    pairMap f hf ≫ pairMap g hg = pairMap (g.comp f) (hg.comp hf) :=
  by ext <;> rfl

private theorem pairMap_id {A : Set (EuclideanSpace ℝ (Fin s))} :
    pairMap (ContinuousMap.id _) (mapsTo_id A) = 𝟙 _ :=
  by ext <;> rfl

private theorem pairMap_congr {f g : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s))}
    {A B : Set (EuclideanSpace ℝ (Fin s))} (h : f = g) (hf : MapsTo f A B) :
    pairMap f hf = pairMap g (h ▸ hf) := by
  subst h; rfl

/-- **Translation by `-v`.** For `v ∈ ℝˢ`, the continuous map `y ↦ y - v` of `ℝˢ`.

Source: introduced here. -/
def translate (v : EuclideanSpace ℝ (Fin s)) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun y => y - v, by fun_prop⟩

/-- **Value of a translation.** For `v, y ∈ ℝˢ`, `translate v y = y - v`.

Source: derived here. -/
@[simp] theorem translate_apply (v y : EuclideanSpace ℝ (Fin s)) : translate v y = y - v := rfl

private theorem mapsTo_translate (v : EuclideanSpace ℝ (Fin s)) :
    MapsTo (translate v) ({v} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := fun y hy h =>
  hy (by simpa [sub_eq_zero] using h)

private theorem mapsTo_translate_neg (v : EuclideanSpace ℝ (Fin s)) :
    MapsTo (translate (-v)) ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({v} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := fun y hy h =>
  hy (by simpa using h)

/- Translation induces an isomorphism on local homology. -/
private theorem isIso_Hs_map_translate (v : EuclideanSpace ℝ (Fin s)) :
    IsIso ((Hs s).map (pairMap (translate v) (mapsTo_translate v))) := by
  have h1 : (translate (-v)).comp (translate v) = ContinuousMap.id _ := by
    ext y i; simp
  have h2 : (translate v).comp (translate (-v)) = ContinuousMap.id _ := by
    ext y i; simp
  have : IsIso (pairMap (translate v) (mapsTo_translate v)) :=
    ⟨⟨pairMap (translate (-v)) (mapsTo_translate_neg v),
      by rw [pairMap_comp]; exact (pairMap_congr h1 _).trans pairMap_id,
      by rw [pairMap_comp]; exact (pairMap_congr h2 _).trans pairMap_id⟩⟩
  infer_instance

/- An automorphism of `ℤ` sends `1` to `1` or `-1`. -/
private theorem int_iso_one (e : AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of ℤ) :
    e.hom (1 : ℤ) = 1 ∨ e.hom (1 : ℤ) = -1 := by
  have hmul : ∀ n : ℤ, e.hom n = n * e.hom (1 : ℤ) := by
    intro n
    have := map_zsmul e.hom.hom n (1 : ℤ)
    simpa using this
  have h1 : e.hom (e.inv (1 : ℤ)) = 1 := by
    rw [← ConcreteCategory.comp_apply, e.inv_hom_id]; rfl
  rw [hmul] at h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h1 |>.elim (fun h => Or.inl h.2)
    (fun h => Or.inr h.2)

/-! ### Localization and linearization at a zero -/

/-- **The radial retraction onto a ball about `0`.** For `δ : ℝ` and `w ∈ ℝˢ`,
`shrink δ w = (δ / max δ ‖w‖) • w`.

Source: introduced here. -/
def shrink (δ : ℝ) (w : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  (δ / max δ ‖w‖) • w

/-- **Continuity of the radial retraction.** For `δ > 0`, the map `shrink δ` of `ℝˢ` is continuous.

Source: derived here. -/
theorem continuous_shrink {δ : ℝ} (hδ : 0 < δ) :
    Continuous (shrink δ : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)) := by
  unfold shrink
  have : ∀ w : EuclideanSpace ℝ (Fin s), max δ ‖w‖ ≠ 0 := fun w =>
    (lt_of_lt_of_le hδ (le_max_left _ _)).ne'
  fun_prop (disch := exact this _)

private theorem shrink_coeff_pos {δ : ℝ} (hδ : 0 < δ) (w : EuclideanSpace ℝ (Fin s)) :
    0 < δ / max δ ‖w‖ :=
  div_pos hδ (lt_of_lt_of_le hδ (le_max_left _ _))

/-- **The radial retraction fixes its ball.** For `δ > 0` and `w ∈ ℝˢ` with `‖w‖ ≤ δ`,
`shrink δ w = w`.

Source: derived here. -/
theorem shrink_of_norm_le {δ : ℝ} {w : EuclideanSpace ℝ (Fin s)} (hδ : 0 < δ) (h : ‖w‖ ≤ δ) :
    shrink δ w = w := by
  rw [shrink, max_eq_left h, div_self hδ.ne', one_smul]

/-- **The radial retraction lands in its ball.** For `δ > 0` and `w ∈ ℝˢ`, `‖shrink δ w‖ ≤ δ`.

Source: derived here. -/
theorem norm_shrink_le {δ : ℝ} (hδ : 0 < δ) (w : EuclideanSpace ℝ (Fin s)) :
    ‖shrink δ w‖ ≤ δ := by
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_pos (shrink_coeff_pos hδ w)]
  have hm : 0 < max δ ‖w‖ := lt_of_lt_of_le hδ (le_max_left _ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le

private theorem shrink_ne_zero {δ : ℝ} (hδ : 0 < δ) {w : EuclideanSpace ℝ (Fin s)} (hw : w ≠ 0) :
    shrink δ w ≠ 0 :=
  smul_ne_zero (shrink_coeff_pos hδ w).ne' hw

/-- **Localization of a map at a point.** For a continuous map `J : ℝˢ → ℝˢ`, a point `z ∈ ℝˢ` and
`δ > 0`, the continuous map `y ↦ J (z + shrink δ (y - z))`.

Source: introduced here. -/
def localize (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    (z : EuclideanSpace ℝ (Fin s)) {δ : ℝ} (hδ : 0 < δ) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun y => J (z + shrink δ (y - z)), J.continuous.comp
    (continuous_const.add ((continuous_shrink hδ).comp (continuous_id.sub continuous_const)))⟩

private theorem localize_apply_of_mem (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {z y : EuclideanSpace ℝ (Fin s)} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ closedBall z δ) :
    localize J z hδ y = J y := by
  change J (z + shrink δ (y - z)) = J y
  rw [shrink_of_norm_le hδ (by rwa [← dist_eq_norm]), add_sub_cancel]

/-- **A localization has no zeros off its center.** Let `J : ℝˢ → ℝˢ` be continuous, `z ∈ ℝˢ` and
`δ > 0`. If `J y ≠ 0` for every `y ≠ z` in `closedBall z δ`, then the localization of `J` at `z`
maps `ℝˢ ∖ {z}` into `ℝˢ ∖ {0}`.

Source: derived here. -/
theorem mapsTo_localize (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {z : EuclideanSpace ℝ (Fin s)} {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ y ∈ closedBall z δ, y ≠ z → J y ≠ 0) :
    MapsTo (localize J z hδ) ({z} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
  intro y hy h
  have hyz : y - z ≠ 0 := sub_ne_zero.2 hy
  refine hJ (z + shrink δ (y - z)) ?_ ?_ h
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact norm_shrink_le hδ _
  · intro h'
    exact shrink_ne_zero hδ hyz (by simpa using congrArg (· - z) h')

/-- **A linear map centered at a point.** For a continuous linear map `A : ℝˢ →L[ℝ] ℝˢ` and
`z ∈ ℝˢ`, the continuous map `y ↦ A (y - z)`.

Source: introduced here. -/
def linearAt (A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (z : EuclideanSpace ℝ (Fin s)) : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun y => A (y - z), by fun_prop⟩

/-- **A centered injective linear map vanishes only at its center.** For an injective continuous
linear map `A : ℝˢ →L[ℝ] ℝˢ`, a set `Z ⊆ ℝˢ` and `z ∈ Z`, the map `y ↦ A (y - z)` sends `ℝˢ ∖ Z`
into `ℝˢ ∖ {0}`.

Source: derived here. -/
theorem mapsTo_linearAt {A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    (hA : Function.Injective A) (z : EuclideanSpace ℝ (Fin s)) {Z : Set (EuclideanSpace ℝ (Fin s))}
    (hz : z ∈ Z) :
    MapsTo (linearAt A z) Zᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
  intro y hy h
  have : A (y - z) = A 0 := by rw [map_zero]; exact h
  have := sub_eq_zero.1 (hA this)
  exact hy (this ▸ hz)

/- The blow-up homotopy `t ↦ t⁻¹ J (z + t w)`, extended at `t = 0` by the derivative. -/
private def blowUp (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    (A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)) (z : EuclideanSpace ℝ (Fin s))
    (δ : ℝ) (q : unitInterval × EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  if (q.1 : ℝ) = 0 then A (shrink δ (q.2 - z))
  else (q.1 : ℝ)⁻¹ • J (z + (q.1 : ℝ) • shrink δ (q.2 - z))

private theorem continuous_blowUp (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)} {z : EuclideanSpace ℝ (Fin s)}
    {δ : ℝ} (hδ : 0 < δ) (hJz : J z = 0) (hA : HasFDerivAt J A z) :
    Continuous (blowUp J A z δ) := by
  have hsh := continuous_shrink (s := s) hδ
  have hg : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      A (shrink δ (q.2 - z)) := by fun_prop
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases ht₀ : (q₀.1 : ℝ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η₁, hη₁, h₁⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (by positivity)
    have hlo := hA.isLittleO.def (c := ε / (2 * δ)) (by positivity)
    obtain ⟨η₂, hη₂, h₂⟩ := Metric.eventually_nhds_iff.1 hlo
    refine ⟨min η₁ (η₂ / δ), by positivity, fun q hq => ?_⟩
    have hq₁ : dist q q₀ < η₁ := lt_of_lt_of_le hq (min_le_left _ _)
    have hq₂ : dist q q₀ < η₂ / δ := lt_of_lt_of_le hq (min_le_right _ _)
    have hK₀ : blowUp J A z δ q₀ = A (shrink δ (q₀.2 - z)) := by simp [blowUp, ht₀]
    rw [hK₀]
    by_cases ht : (q.1 : ℝ) = 0
    · have : blowUp J A z δ q = A (shrink δ (q.2 - z)) := by simp [blowUp, ht]
      rw [this]
      exact lt_trans (h₁ hq₁) (by linarith)
    · have hK : blowUp J A z δ q =
          (q.1 : ℝ)⁻¹ • J (z + (q.1 : ℝ) • shrink δ (q.2 - z)) := by simp [blowUp, ht]
      rw [hK]
      set t : ℝ := (q.1 : ℝ)
      set w := shrink δ (q.2 - z)
      have ht0 : 0 < t := lt_of_le_of_ne q.1.2.1 (Ne.symm ht)
      have hw : ‖w‖ ≤ δ := norm_shrink_le hδ _
      have htδ : t * δ < η₂ := by
        have hdq : dist (q.1 : ℝ) (q₀.1 : ℝ) ≤ dist q q₀ := by
          rw [Prod.dist_eq, ← Subtype.dist_eq]; exact le_max_left _ _
        have : dist (q.1 : ℝ) (q₀.1 : ℝ) < η₂ / δ := lt_of_le_of_lt hdq hq₂
        rw [ht₀, Real.dist_eq, sub_zero, abs_of_pos ht0] at this
        rwa [lt_div_iff₀ hδ] at this
      have hx : dist (z + t • w) z < η₂ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw ht0.le) htδ
      have hest := h₂ hx
      rw [hJz, sub_zero, add_sub_cancel_left, map_smul] at hest
      have h3 : ‖t⁻¹ • J (z + t • w) - A w‖ ≤ ε / 2 := by
        have : t⁻¹ • J (z + t • w) - A w = t⁻¹ • (J (z + t • w) - t • A w) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hest
        calc t⁻¹ * ‖J (z + t • w) - t • A w‖ ≤ t⁻¹ * (ε / (2 * δ) * (t * ‖w‖)) :=
              mul_le_mul_of_nonneg_left hest (inv_nonneg.2 ht0.le)
          _ = ε / (2 * δ) * ‖w‖ := by field_simp
          _ ≤ ε / (2 * δ) * δ := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = ε / 2 := by field_simp
      calc dist (t⁻¹ • J (z + t • w)) (A (shrink δ (q₀.2 - z)))
          ≤ dist (t⁻¹ • J (z + t • w)) (A w) + dist (A w) (A (shrink δ (q₀.2 - z))) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            refine add_lt_add_of_le_of_lt (by rwa [dist_eq_norm]) (h₁ hq₁)
        _ = ε := add_halves ε
  · have hev : blowUp J A z δ =ᶠ[𝓝 q₀] fun q =>
        (q.1 : ℝ)⁻¹ • J (z + (q.1 : ℝ) • shrink δ (q.2 - z)) := by
      have : ∀ᶠ q in 𝓝 q₀, (q.1 : ℝ) ≠ 0 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne ht₀
      filter_upwards [this] with q hq
      simp [blowUp, hq]
    refine ContinuousAt.congr ?_ hev.symm
    have hc : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin s) => (q.1 : ℝ)⁻¹) q₀ :=
      ((continuous_subtype_val.comp continuous_fst).continuousAt).inv₀ ht₀
    exact hc.smul (J.continuous.continuousAt.comp (by fun_prop))

/-- **Local linearization.** Let `J : ℝˢ → ℝˢ` be continuous, `z ∈ ℝˢ` and `δ > 0`, with `J z = 0`
and `J y ≠ 0` for every `y ≠ z` in `closedBall z δ`. If `J` has an injective derivative `A` at
`z`, then the localization of `J` at `z` and the map `y ↦ A (y - z)` induce the same map
`H_s(ℝˢ, ℝˢ ∖ {z}; ℤ) → H_s(ℝˢ, ℝˢ ∖ {0}; ℤ)`.

Source: derived here, from the homotopy `t ↦ t⁻¹ J (z + t w)` that ends at the derivative; the
local degree is that of [A. Hatcher, *Algebraic Topology* (§2.2, Proposition 2.30, p.
136)][hatcher2022online]. -/
theorem Hs_map_localize (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {z : EuclideanSpace ℝ (Fin s)} {δ : ℝ} (hδ : 0 < δ) (hJz : J z = 0)
    (hJ : ∀ y ∈ closedBall z δ, y ≠ z → J y ≠ 0)
    {A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)} (hA : HasFDerivAt J A z)
    (hinj : Function.Injective A) :
    (Hs s).map (pairMap (localize J z hδ) (mapsTo_localize J hδ hJ)) =
      (Hs s).map (pairMap (linearAt A z) (mapsTo_linearAt hinj z (mem_singleton z))) := by
  have hsh := continuous_shrink (s := s) hδ
  let M : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
    ⟨fun y => A (shrink δ (y - z)), by fun_prop⟩
  have hAne : ∀ w : EuclideanSpace ℝ (Fin s), w ≠ 0 → A w ≠ 0 := fun w hw h =>
    hw (hinj (h.trans (map_zero A).symm))
  have hM : MapsTo M ({z} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := fun y hy =>
    hAne _ (shrink_ne_zero hδ (sub_ne_zero.2 hy))
  let K : ContinuousMap.Homotopy M (localize J z hδ) :=
    { toFun := blowUp J A z δ
      continuous_toFun := continuous_blowUp J hδ hJz hA
      map_zero_left := fun y => by simp [blowUp, M]
      map_one_left := fun y => by simp [blowUp, localize] }
  have hK : ∀ t, MapsTo (fun y => K (t, y)) ({z} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t y hy
    have hyz : y - z ≠ 0 := sub_ne_zero.2 hy
    change blowUp J A z δ (t, y) ≠ 0
    by_cases ht : (t : ℝ) = 0
    · simp only [blowUp, ht, ite_true]
      exact hAne _ (shrink_ne_zero hδ hyz)
    · simp only [blowUp, ht, ite_false]
      have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      refine smul_ne_zero (inv_ne_zero ht) (hJ _ ?_ ?_)
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0]
        calc (t : ℝ) * ‖shrink δ (y - z)‖ ≤ 1 * δ :=
              mul_le_mul t.2.2 (norm_shrink_le hδ _) (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      · intro h
        have : (t : ℝ) • shrink δ (y - z) = 0 := by simpa using congrArg (· - z) h
        exact smul_ne_zero ht (shrink_ne_zero hδ hyz) this
  let L : ContinuousMap.Homotopy M (linearAt A z) :=
    { toFun := fun q => A ((1 - (q.1 : ℝ)) • shrink δ (q.2 - z) + (q.1 : ℝ) • (q.2 - z))
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by simp [M]
      map_one_left := fun y => by simp [linearAt] }
  have hL : ∀ t, MapsTo (fun y => L (t, y)) ({z} : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t y hy
    have hyz : y - z ≠ 0 := sub_ne_zero.2 hy
    change A ((1 - (t : ℝ)) • shrink δ (y - z) + (t : ℝ) • (y - z)) ≠ 0
    refine hAne _ ?_
    have hc := shrink_coeff_pos hδ (y - z)
    rw [shrink, smul_smul, ← add_smul]
    refine smul_ne_zero ?_ hyz
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    rcases eq_or_lt_of_le h2 with h | h
    · rw [← h]; simp only [sub_zero, one_mul, add_zero]; exact hc.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg h1 hc.le) h).ne'
  rw [← Hs_map_eq_of_homotopy K hK hM (mapsTo_localize J hδ hJ),
    Hs_map_eq_of_homotopy L hL hM (mapsTo_linearAt hinj z (mem_singleton z))]

/-! ### The count -/

/- Finitely many points are separated by some positive radius. -/
private theorem exists_separated
    (Z : Finset (EuclideanSpace ℝ (Fin s))) : ∃ δ > 0, Separated Z δ := by
  classical
  let D := (Z ×ˢ Z).filter (fun q => q.1 ≠ q.2)
  by_cases hD : D.Nonempty
  · let m := (D.image fun q => dist q.1 q.2).min' (hD.image _)
    have hm : 0 < m := by
      obtain ⟨q, hq, hqm⟩ := Finset.mem_image.1 ((D.image fun q => dist q.1 q.2).min'_mem
        (hD.image _))
      change 0 < (D.image fun q => dist q.1 q.2).min' (hD.image _)
      rw [← hqm]
      exact dist_pos.2 (Finset.mem_filter.1 hq).2
    refine ⟨m / 2, by positivity, fun z hz z' hz' hzz' => ?_⟩
    have : m ≤ dist z z' := Finset.min'_le _ _ (Finset.mem_image.2
      ⟨(z, z'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hzz'⟩, rfl⟩)
    linarith
  · refine ⟨1, one_pos, fun z hz z' hz' hzz' => absurd ⟨(z, z'), ?_⟩ hD⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hzz'⟩

/-- **Moving the center and the linear part.** Let `p ∈ ℝˢ`, `z ∈ B(p, R)`, and let `γ` be a path
of injective continuous linear maps of `ℝˢ`. Then the maps `y ↦ γ 0 (y - z)` and `y ↦ γ 1 (y - p)`
induce the same map `H_s(ℝˢ, ℝˢ ∖ closedBall p R; ℤ) → H_s(ℝˢ, ℝˢ ∖ {0}; ℤ)`.

Source: derived here, from the homotopy `y ↦ γ t (y - ((1 - t) z + t p))`. -/
theorem Hs_map_linearAt_eq {p z : EuclideanSpace ℝ (Fin s)} {R : ℝ} (hz : z ∈ ball p R)
    (γ : C(unitInterval, EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)))
    (hγ : ∀ t, Function.Injective (γ t)) :
    (Hs s).map (pairMap (linearAt (γ 0) z)
        (mapsTo_linearAt (hγ 0) z (ball_subset_closedBall hz))) =
      (Hs s).map (pairMap (linearAt (γ 1) p)
        (mapsTo_linearAt (hγ 1) p (mem_closedBall_self (le_of_lt
          (lt_of_le_of_lt dist_nonneg hz))))) := by
  let c : unitInterval → EuclideanSpace ℝ (Fin s) := fun t => (1 - (t : ℝ)) • z + (t : ℝ) • p
  have hc : ∀ t, c t ∈ closedBall p R := by
    intro t
    have h1 : c t - p = (1 - (t : ℝ)) • (z - p) := by
      simp only [c, smul_sub, sub_smul, one_smul]; abel
    rw [mem_closedBall, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 t.2.2)]
    have : ‖z - p‖ < R := by rwa [← dist_eq_norm]
    nlinarith [t.2.1, t.2.2, norm_nonneg (z - p)]
  let K : ContinuousMap.Homotopy (linearAt (γ 0) z) (linearAt (γ 1) p) :=
    { toFun := fun q => γ q.1 (q.2 - c q.1)
      continuous_toFun := by
        refine (γ.continuous.comp continuous_fst).clm_apply ?_
        exact continuous_snd.sub (by fun_prop)
      map_zero_left := fun y => by simp [c, linearAt]
      map_one_left := fun y => by simp [c, linearAt] }
  have hK : ∀ t, MapsTo (fun y => K (t, y)) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ :=
    fun t => mapsTo_linearAt (hγ t) (c t) (hc t)
  exact Hs_map_eq_of_homotopy K hK _ _

private theorem Hs_map_linearAt_eq' {p z : EuclideanSpace ℝ (Fin s)} {R : ℝ} (hz : z ∈ ball p R)
    {A₀ A₁ : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    (hA₀ : Function.Injective A₀) (hA₁ : Function.Injective A₁)
    (γ : C(unitInterval, EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)))
    (hγ0 : γ 0 = A₀) (hγ1 : γ 1 = A₁) (hγ : ∀ t, Function.Injective (γ t)) :
    (Hs s).map (pairMap (linearAt A₀ z) (mapsTo_linearAt hA₀ z (ball_subset_closedBall hz))) =
      (Hs s).map (pairMap (linearAt A₁ p) (mapsTo_linearAt hA₁ p (mem_closedBall_self
        (le_of_lt (lt_of_le_of_lt dist_nonneg hz))))) := by
  subst hγ0 hγ1
  exact Hs_map_linearAt_eq hz γ hγ

/-- **Counting zeros with the local degree.** Let `J` be a continuous self-map of `ℝˢ` whose zeros
form a finite set `Z` inside the open ball `B(p, R)`, with `R > 0`, and which has no zeros outside
the closed ball. Suppose `J` induces the same map `H_s(ℝˢ, ℝˢ ∖ closedBall p R; ℤ) →
H_s(ℝˢ, ℝˢ ∖ {0}; ℤ)` as `y ↦ y - p`, and `J` is differentiable at each zero with derivatives joined
pairwise by paths of injective linear maps. Then `J` has exactly one zero.

Source: derived here: the degree of `J` on the ball is that of `y ↦ y - p`, a unit, and by
[A. Hatcher, *Algebraic Topology* (§2.2, Proposition 2.30, p. 136)][hatcher2022online] it is also
the number of zeros times the common local degree. -/
theorem card_eq_one_of_Hs_map_eq (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R)
    (J : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    (Z : Finset (EuclideanSpace ℝ (Fin s))) (hZ : ∀ y, J y = 0 ↔ y ∈ Z)
    (hZp : ∀ z ∈ Z, z ∈ ball p R)
    (hB : MapsTo J (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (hτ : MapsTo (translate p) (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (hJτ : (Hs s).map (pairMap J hB) = (Hs s).map (pairMap (translate p) hτ))
    (A : EuclideanSpace ℝ (Fin s) → (EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)))
    (hA : ∀ z ∈ Z, HasFDerivAt J (A z) z)
    (hjoin : ∀ z ∈ Z, ∀ z' ∈ Z, ∃ γ : C(unitInterval,
      EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)),
      γ 0 = A z ∧ γ 1 = A z' ∧ ∀ t, Function.Injective (γ t)) :
    Z.card = 1 := by
  classical
  have hinj : ∀ z ∈ Z, Function.Injective (A z) := fun z hz => by
    obtain ⟨γ, h0, -, hγ⟩ := hjoin z hz z hz
    rw [← h0]; exact hγ 0
  have hpB : p ∈ closedBall p R := mem_closedBall_self hR.le
  -- the class of the ball
  have hiso := isIso_Hs_map_ballIncl p hR.le
  set c := (inv ((Hs s).map (ballIncl p hR.le))) ((punctureIso p).inv (1 : ℤ)) with hcdef
  have hc : (Hs s).map (ballIncl p hR.le) c = (punctureIso p).inv (1 : ℤ) := by
    rw [hcdef, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl
  set g := (Hs s).map (pairMap (translate p) hτ) c with hgdef
  have hg : (punctureIso 0).hom g = 1 ∨ (punctureIso 0).hom g = -1 := by
    have hfac : pairMap (translate p) hτ =
        ballIncl p hR.le ≫ pairMap (translate p) (mapsTo_translate p) :=
      by ext <;> rfl
    have := isIso_Hs_map_translate p
    let e : AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of ℤ := (punctureIso p).symm ≪≫
      asIso ((Hs s).map (pairMap (translate p) (mapsTo_translate p))) ≪≫ punctureIso 0
    have he : e.hom (1 : ℤ) = (punctureIso 0).hom g := by
      rw [hgdef, hfac, Functor.map_comp, ConcreteCategory.comp_apply, hc]
      rfl
    rw [← he]
    exact int_iso_one e
  -- the zeros
  obtain ⟨δ, hδ, hsep⟩ := exists_separated Z
  have hJZ : MapsTo J (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := fun y hy h => hy ((hZ y).1 h)
  have hZB : (Z : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedBall p R := fun z hz =>
    ball_subset_closedBall (hZp z hz)
  have hfac2 : pairMap J hB = complIncl hZB ≫ pairMap J hJZ :=
    by ext <;> rfl
  have hJloc : ∀ z : Z, ∀ y ∈ closedBall (z : EuclideanSpace ℝ (Fin s)) δ,
      y ≠ z → J y ≠ 0 := by
    intro z y hy hyz hJy
    have h1 := hsep y ((hZ y).1 hJy) z z.2 hyz
    rw [mem_closedBall] at hy
    linarith
  have hadd := Hs_map_pairMap_eq_sum hsep hδ J hJZ (fun z => localize J (z : _) hδ)
    (fun z => mapsTo_localize J hδ (hJloc z))
    (fun z y hy => localize_apply_of_mem J hδ (ball_subset_closedBall hy))
    ((Hs s).map (complIncl hZB) c)
  have hgsum : g = (Hs s).map (pairMap J hJZ) ((Hs s).map (complIncl hZB) c) := by
    rw [hgdef, ← hJτ, hfac2, Functor.map_comp, ConcreteCategory.comp_apply]
  rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
  · exfalso
    have : g = 0 := by
      rw [hgsum, hadd]
      subst hZe
      simp
    rw [this, map_zero] at hg
    rcases hg with h | h <;> simp at h
  · let T := (Hs s).map (pairMap (linearAt (A z₀) p)
      (mapsTo_linearAt (hinj z₀ hz₀) p hpB)) c
    have hterm : ∀ z : Z, (Hs s).map (pairMap (localize J (z : _) hδ)
        (mapsTo_localize J hδ (hJloc z)))
        ((Hs s).map (complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z.2)))
          ((Hs s).map (complIncl hZB) c)) = T := by
      intro z
      have hJz : J z = 0 := (hZ z).2 z.2
      rw [Hs_map_localize J hδ hJz (hJloc z) (hA z z.2) (hinj z z.2)]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      have hcomp : complIncl hZB ≫ complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z.2))
          ≫ pairMap (linearAt (A z) z) (mapsTo_linearAt (hinj z z.2) z (mem_singleton _)) =
          pairMap (linearAt (A z) z) (mapsTo_linearAt (hinj z z.2) z
            (ball_subset_closedBall (hZp z z.2))) :=
        by ext <;> rfl
      rw [hcomp]
      obtain ⟨γ, h0, h1, hγ⟩ := hjoin z z.2 z₀ hz₀
      rw [Hs_map_linearAt_eq' (hZp z z.2) (hinj z z.2) (hinj z₀ hz₀) γ h0 h1 hγ]
    have hgT : g = Z.card • T := by
      rw [hgsum, hadd, Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe]
    rw [hgT, map_nsmul] at hg
    have hcard : (Z.card : ℤ) * (punctureIso 0).hom T = 1 ∨
        (Z.card : ℤ) * (punctureIso 0).hom T = -1 := by
      simpa [nsmul_eq_mul] using hg
    have : (Z.card : ℤ) = 1 ∨ (Z.card : ℤ) = -1 := by
      rcases hcard with h | h
      · exact (Int.eq_one_or_neg_one_of_mul_eq_one h)
      · exact (Int.eq_one_or_neg_one_of_mul_eq_neg_one h).imp id id
    rcases this with h | h
    · exact_mod_cast h
    · have : (0 : ℤ) ≤ Z.card := Int.natCast_nonneg _
      omega

end MathlibExt.AlgebraicTopology.EuclideanPair
