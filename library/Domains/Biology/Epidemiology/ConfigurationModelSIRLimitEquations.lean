/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR

/-!
# The limit equations for the configuration-model SIR epidemic

`limit_equations` proves the sign and uniqueness of the interior zero of the infective
half-edge function, and the existence, uniqueness and limit of the solution of the
scalar equation in Janson, Luczak and Windridge (2014, Theorem 2.6(a)–(b)).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Set

private lemma degreeSum_partition {n : ℕ} (d : Fin n → ℕ) (x : Fin n → Fin 3) :
    degreeSum d x 0 + degreeSum d x 1 + degreeSum d x 2 = ∑ i, d i := by
  classical
  calc
    _ = ∑ c : Fin 3, degreeSum d x c := by rw [Fin.sum_univ_three, add_assoc]
    _ = ∑ c : Fin 3, ∑ i : Fin n, if x i = c then d i else 0 := by
      simp only [degreeSum, Finset.sum_filter]
    _ = _ := by rw [Finset.sum_comm]; simp

private lemma degreeLimits {d : (n : ℕ) → Fin n → ℕ} {x : (n : ℕ) → Fin n → Fin 3}
    {p : ℕ → ℝ} {αS αI αR lam μ μS μI μR ρ : ℝ}
    (h : Conditions d x p αS αI αR lam μ μS μI μR ρ) :
    μ = μS + μI + μR ∧ μS = αS * lam ∧ 0 ≤ μR := by
  refine ⟨?_, ?_, ge_of_tendsto h.d4R (Eventually.of_forall fun n => by positivity)⟩
  · apply tendsto_nhds_unique h.d4
    refine ((h.d4S.add h.d4I).add h.d4R).congr fun n => ?_
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, degreeSum_partition]
    push_cast
    congr 1
  · apply tendsto_nhds_unique h.d4S
    refine (h.d1S.mul h.d3).congr' ?_
    filter_upwards [h.d1S.eventually_const_lt h.αS_pos] with n hn
    have hcount : (count 0 (x n) : ℝ) ≠ 0 := by
      intro he
      simp [he] at hn
    rw [mul_comm, div_mul_div_comm, mul_comm _ (n : ℝ), mul_div_mul_right _ _ hcount]

private lemma powerSeries_bound {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) : ‖a k * x ^ k‖ ≤ a k := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha k) (pow_nonneg hx.1 _))]
  exact mul_le_of_le_one_right (ha k) (pow_le_one₀ hx.1 hx.2)

private lemma convexOn_powerSeries {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => ∑' k, a k * x ^ k) := by
  have hsum (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Summable (fun k => a k * x ^ k) :=
    hs.of_norm_bounded (powerSeries_bound ha hx)
  refine ⟨convex_Icc _ _, fun {x} hx {y} hy {u v} hu hv huv => ?_⟩
  have hxy := (convex_Icc (0 : ℝ) 1) hx hy hu hv huv
  have hterm (k : ℕ) :=
    ((convexOn_pow k : ConvexOn ℝ (Ici (0 : ℝ)) (fun t => t ^ k)).smul (ha k)).2
      hx.1 hy.1 hu hv huv
  simp only [smul_eq_mul] at hterm ⊢
  calc
    _ ≤ ∑' k, (u * (a k * x ^ k) + v * (a k * y ^ k)) :=
      (hsum _ hxy).tsum_le_tsum hterm (((hsum x hx).mul_left u).add ((hsum y hy).mul_left v))
    _ = _ := by rw [((hsum x hx).mul_left u).tsum_add ((hsum y hy).mul_left v),
      tsum_mul_left, tsum_mul_left]

private lemma concave_sign {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc 0 1)) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (h₀ : g 0 < 0) (h₁ : 0 < g 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, g r = 0 ∧
      (∀ x ∈ Ioc r 1, 0 < g x) ∧ (∀ x ∈ Ioo 0 r, g x < 0) := by
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc zero_le_one hcont ⟨h₀.le, h₁.le⟩
  have hr' : r ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact hr.1.lt_of_ne (by rintro rfl; linarith)
    · exact hr.2.lt_of_ne (by rintro rfl; linarith)
  refine ⟨r, hr', hgr, ?_, ?_⟩
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hx₁
    · exact h₁
    have h := hg.slope_anti_adjacent hr (right_mem_Icc.mpr zero_le_one) hx.1 hx₁
    rw [hgr, sub_zero, le_div_iff₀ (sub_pos.mpr hx.1), div_mul_eq_mul_div,
      div_le_iff₀ (sub_pos.mpr hx₁)] at h
    by_contra! hn
    exact (mul_pos (sub_pos.mpr (hn.trans_lt h₁)) (sub_pos.mpr hx.1)).not_ge
      (h.trans (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hx₁.le)))
  · intro x hx
    have h := hg.slope_anti_adjacent (show x ∈ Icc (0 : ℝ) 1 from
      ⟨hx.1.le, (hx.2.trans hr'.2).le⟩) (right_mem_Icc.mpr zero_le_one) hx.2 hr'.2
    rw [hgr, sub_zero, le_div_iff₀ (sub_pos.mpr hx.2)] at h
    exact neg_pos.mp ((mul_pos (div_pos h₁ (sub_pos.mpr hr'.2)) (sub_pos.mpr hx.2)).trans_le
      (by simpa only [zero_sub] using h))

private lemma eventually_le_of_initial_deriv_neg {φ : ℝ → ℝ} {v : ℝ} (hv : v < 0)
    (hd : HasDerivWithinAt φ v (Ici 0) 0) :
    ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), φ t ≤ φ 0 := by
  have hs : Tendsto (slope φ 0) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 v) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    apply nhdsWithin_mono
    intro t ht
    exact ⟨ht.le, by simpa using ht.ne'⟩
  have he := eventually_nhdsWithin_iff.mp (hs.eventually (gt_mem_nhds hv))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with t ht ht₀
  rcases ht₀.eq_or_lt with rfl | hpos
  · exact le_rfl
  · have hn := ht hpos
    rw [slope_def_field, sub_zero, div_lt_iff₀ hpos, zero_mul] at hn
    linarith

private lemma eqOn_of_timeChange {g A θ φ v : ℝ → ℝ} {r : ℝ}
    (hg : ∀ x ∈ Ioc r 1, 0 < g x)
    (hv : ∀ x ∈ Ioc r 1, v x = -g x)
    (hA : ∀ x ∈ Ioi r, HasDerivAt A (g (min x 1))⁻¹ x)
    (hinj : InjOn A (Ioi r)) (hθ : Continuous θ)
    (hθ₀ : θ 0 = 1) (hθr : ∀ t, r < θ t) (hθlt : ∀ t > 0, θ t < 1)
    (hAθ : ∀ t, A (θ t) = -t)
    (hφ₀ : φ 0 = 1) (hφ : ∀ t ∈ Ici 0, HasDerivWithinAt φ (v (φ t)) (Ici 0) t) :
    EqOn φ θ (Ici 0) := by
  have hφc : ContinuousOn φ (Ici 0) := fun t ht => (hφ t ht).continuousWithinAt
  let E : Set (Ici (0 : ℝ)) := {t | φ t = θ t}
  have hclosed : IsClosed E := isClosed_eq hφc.domRestrict (hθ.comp continuous_subtype_val)
  have hopen : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have htq : φ t = θ t := ht
    have hlower : ∀ᶠ s in 𝓝[Ici 0] (t : ℝ), r < φ s :=
      (hφc t t.property).eventually (lt_mem_nhds (htq ▸ hθr t))
    have hupper : ∀ᶠ s in 𝓝[Ici 0] (t : ℝ), φ s ≤ 1 := by
      rcases t.property.eq_or_lt with ht₀ | ht₀
      · have hr₁ : r < 1 := hφ₀ ▸ ht₀.symm ▸ (htq ▸ hθr t)
        have hd := hφ 0 (by simp)
        rw [hφ₀, hv 1 ⟨hr₁, le_rfl⟩] at hd
        simpa only [← ht₀, hφ₀] using eventually_le_of_initial_deriv_neg
          (neg_lt_zero.mpr (hg 1 ⟨hr₁, le_rfl⟩)) hd
      · exact ((hφc t t.property).eventually (gt_mem_nhds (htq ▸ hθlt t ht₀))).mono
          fun s hs => hs.le
    obtain ⟨U, hU, hmap⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hlower.and hupper)
    obtain ⟨a, b, ⟨hat, htb⟩, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    have hJmap : MapsTo φ (Ioo a b ∩ Ici 0) (Ioc r 1) :=
      fun _ hs => hmap ⟨hJ hs.1, hs.2⟩
    rw [nhds_subtype_eq_comap]
    refine mem_of_superset (preimage_mem_comap (Ioo_mem_nhds hat htb)) ?_
    intro s hs
    have hst : (s : ℝ) ∈ Ioo a b ∩ Ici 0 := ⟨hs, s.property⟩
    have htt : (t : ℝ) ∈ Ioo a b ∩ Ici 0 := ⟨⟨hat, htb⟩, t.property⟩
    have hseg : uIcc (s : ℝ) t ⊆ Ioo a b ∩ Ici 0 :=
      ((ordConnected_Ioo.inter ordConnected_Ici).uIcc_subset hst htt)
    let F : ℝ → ℝ := fun y => A (φ y) + y
    have hder (y : ℝ) (hy : y ∈ uIcc (s : ℝ) t) :
        HasDerivWithinAt F 0 (Ici 0) y := by
      have hyφ := hJmap (hseg hy)
      have hd := ((hA (φ y) hyφ.1).comp_hasDerivWithinAt y (hφ y (hseg hy).2)).add
        (hasDerivAt_id y).hasDerivWithinAt
      simpa [F, Pi.add_def, Function.comp_def, min_eq_left hyφ.2, hv _ hyφ,
        inv_mul_cancel₀ (hg _ hyφ).ne'] using hd
    have hconst : ∀ y ∈ uIcc (s : ℝ) t, F y = F (min (s : ℝ) t) := by
      apply constant_of_has_deriv_right_zero
      · exact fun y hy => (hder y hy).continuousWithinAt.mono (fun z hz => (hseg hz).2)
      · exact fun y hy => (hder y (Ico_subset_Icc_self hy)).mono
          (Ici_subset_Ici.mpr (hseg (Ico_subset_Icc_self hy)).2)
    have he := (hconst s left_mem_uIcc).trans (hconst t right_mem_uIcc).symm
    apply hinj (hJmap hst).1 (hθr s)
    dsimp only [F] at he
    rw [htq, hAθ] at he
    rw [hAθ]
    linarith
  let : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hE : E = univ := (show IsClopen E from ⟨hclosed, hopen⟩).eq_univ
    ⟨⟨0, le_rfl⟩, hφ₀.trans hθ₀.symm⟩
  exact fun t ht => show (⟨t, ht⟩ : Ici (0 : ℝ)) ∈ E by rw [hE]; trivial

private lemma exists_trajectory {g v : ℝ → ℝ} {r C : ℝ} (hr : r < 1) (hC : 0 < C)
    (hcont : ContinuousOn g (Icc 0 1)) (hr₀ : 0 ≤ r)
    (hg : ∀ x ∈ Ioc r 1, 0 < g x)
    (hbound : ∀ x ∈ Ioc r 1, g x ≤ C * (x - r))
    (hv : ∀ x ∈ Ioc r 1, v x = -g x) :
    ∃ θ : ℝ → ℝ, θ 0 = 1 ∧ (∀ t ∈ Ici 0, HasDerivWithinAt θ (v (θ t)) (Ici 0) t) ∧
      (∀ φ : ℝ → ℝ, φ 0 = 1 → (∀ t ∈ Ici 0, HasDerivWithinAt φ (v (φ t)) (Ici 0) t) →
        EqOn φ θ (Ici 0)) ∧
      (∀ t, 0 ≤ t → θ t ∈ Ioc r 1) ∧ AntitoneOn θ (Ici 0) ∧ Tendsto θ atTop (𝓝 r) := by
  let w : ℝ → ℝ := fun x => (g (min x 1))⁻¹
  let A : ℝ → ℝ := fun x => ∫ z in (1 : ℝ)..x, w z
  have hmin (x : ℝ) (hx : x ∈ Ioi r) : min x 1 ∈ Ioc r 1 :=
    ⟨lt_min hx hr, min_le_right _ _⟩
  have hw : ContinuousOn w (Ioi r) :=
    (hcont.comp (continuous_id.min continuous_const).continuousOn
      (fun x hx => ⟨hr₀.trans (hmin x hx).1.le, (hmin x hx).2⟩)).inv₀
      (fun x hx => (hg _ (hmin x hx)).ne')
  have hA (x : ℝ) (hx : x ∈ Ioi r) : HasDerivAt A (w x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hw.mono (ordConnected_Ioi.uIcc_subset hr hx)).intervalIntegrable
      (hw.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hw.continuousAt (Ioi_mem_nhds hx))
  have hAc : ContinuousOn A (Ioi r) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn A (Ioi r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi r) hAc fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hA x hx).deriv]
    exact inv_pos.mpr (hg _ (hmin x hx))
  have hA₁ : A 1 = 0 := intervalIntegral.integral_same
  -- Compare the primitive with a logarithm at the interior zero.
  let L : ℝ → ℝ := fun x => C⁻¹ * Real.log (x - r)
  have hL (x : ℝ) (hx : x ∈ Ioi r) : HasDerivAt L (C⁻¹ * (x - r)⁻¹) x := by
    simpa [L, Function.comp_def] using
      (((Real.hasDerivAt_log (sub_pos.mpr hx).ne').comp x
        ((hasDerivAt_id x).sub_const r)).const_mul C⁻¹)
  have hcomp : MonotoneOn (A - L) (Ioc r 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc r 1)
      ((hAc.mono Ioc_subset_Ioi_self).sub fun x hx => (hL x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ((hA x (interior_subset hx).1).sub
        (hL x (interior_subset hx).1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : x ∈ Ioc r 1 := interior_subset hx
    rw [((hA x hx'.1).sub (hL x hx'.1)).deriv]
    dsimp [w]
    rw [min_eq_left hx'.2, sub_nonneg, ← mul_inv]
    exact inv_anti₀ (hg x hx') (hbound x hx')
  have hlow (t : ℝ) (ht : t ≤ 0) : ∃ x ∈ Ioc r 1, A x ≤ t := by
    let x := r + (1 - r) * Real.exp (C * t)
    have hx : x ∈ Ioc r 1 := by
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hC.le ht)
      exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hr) (Real.exp_pos _)),
        by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hr.le) he]⟩
    have hlog : Real.log (x - r) = Real.log (1 - r) + C * t := by
      have he : x - r = (1 - r) * Real.exp (C * t) := by dsimp [x]; ring
      rw [he, Real.log_mul (sub_pos.mpr hr).ne' (Real.exp_ne_zero _), Real.log_exp]
    have h := hcomp hx (show 1 ∈ Ioc r 1 from ⟨hr, le_rfl⟩) hx.2
    change A x - C⁻¹ * Real.log (x - r) ≤ A 1 - C⁻¹ * Real.log (1 - r) at h
    rw [hlog, hA₁, mul_add, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h
    exact ⟨x, hx, by linarith⟩
  have hsurj : Function.Surjective (fun x : Ioi r => A x) := by
    intro t
    obtain ⟨x, hx, hxt⟩ := hlow (min t 0) (min_le_right _ _)
    let y := 1 + max t 0 * g 1
    have hg₁ := hg 1 ⟨hr, le_rfl⟩
    have hy : 1 ≤ y := le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) hg₁.le)
    have hyA : A y = max t 0 := by
      calc
        A y = ∫ z in (1 : ℝ)..y, (g 1)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [uIcc_of_le hy] at hz
          simp [w, min_eq_right hz.1]
        _ = max t 0 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [y]
          field_simp [hg₁.ne']
          ring
    have hxy : x ≤ y := hx.2.trans hy
    have hsub : Icc x y ⊆ Ioi r := fun z hz => hx.1.trans_le hz.1
    obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc hxy (hAc.mono hsub)
      ⟨hxt.trans (min_le_left _ _), hyA ▸ le_max_left _ _⟩
    exact ⟨⟨z, hsub hz⟩, hzt⟩
  let e : Ioi r ≃o ℝ :=
    StrictMono.orderIsoOfSurjective (fun x : Ioi r => A x)
      (fun x y hxy => hmono x.property y.property hxy) hsurj
  let θ : ℝ → ℝ := fun t => (e.symm (-t) : Ioi r)
  have hθr (t : ℝ) : r < θ t := (e.symm (-t)).property
  have hθc : Continuous θ :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_neg)
  have hAθ (t : ℝ) : A (θ t) = -t := e.apply_symm_apply (-t)
  have hθ₀ : θ 0 = 1 := hmono.injOn (hθr 0) hr (by rw [hAθ, hA₁, neg_zero])
  have hθanti : StrictAnti θ := fun _ _ hst => e.symm.strictMono (neg_lt_neg hst)
  have hθmem (t : ℝ) (ht : 0 ≤ t) : θ t ∈ Ioc r 1 :=
    ⟨hθr t, hθ₀ ▸ hθanti.antitone ht⟩
  have hθlt (t : ℝ) (ht : 0 < t) : θ t < 1 := hθ₀ ▸ hθanti ht
  refine ⟨θ, hθ₀, ?_, ?_, hθmem, hθanti.antitone.antitoneOn _, ?_⟩
  · intro t ht
    have hd := HasDerivAt.of_local_left_inverse
      (hθc.continuousAt : ContinuousAt θ t) ((hA _ (hθr t)).neg)
      (neg_ne_zero.mpr (inv_ne_zero (hg _ (hmin _ (hθr t))).ne'))
      (Eventually.of_forall fun s => by
        change -A (θ s) = s
        rw [hAθ, neg_neg])
    simpa [w, min_eq_left (hθmem t ht).2, hv _ (hθmem t ht)] using hd.hasDerivWithinAt
  · exact fun φ hφ₀ hφ => eqOn_of_timeChange hg hv hA hmono.injOn hθc hθ₀ hθr hθlt hAθ hφ₀ hφ
  · refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun t => hx.trans (hθr t),
      fun x hx => ?_⟩
    filter_upwards [eventually_gt_atTop (-A x)] with t ht
    apply lt_of_not_ge
    intro he
    have := hmono.monotoneOn hx (hθr t) he
    rw [hAθ] at this
    linarith

/-- **The limit equations** (Janson, Luczak and Windridge 2014, Theorem 2.6(a)–(b)). Assume the
degree conditions (D1)–(D6) (`Conditions`, with limits `α_S, α_I, α_R`, degree law `p` of mean
`λ`, and degree-sum limits `μ, μ_S, μ_I, μ_R`), `β > 0`, `ρ ≥ 0` and `μ_I > 0`. Then (a) there
is a unique `θ_∞ ∈ (0, 1)` with `h_I(θ_∞) = 0`; moreover `h_I > 0` on `(θ_∞, 1]` and `h_I < 0`
on `(0, θ_∞)`; and (b) there is a solution `θ` of `θ' = -β θ p_I(θ)`, `θ_0 = 1` on `[0, ∞)`, any
two such solutions agree on `[0, ∞)`, and it takes values in `(θ_∞, 1]`, is antitone on
`[0, ∞)` and tends to `θ_∞`.

Source: Janson, Luczak and Windridge (2014), Theorem 2.6. -/
public theorem limit_equations (d : (n : ℕ) → Fin n → ℕ) (x₀ : (n : ℕ) → Fin n → Fin 3)
    (p : ℕ → ℝ) (αS αI αR lam μ μS μI μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hμI : 0 < μI) :
    ∃ θinf : ℝ, θinf ∈ Set.Ioo 0 1 ∧ hI αS μ μR β ρ p θinf = 0 ∧
      (∀ θ ∈ Set.Ioc θinf 1, 0 < hI αS μ μR β ρ p θ) ∧
      (∀ θ ∈ Set.Ioo 0 θinf, hI αS μ μR β ρ p θ < 0) ∧
      (∀ θ' ∈ Set.Ioo (0 : ℝ) 1, hI αS μ μR β ρ p θ' = 0 → θ' = θinf) ∧
      ∃ θ : ℝ → ℝ, IsThetaSolution αS μ μR β ρ p θ ∧
        (∀ θ' : ℝ → ℝ, IsThetaSolution αS μ μR β ρ p θ' → Set.EqOn θ' θ (Set.Ici 0)) ∧
        (∀ t, 0 ≤ t → θ t ∈ Set.Ioc θinf 1) ∧ AntitoneOn θ (Set.Ici 0) ∧
        Tendsto θ atTop (𝓝 θinf)
    := by
  obtain ⟨hμ, hμS, hμR⟩ := degreeLimits hcond
  let a (k : ℕ) : ℝ := (k : ℝ) * p k
  let B (x : ℝ) : ℝ := ∑' k : ℕ, a (k + 1) * x ^ k
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (Nat.cast_nonneg _) (hcond.p_nonneg _)
  have hsa : Summable a := hcond.hasSum_mean.summable
  have hsa' : Summable (fun k : ℕ => a (k + 1)) := (summable_nat_add_iff 1).mpr hsa
  have hB : ContinuousOn B (Icc 0 1) :=
    continuousOn_tsum (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn)
      hsa' fun k _ hx => powerSeries_bound (fun n => ha (n + 1)) hx k
  have hBc : ConvexOn ℝ (Icc 0 1) B := convexOn_powerSeries (fun k => ha (k + 1)) hsa'
  have hB₀ : B 0 = p 1 := by
    dsimp only [B]
    rw [tsum_eq_single 0]
    · simp [a]
    · intro k hk
      simp [zero_pow hk]
  have hB₁ : B 1 = lam := by
    have h := hsa.tsum_eq_zero_add
    have htotal : ∑' k, a k = lam := hcond.hasSum_mean.tsum_eq
    simpa [B, a, ← htotal] using h.symm
  have hshift (x : ℝ) (hx : x ∈ Icc 0 1) : hS αS p x = x * (αS * B x) := by
    have hs : Summable (fun k => a k * x ^ k) := hsa.of_norm_bounded (powerSeries_bound ha hx)
    change αS * (∑' k, a k * x ^ k) = x * (αS * B x)
    rw [hs.tsum_eq_zero_add]
    simp only [a, Nat.cast_zero, zero_mul, zero_add]
    simp only [B, a, pow_succ', mul_left_comm _ x, tsum_mul_left]
  let g (x : ℝ) : ℝ := β / μ * ((μ + μ * ρ / β) * x - αS * B x - (μR + μ * ρ / β))
  have hμpos := hcond.μ_pos
  have hscale : 0 < β / μ := div_pos hβ hμpos
  have hg : ConcaveOn ℝ (Icc 0 1) g :=
    (((((concaveOn_id (convex_Icc (0 : ℝ) 1)).smul
      (by positivity : 0 ≤ μ + μ * ρ / β)).sub (hBc.smul hcond.αS_pos.le)).sub
      (convexOn_const (μR + μ * ρ / β) (convex_Icc _ _))).smul hscale.le)
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.mul (((continuous_const.mul continuous_id).continuousOn.sub
      (continuousOn_const.mul hB)).sub continuousOn_const)
  have hg₀ : g 0 < 0 := by
    dsimp only [g]
    rw [hB₀, mul_zero, zero_sub, sub_eq_add_neg, ← neg_add, mul_neg, neg_lt_zero]
    apply mul_pos hscale
    have hα := hcond.αS_pos
    have hp₁ := hcond.p_nonneg 1
    rcases hcond.d6 with hp | hρ' | hμR'
    · exact add_pos_of_pos_of_nonneg (mul_pos hcond.αS_pos hp) (by positivity)
    · have := div_pos (mul_pos hcond.μ_pos hρ') hβ
      positivity
    · positivity
  have hg₁ : 0 < g 1 := by
    dsimp only [g]
    rw [hB₁, mul_one]
    exact mul_pos hscale (by linarith)
  obtain ⟨r, hr, hgr, hpos, hneg⟩ := concave_sign hgc hg hg₀ hg₁
  have hfactor (x : ℝ) (hx : x ∈ Icc 0 1) :
      hI αS μ μR β ρ p x = x * (μ / β) * g x := by
    rw [hI, hshift x hx]
    dsimp only [g]
    field_simp [hβ.ne', hcond.μ_pos.ne']
    ring
  have hsign (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < x * (μ / β) :=
    mul_pos hx.1 (div_pos hcond.μ_pos hβ)
  have hrzero : hI αS μ μR β ρ p r = 0 := by
    rw [hfactor r (Ioo_subset_Icc_self hr), hgr, mul_zero]
  refine ⟨r, hr, hrzero, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hr.1.trans hx.1, hx.2⟩
    rw [hfactor x (Ioc_subset_Icc_self hx')]
    exact mul_pos (hsign x hx') (hpos x hx)
  · intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, (hx.2.trans hr.2).le⟩
    rw [hfactor x (Ioc_subset_Icc_self hx')]
    exact mul_neg_of_pos_of_neg (hsign x hx') (hneg x hx)
  · intro x hx hz
    rw [hfactor x (Ioo_subset_Icc_self hx)] at hz
    have he := (mul_eq_zero.mp hz).resolve_left (hsign x (Ioo_subset_Ioc_self hx)).ne'
    rcases lt_trichotomy x r with hl | heq | hl
    · exact ((hneg x ⟨hx.1, hl⟩).ne he).elim
    · exact heq
    · exact ((hpos x ⟨hl, hx.2.le⟩).ne' he).elim
  · let v (x : ℝ) := -β * x * pI αS μ μR β ρ p x
    have hv (x : ℝ) (hx : x ∈ Ioc r 1) : v x = -g x := by
      have hx₀ : 0 < x := hr.1.trans hx.1
      dsimp only [v, pI]
      rw [hfactor x ⟨hx₀.le, hx.2⟩]
      field_simp [hβ.ne', hcond.μ_pos.ne', hx₀.ne']
    have hC : 0 < -g 0 / r := div_pos (neg_pos.mpr hg₀) hr.1
    have hbound (x : ℝ) (hx : x ∈ Ioc r 1) : g x ≤ (-g 0 / r) * (x - r) := by
      have h := hg.slope_anti_adjacent (left_mem_Icc.mpr zero_le_one)
        ⟨(hr.1.trans hx.1).le, hx.2⟩ hr.1 hx.1
      simpa [hgr, div_le_iff₀ (sub_pos.mpr hx.1)] using h
    obtain ⟨θ, hθ₀, hθ, huniq, hrange, hanti, hlim⟩ :=
      exists_trajectory hr.2 hC hgc hr.1.le hpos hbound hv
    exact ⟨θ, ⟨hθ₀, hθ⟩, fun φ hφ => huniq φ hφ.1 hφ.2, hrange, hanti, hlim⟩

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
