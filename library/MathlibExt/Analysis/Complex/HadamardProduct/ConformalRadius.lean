/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Complex.HadamardProduct.ExteriorCollar
import MathlibExt.Analysis.Complex.RiemannMapping
import MathlibExt.Analysis.Complex.NormalFamilies
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Order.IsLUB

/-!
# Nested conformal disks

Start with a holomorphic injection on an open disk about zero of radius greater
than one, fixing zero with derivative one. Two applications of the reciprocal-domain
construction give nested domains. For each prescribed derivative greater than one, take
the supremum of the parameters admitting that derivative, then use a normal
family to realize the limiting value.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "𝔻" => Metric.ball (0 : ℂ) 1

/-- `Metric.mem_ball_self` for the open unit disk. -/
private lemma center : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self zero_lt_one

/-- A holomorphic injection on the open unit disk fixing zero with positive real
derivative `d` there. -/
public structure DiskMap (f : ℂ → ℂ) (d : ℝ) : Prop where
  /-- Holomorphy on the open unit disk. -/
  holo : DifferentiableOn ℂ f 𝔻
  /-- Injectivity on the open unit disk. -/
  inj : Set.InjOn f 𝔻
  /-- The map fixes zero. -/
  zero : f 0 = 0
  /-- The specified derivative is positive. -/
  pos : 0 < d
  /-- The derivative at zero is `d`. -/
  deriv : HasDerivAt f (d : ℂ) 0

variable {f g : ℂ → ℂ} {d e : ℝ}

/-- Invert the map of `RiemannMappingWanted.riemannMapping_normalized` to parametrize a
bounded simply connected open set containing zero by a disk map. -/
private lemma disk_equiv {U : Set ℂ} (hU : IsOpen U) (hs : IsSimplyConnected U)
    (hb : Bornology.IsBounded U) (h₀ : (0 : ℂ) ∈ U) :
    ∃ f d, DiskMap f d ∧ f '' 𝔻 = U := by
  have hne : U ≠ Set.univ := by
    intro h
    rw [h] at hb
    exact hb.ediam_ne_top Metric.ediam_univ_of_noncompact
  obtain ⟨g, hg, hj, hz, him, hre, -⟩ :=
    RiemannMappingWanted.riemannMapping_normalized hU hs hne h₀
  let F := Function.invFunOn g U
  have he : F 0 = 0 := by
    simpa only [hz] using hj.injOn.leftInvOn_invFunOn h₀
  have hd : HasDerivAt F (((deriv g 0).re)⁻¹ : ℝ) 0 := by
    have h := Complex.hasDerivAt_invFunOn hU hg hj.injOn h₀
    have heq : ((deriv g 0).re : ℂ) = deriv g 0 := by
      apply Complex.ext <;> simp [him]
    rw [hz] at h
    rw [Complex.ofReal_inv, heq]
    exact h
  have hi : Set.BijOn F 𝔻 U := hj.invOn_invFunOn.symm.bijOn hj.surjOn.mapsTo_invFunOn hj.mapsTo
  refine ⟨F, _, ⟨?_, hi.injOn, he, inv_pos.mpr hre, hd⟩, hi.image_eq⟩
  rw [← hj.image_eq]
  rintro _ ⟨x, hx, rfl⟩
  exact (Complex.hasDerivAt_invFunOn hU hg hj.injOn hx).differentiableAt.differentiableWithinAt

/-- If a holomorphic map `f` on the open unit disk fixes zero with real derivative
`d` and has image in that of a disk map `g` with derivative `e`, it factors through `g`
on that disk by a holomorphic self-map fixing zero with derivative `d/e`.
The factor uses `Complex.hasDerivAt_invFunOn` for the inverse of `g`. -/
public theorem DiskMap.transition (hg : DiskMap g e) (hf : DifferentiableOn ℂ f 𝔻)
    (hz : f 0 = 0) (hd : HasDerivAt f (d : ℂ) 0) (hs : f '' 𝔻 ⊆ g '' 𝔻) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w 𝔻 ∧ Set.MapsTo w 𝔻 𝔻 ∧ w 0 = 0 ∧
      HasDerivAt w ((d / e : ℝ) : ℂ) 0 ∧ ∀ z ∈ 𝔻, g (w z) = f z := by
  let v := Function.invFunOn g 𝔻
  have hv : DifferentiableOn ℂ v (g '' 𝔻) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Complex.hasDerivAt_invFunOn Metric.isOpen_ball hg.holo hg.inj hx).differentiableAt
      |>.differentiableWithinAt
  have hm : Set.MapsTo f 𝔻 (g '' 𝔻) := Set.mapsTo_iff_image_subset.mpr hs
  refine ⟨v ∘ f, hv.comp hf hm, fun z h => Function.invFunOn_mem (hm h), ?_, ?_,
    fun z h => Function.invFunOn_eq (hm h)⟩
  · simp only [Function.comp_apply, hz]
    simpa only [hg.zero] using hg.inj.leftInvOn_invFunOn center
  · have hi := Complex.hasDerivAt_invFunOn Metric.isOpen_ball hg.holo hg.inj center
    rw [hg.zero, hg.deriv.deriv] at hi
    rw [Complex.ofReal_div, div_eq_inv_mul]
    have hi' : HasDerivAt v ((e : ℂ)⁻¹) (f 0) := by rw [hz]; exact hi
    exact hi'.comp 0 hd

private lemma radius_le (hg : DiskMap g e) (hf : DifferentiableOn ℂ f 𝔻)
    (hz : f 0 = 0) (hd : HasDerivAt f (d : ℂ) 0) (hs : f '' 𝔻 ⊆ g '' 𝔻) : d ≤ e := by
  obtain ⟨w, hw, hm, h0, hdw, -⟩ := hg.transition hf hz hd hs
  have h := Complex.norm_deriv_le_one_of_mapsTo_ball hw
    (show Set.MapsTo w 𝔻 (Metric.closedBall (w 0) 1) by
      rw [h0]
      exact hm.mono_right Metric.ball_subset_closedBall) zero_lt_one
  rw [hdw.deriv, Complex.norm_real, Real.norm_eq_abs] at h
  exact (div_le_one hg.pos).mp ((le_abs_self _).trans h)

private def domain (g : ℂ → ℂ) (r : ℝ) :=
  reciprocalDomain (g '' Metric.closedBall 0 r)

variable {r s R : ℝ}

private lemma domain_anti (g : ℂ → ℂ) (hrs : r ≤ s) : domain g s ⊆ domain g r :=
  reciprocalDomain.antitone (Set.image_mono (Metric.closedBall_subset_closedBall hrs))

private lemma domain_bounded (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (hz : f 0 = 0) : Bornology.IsBounded (domain f r) := by
  have hs := Metric.ball_subset_ball (x := (0 : ℂ)) hrR.le
  have ho := Complex.isOpen_image_of_injOn Metric.isOpen_ball (hf.mono hs) (hi.mono hs)
  exact reciprocalDomain.isBounded (Filter.mem_of_superset
    (ho.mem_nhds (show (0 : ℂ) ∈ f '' Metric.ball 0 r from
      ⟨0, Metric.mem_ball_self hr, hz⟩)) (Set.image_mono Metric.ball_subset_closedBall))

private lemma domain_map (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (hz : f 0 = 0) : ∃ g e, DiskMap g e ∧ g '' 𝔻 = domain f r := by
  exact disk_equiv (reciprocalDomain.isOpen ((isCompact_closedBall _ _).image_of_continuousOn
    (hf.continuousOn.mono (Metric.closedBall_subset_ball hrR))))
    (reciprocalDomain.isSimplyConnected hr hrR hf hi hz)
    (domain_bounded hr hrR hf hi hz) (reciprocalDomain.zero_mem _)

-- Only the derivative at zero is prescribed for the competing maps.
private def admissible (g : ℂ → ℂ) (d : ℝ) : Set ℝ :=
  {r ∈ Set.Ioo (0 : ℝ) 1 | ∃ H : ℂ → ℂ, DifferentiableOn ℂ H 𝔻 ∧ H 0 = 0 ∧
    HasDerivAt H (d : ℂ) 0 ∧ Set.MapsTo H 𝔻 (domain g r)}

private lemma small_admissible (hg : DiskMap g e) (hd : 0 < d) :
    (admissible g d).Nonempty := by
  have hc : ContinuousAt g 0 := (hg.holo.differentiableAt
    (Metric.isOpen_ball.mem_nhds center)).continuousAt
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hc (Metric.ball_mem_nhds (g 0) (inv_pos.mpr hd)))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr zero_lt_one)
  refine ⟨s, ⟨hs, (lt_min_iff.mp hs').2⟩, fun z => (d : ℂ) * z, by fun_prop, mul_zero _,
    by simpa using (hasDerivAt_id' (𝕜 := ℂ) 0).const_mul (d : ℂ), ?_⟩
  rintro z hz _ ⟨w, hw, rfl⟩ he
  have hw' : g w ∈ Metric.ball (g 0) d⁻¹ := h
    (Metric.closedBall_subset_ball (lt_min_iff.mp hs').1 hw)
  rw [hg.zero, Metric.mem_ball, dist_zero_right] at hw'
  rw [Metric.mem_ball, dist_zero_right] at hz
  have H := congrArg norm he
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, norm_one] at H
  have hdz : d * ‖z‖ ≤ d := by simpa using mul_le_mul_of_nonneg_left hz.le hd.le
  exact (ne_of_lt (calc
    d * ‖z‖ * ‖g w‖ ≤ d * ‖g w‖ := mul_le_mul_of_nonneg_right hdz (norm_nonneg _)
    _ < d * d⁻¹ := mul_lt_mul_of_pos_left hw' hd
    _ = 1 := mul_inv_cancel₀ hd.ne')) H

private lemma admit_bound (g : ℂ → ℂ) (d : ℝ) : BddAbove (admissible g d) :=
  ⟨1, fun _ hr => hr.1.2.le⟩

private lemma limit_admissible (hg : DiskMap g e) (hd : 0 < d) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H 𝔻 ∧ H 0 = 0 ∧ HasDerivAt H (d : ℂ) 0 ∧
      IsOpen (H '' 𝔻) ∧ H '' 𝔻 ⊆ reciprocalDomain (g '' Metric.ball 0 (sSup (admissible g d))) := by
  obtain ⟨u, hu, ht, h⟩ := exists_seq_tendsto_sSup (small_admissible hg hd) (admit_bound g d)
  choose F hF hz hD hM using fun n => (h n).2
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (domain_bounded (h 0).1.1 (h 0).1.2 hg.holo hg.inj hg.zero)
  have hb : 0 ≤ B := by
    simpa using hB (reciprocalDomain.zero_mem _)
  have hm : ∀ n, ∀ z ∈ 𝔻, ‖F n z‖ ≤ B := by
    intro n z hz'
    simpa using hB (domain_anti g (hu (Nat.zero_le n)) (hM n hz'))
  obtain ⟨φ, hφ, H, hH, hlim⟩ := NormalFamilies.montel Metric.isOpen_ball F hF
    (NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le Metric.isOpen_ball hb hm)
  have hH₀ : H 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at center)
    (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)) (f := Filter.atTop (α := ℕ))))
  have hH' : HasDerivAt H (d : ℂ) 0 := by
    have hlim' := (hlim.deriv (Filter.Eventually.of_forall (fun n => hF (φ n)))
      Metric.isOpen_ball).tendsto_at center
    have he : deriv H 0 = d := by
      refine tendsto_nhds_unique hlim' ?_
      simp only [Function.comp_apply, fun n => (hD n).deriv]
      exact tendsto_const_nhds
    rw [← he]
    exact (hH.differentiableAt (Metric.isOpen_ball.mem_nhds center)).hasDerivAt
  have ho : IsOpen (H '' 𝔻) := by
    rcases (hH.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | ho
    · have he : Filter.EventuallyEq (nhds (0 : ℂ)) H (fun _ => c) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds center) (fun z hz => hc z hz)
      have he' := hH'.unique ((hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq he)
      exact (Complex.ofReal_ne_zero.mpr hd.ne' he').elim
    · exact ho _ Set.Subset.rfl Metric.isOpen_ball
  refine ⟨H, hH, hH₀, hH', ho, ?_⟩
  rintro _ ⟨z, hz', rfl⟩ _ ⟨w, hw, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  obtain ⟨s, hs, hs'⟩ := exists_between hw
  have hs₁ : s < 1 := hs'.trans_le (csSup_le (small_admissible hg hd) (fun _ h => h.1.2.le))
  have hgo := Complex.isOpen_image_of_injOn Metric.isOpen_ball
    (hg.holo.mono (Metric.ball_subset_ball hs₁.le)) (hg.inj.mono (Metric.ball_subset_ball hs₁.le))
  have hmem : H z ∈ reciprocalDomain (g '' Metric.ball 0 s) := by
    apply (reciprocalDomain.isClosed hgo).mem_of_tendsto (hlim.tendsto_at hz')
    filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (lt_mem_nhds hs')] with n hn
    exact reciprocalDomain.antitone (Set.image_mono
      ((Metric.ball_subset_ball (show s ≤ u (φ n) from le_of_lt hn)).trans
        Metric.ball_subset_closedBall)) (hM _ hz')
  exact hmem _ (Set.mem_image_of_mem _ (by simpa using hs : w ∈ Metric.ball 0 s))

private lemma flip {U V : Set ℂ} (h : U ⊆ reciprocalDomain V) : V ⊆ reciprocalDomain U :=
  fun _ hv _ hu => by rw [mul_comm]; exact h hu _ hv

private lemma limit_inside (hg : DiskMap g e) (hr : r ∈ Set.Ioo (0 : ℝ) 1) {U : Set ℂ}
    (ho : IsOpen U) (h : U ⊆ reciprocalDomain (g '' Metric.ball 0 r)) : U ⊆ domain g r := by
  apply flip
  have hc : ContinuousOn g (closure (Metric.ball 0 r)) := by
    rw [closure_ball _ hr.1.ne']
    exact hg.holo.continuousOn.mono (Metric.closedBall_subset_ball hr.2)
  rw [← closure_ball _ hr.1.ne']
  exact hc.image_closure.trans (closure_minimal (flip h) (reciprocalDomain.isClosed ho))

private lemma double_domain {U : Set ℂ} (hz : 0 ∈ U) :
    reciprocalDomain (reciprocalDomain U) ⊆ U := by
  intro z h
  by_cases hn : z = 0
  · exact hn.symm ▸ hz
  rw [reciprocalDomain.mem_iff hn, reciprocalDomain.mem_iff (inv_ne_zero hn), inv_inv] at h
  exact not_not.mp h

private lemma limit_at_one (hR : 1 < R) (hf : ContinuousOn f (Metric.ball 0 R))
    (hi : Set.InjOn f (Metric.ball 0 R)) (hz : f 0 = 0) {U : Set ℂ} (ho : IsOpen U)
    (h : U ⊆ reciprocalDomain (domain f 1)) : U ⊆ f '' 𝔻 := by
  have hs : U ⊆ f '' Metric.closedBall 0 1 :=
    h.trans (double_domain ⟨0, Metric.mem_closedBall_self zero_le_one, hz⟩)
  have hsub : Metric.ball (0 : ℂ) R ∩ f ⁻¹' U ⊆ Metric.closedBall 0 1 :=
    fun _ hx => hi.mem_of_mem_image (Metric.closedBall_subset_ball hR) hx.1 (hs hx.2)
  have hin := interior_maximal hsub (hf.isOpen_inter_preimage Metric.isOpen_ball ho)
  rw [interior_closedBall _ one_ne_zero] at hin
  intro z hu
  obtain ⟨x, hx, rfl⟩ := hs hu
  exact ⟨x, hin ⟨Metric.closedBall_subset_ball hR hx, hu⟩, rfl⟩

private lemma not_larger (hg : DiskMap g e) (hd : 0 < d)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (he : r = sSup (admissible g d))
    {F : ℂ → ℂ} {D : ℝ} (hF : DiskMap F D) (hU : F '' 𝔻 = domain g r) : D ≤ d := by
  by_contra! h
  have hc := div_pos hd hF.pos
  have hc' := (div_lt_one hF.pos).mpr h
  have hs := Metric.closedBall_subset_ball (x := (0 : ℂ)) hc'
  have hK := (isCompact_closedBall _ _).image_of_continuousOn (hF.holo.continuousOn.mono hs)
  obtain ⟨s, hrs, hs', hsub⟩ := reciprocalDomain.enlarge hr.1.le hr.2 hg.holo.continuousOn hK
    (show F '' Metric.closedBall 0 (d / D) ⊆ domain g r by rw [← hU]; exact Set.image_mono hs)
  apply hrs.not_ge
  rw [he]
  apply le_csSup (admit_bound g d)
  let φ := fun z : ℂ => ((d / D : ℝ) : ℂ) * z
  have hm : Set.MapsTo φ 𝔻 (Metric.closedBall 0 (d / D)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [φ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    simpa using mul_le_mul_of_nonneg_left hz.le hc.le
  have hp : HasDerivAt φ ((d / D : ℝ) : ℂ) 0 := by
    simpa [φ] using (hasDerivAt_id' (𝕜 := ℂ) 0).const_mul ((d / D : ℝ) : ℂ)
  have hD : HasDerivAt F (D : ℂ) (φ 0) := by simpa [φ] using hF.deriv
  refine ⟨⟨hr.1.trans hrs, hs'⟩, F ∘ φ, hF.holo.comp (by unfold φ; fun_prop) (hm.mono_right hs),
    by simp [φ, hF.zero], ?_, fun z hz => hsub ⟨_, hm hz, rfl⟩⟩
  simpa only [← Complex.ofReal_mul, mul_div_cancel₀ _ hF.pos.ne'] using hD.comp 0 hp

private lemma prescribed (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hi : Set.InjOn f (Metric.ball 0 R)) (h1 : DiskMap f 1) (hg : DiskMap g e)
    (hU : g '' 𝔻 = domain f 1) (hd : 1 < d) :
    ∃ F : ℂ → ℂ, DiskMap F d ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, F '' 𝔻 = domain g r := by
  have hd' := zero_lt_one.trans hd
  let r := sSup (admissible g d)
  obtain ⟨s, hs⟩ := small_admissible hg hd'
  have hr : 0 < r := hs.1.1.trans_le (le_csSup (admit_bound g d) hs)
  have hr' : r ≤ 1 := csSup_le ⟨s, hs⟩ fun _ hx => hx.1.2.le
  obtain ⟨H, hH, hz, hD, ho, h⟩ := limit_admissible hg hd'
  have hlt : r < 1 := by
    apply lt_of_le_of_ne hr'
    intro he
    change H '' 𝔻 ⊆ reciprocalDomain (g '' Metric.ball 0 r) at h
    rw [he, hU] at h
    exact hd.not_ge (radius_le h1 hH hz hD (limit_at_one hR hf.continuousOn hi h1.zero ho h))
  obtain ⟨F, D, hF, hF'⟩ := domain_map hr hlt hg.holo hg.inj hg.zero
  have hle : d ≤ D := radius_le hF hH hz hD (by
    rw [hF']
    exact limit_inside hg ⟨hr, hlt⟩ ho h)
  have heq := le_antisymm hle (not_larger hg hd' ⟨hr, hlt⟩ rfl hF hF')
  exact ⟨F, heq.symm ▸ hF, r, ⟨hr, hlt⟩, hF'⟩

/-- Let `R > 1`, and suppose `f` is holomorphic and injective on the open disk of
radius `R` centered at zero, fixes zero, and has derivative one there. There is a family
of disk maps indexed by real `d ≥ 1`, starting at `f`, with derivative `d` at zero
and images nested in increasing order. -/
public theorem exists_nested_maps (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hi : Set.InjOn f (Metric.ball 0 R)) (hz : f 0 = 0) (hd : HasDerivAt f 1 0) :
    ∃ F : ℝ → ℂ → ℂ, F 1 = f ∧ (∀ d, 1 ≤ d → DiskMap (F d) d) ∧
      ∀ d e, 1 ≤ d → d ≤ e → F d '' 𝔻 ⊆ F e '' 𝔻 := by
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) hR.le
  have h1 : DiskMap f 1 :=
    ⟨hf.mono hsub, hi.mono hsub, hz, zero_lt_one, by simpa using hd⟩
  obtain ⟨g, e, hg, hU⟩ := domain_map zero_lt_one hR hf hi hz
  have hex (d : ℝ) : ∃ F, (d = 1 → F = f) ∧ (1 ≤ d → DiskMap F d) ∧
      (1 < d → ∃ r ∈ Set.Ioo (0 : ℝ) 1, F '' 𝔻 = domain g r) := by
    rcases lt_trichotomy d 1 with hl | rfl | hl
    · exact ⟨f, fun _ => rfl, fun h => (hl.not_ge h).elim, fun h => (hl.asymm h).elim⟩
    · exact ⟨f, fun _ => rfl, fun _ => h1, fun h => (lt_irrefl _ h).elim⟩
    · obtain ⟨F, hF, hF'⟩ := prescribed hR hf hi h1 hg hU hl
      exact ⟨F, fun h => (hl.ne' h).elim, fun _ => hF, fun _ => hF'⟩
  choose F hF hM hI using hex
  refine ⟨F, hF 1 rfl, hM, ?_⟩
  intro a b ha hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact Set.Subset.rfl
  obtain ⟨s, hs, he⟩ := hI b (ha.trans_lt hlt)
  rcases ha.eq_or_lt with rfl | ha'
  · rw [hF 1 rfl, he]
    apply flip
    exact (Set.image_mono (Metric.closedBall_subset_ball hs.2)).trans
      (hU.le.trans (reciprocalDomain.antitone (Set.image_mono Metric.ball_subset_closedBall)))
  obtain ⟨r, -, hr⟩ := hI a ha'
  rcases le_total s r with h | h
  · rw [hr, he]
    exact domain_anti g h
  have hMb := hM b (ha.trans hab)
  exact (hlt.not_ge (radius_le (hM a ha) hMb.holo hMb.zero hMb.deriv
    (by rw [he, hr]; exact domain_anti g h))).elim

end MathlibExt.Analysis.Complex.HadamardProduct
