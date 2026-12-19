/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Dynamics.EquilibriumStability
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import MathlibExt.Analysis.Calculus.HadamardLemma
import MathlibExt.Analysis.Calculus.ImplicitSolution
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.ScalarStability
import Mathlib.Tactic

/-!
# Transcritical bifurcation normal form

Division by the trivial branch gives a regular implicit equation. Its transverse zero
and the trivial equilibrium have opposite linearizations. The interval bounded by the two
zeros supplies global forward solutions witnessing instability even for a merely local field.
-/

open Set Filter Metric
open scoped Topology Interval
open MathlibExt.Dynamics.EquilibriumStability
open MathlibExt.Analysis.ODE

private abbrev StableAt (F : ℝ → ℝ) (a : ℝ) :=
  IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ => F) (Ici 0)) a univ

private abbrev AttractsNear (F : ℝ → ℝ) (a : ℝ) :=
  ∃ r > 0, IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ => F) (Ici 0)) a
    (Ioo (a - r) (a + r))

private theorem stable_of_neg {F : ℝ → ℝ} {a d : ℝ} (ha : F a = 0)
    (hd : HasDerivAt F d a) (hneg : d < 0) : StableAt F a ∧ AttractsNear F a := by
  obtain ⟨r, C, α, hr, hC, hα, hdec⟩ := ScalarStability.scalar_sign_decay_of_hasDerivAt ha hd hneg
  -- At time zero the solution has a right derivative; extend it linearly on the left
  -- before applying the two-sided derivative estimate.
  have bound (p : ℝ → ℝ) (hp : IsIntegralCurveOn p (fun _ => F) (Ici 0)) (hp₀ : |p 0 - a| < r)
      (t : ℝ) (ht : 0 ≤ t) : |p t - a| ≤ C * Real.exp (-(α * t)) * |p 0 - a| := by
    let q (s : ℝ) := if 0 ≤ s then p s else p 0 + s • F (p 0)
    have hq (s : ℝ) (hs : 0 ≤ s) : HasDerivAt q (F (q s)) s := by
      simpa only [q, ite_eq_left hs] using
        (BarrierDissipation.hasDerivAt_extend (F := fun u => F (p u)) hp hs)
    simpa only [q, ite_eq_left ht, ite_eq_left le_rfl] using
      hdec q hq (by simpa only [q, ite_eq_left le_rfl] using hp₀) t ht
  constructor
  · intro ε hε
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun p hp _ hp₀ t ht => ?_⟩
    have he : Real.exp (-(α * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ht))
    have hc := (lt_div_iff₀ hC).mp (hp₀.trans_le (min_le_right ..))
    calc |p t - a| ≤ _ := bound p hp (hp₀.trans_le (min_le_left ..)) t ht
      _ ≤ C * 1 * |p 0 - a| := by gcongr
      _ < ε := by linarith [mul_comm C |p 0 - a|]
  · refine ⟨r, hr, fun p hp hp₀ => ?_⟩
    have hclose : |p 0 - a| < r := abs_lt.mpr ⟨by linarith [hp₀.1], by linarith [hp₀.2]⟩
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * |p 0 - a|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C) |>.mul hexp |>.mul_const |p 0 - a|)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using squeeze_zero'
      (Eventually.of_forall fun t => abs_nonneg (p t - a))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => bound p hp hclose t ht) hlim

private theorem unstable_of_pos {F : ℝ → ℝ} {a b d : ℝ} (hab : a ≠ b) (ha : F a = 0)
    (hb : F b = 0) (hd : HasDerivAt F d a) (hpos : 0 < d) (hF : ContDiffOn ℝ 1 F (uIcc a b)) :
    ¬ StableAt F a := by
  obtain ⟨r, hr, hesc⟩ := ScalarStability.scalar_escape_of_hasDerivAt ha hd hpos
  intro hstab
  obtain ⟨δ, hδ, hs⟩ := hstab r hr
  obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  -- Choose the initial point on the side facing the other equilibrium: this gives a
  -- trapped global trajectory, not just a local segment leaving a neighborhood.
  have hab' : min a b < max a b := lt_of_le_of_ne (min_le_max) (by grind)
  have hc : a ∈ closure (Ioo (min a b) (max a b)) := by
    rw [closure_Ioo hab'.ne]; exact ⟨min_le_left .., le_max_left ..⟩
  obtain ⟨y, hy, hya⟩ := Metric.mem_closure_iff.mp hc (min r δ) (lt_min hr hδ)
  have hclose : |y - a| < min r δ := by simpa only [dist_comm a y, Real.dist_eq] using hya
  have hne : y ≠ a := by rcases le_total a b with h | h <;> grind
  have hlo : F (min a b) = 0 := by rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, ha, hb]
  have hhi : F (max a b) = 0 := by rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, ha, hb]
  obtain ⟨p, hp₀, -, hp⟩ := exists_forall_hasDerivAt_mem_Icc hab'.le hK hlo.ge hhi.le 0
    (Ioo_subset_Icc_self hy)
  have hstable := hs p (fun t ht => (hp t ht).hasDerivWithinAt) trivial
    (hp₀ ▸ hclose.trans_le (min_le_right ..))
  obtain ⟨hL, hR⟩ := hesc p hp
  have hdist := abs_lt.mp (hclose.trans_le (min_le_left ..))
  rcases lt_or_gt_of_ne hne with hy' | hy'
  · obtain ⟨t, ht, he⟩ := hR (hp₀ ▸ ⟨by linarith [hdist.1], hy'⟩)
    linarith [(abs_lt.mp (hstable t ht)).1]
  · obtain ⟨t, ht, he⟩ := hL (hp₀ ▸ ⟨hy', by linarith [hdist.2]⟩)
    linarith [(abs_lt.mp (hstable t ht)).2]

private abbrev window (r : ℝ) := Ioo (-r) r
private abbrev box (r : ℝ) := window r ×ˢ window r

private theorem box_basis {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (0, 0), P p) :
    ∃ r > 0, ∀ p ∈ box r, P p := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r, hr, fun p hp => hball p ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hp.1, hp.2⟩

private theorem window_basis {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ r > 0, ∀ x ∈ window r, P x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r, hr, fun x hx => hball x ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact hx

private noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (1, 0)

private theorem dx_has {f : ℝ × ℝ → ℝ} {x μ : ℝ} (h : DifferentiableAt ℝ f (x, μ)) :
    HasDerivAt (fun u => f (u, μ)) (dx f (x, μ)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x μ))

private theorem factor {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (box r))
    (hz : ∀ μ ∈ window r, f (0, μ) = 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 g (box r) ∧ ∀ p ∈ box r, f p = p.1 * g p := by
  let G (p : ℝ × ℝ) := segmentAverageFDeriv f (0, p.2) p
  have hzero : 0 ∈ window r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hc : Convex ℝ (box r) := (convex_Ioo ..).prod (convex_Ioo ..)
  have ho : IsOpen (box r) := isOpen_Ioo.prod isOpen_Ioo
  have hG : ContDiffOn ℝ 1 G (box r) := by
    have hD : ContDiffOn ℝ 1 (fderiv ℝ f) (box r) := hf.fderiv_of_isOpen ho (by norm_num)
    refine ContDiffOn.parametric_intervalIntegral (f := fun (p : ℝ × ℝ) (t : ℝ) =>
      fderiv ℝ f ((0, p.2) + t • (p - (0, p.2)))) ho ?_
    refine hD.comp (by fun_prop) fun z hz => ?_
    exact hc.add_smul_sub_mem (x := (0, z.1.2)) (y := z.1) ⟨hzero, hz.1.2⟩ hz.1
      (by simpa only [uIcc_of_le zero_le_one] using hz.2)
  refine ⟨fun p => G p (1, 0), hG.clm_apply contDiffOn_const, fun p hp => ?_⟩
  have h := hc.eq_add_segmentAverageFDeriv_apply_sub ho (hf.of_le (by norm_num))
    (a := (0, p.2)) ⟨hzero, hp.2⟩ hp
  have he : p - (0, p.2) = p.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
  simpa only [he, hz _ hp.2, zero_add, map_smul, smul_eq_mul, G] using h

private noncomputable abbrev lin (f : ℝ × ℝ → ℝ) (μ : ℝ) := deriv (fun x => f (x, μ)) 0
private noncomputable abbrev mixed (f : ℝ × ℝ → ℝ) := deriv (lin f) 0
private noncomputable abbrev curvature (f : ℝ × ℝ → ℝ) :=
  deriv (fun x => deriv (fun u => f (u, 0)) x) 0

private theorem slice_product {r : ℝ} {f g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (box r))
    (he : ∀ p ∈ box r, f p = p.1 * g p) {x μ : ℝ} (hx : x ∈ window r) (hm : μ ∈ window r) :
    HasDerivAt (fun u => f (u, μ)) (g (x, μ) + x * dx g (x, μ)) x := by
  have h := dx_has (((hg (x, μ) ⟨hx, hm⟩).contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hm⟩)).differentiableAt one_ne_zero)
  apply (show HasDerivAt (fun u => u * g (u, μ)) _ x by
    simpa only [id_eq, one_mul] using (hasDerivAt_id x).fun_mul h).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  exact he (u, μ) ⟨hu, hm⟩

private theorem dx_cont {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 1 g p) :
    ContinuousAt (dx g) p := (hg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

private theorem factor_jets {r : ℝ} (hr : 0 < r) {f g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (box r)) (he : ∀ p ∈ box r, f p = p.1 * g p) :
    (∀ μ ∈ window r, lin f μ = g (0, μ)) ∧ curvature f = 2 * dx g (0, 0) := by
  have h₀ : 0 ∈ window r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hG := (hg (0, 0) ⟨h₀, h₀⟩).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h₀, h₀⟩)
  refine ⟨fun μ hμ => by simpa [lin] using (slice_product hg he h₀ hμ).deriv, ?_⟩
  have hcont : ContinuousAt (fun x : ℝ => dx g (x, 0)) 0 :=
    (dx_cont hG).comp (f := fun x : ℝ => (x, (0 : ℝ))) (by fun_prop)
  -- Although the quotient is only C¹, x ↦ x gₓ(x,0) has derivative gₓ(0,0) at zero.
  -- Differentiating fₓ = g + x gₓ there thus gives fₓₓ = 2 gₓ.
  have hprod : HasDerivAt (fun x : ℝ => x * dx g (x, 0)) (dx g (0, 0)) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 0 := hx
    simp [slope_def_field, hne]
  have hd := (dx_has (hG.differentiableAt one_ne_zero)).fun_add hprod
  have ht : HasDerivAt (fun x => deriv (fun u => f (u, 0)) x)
      (dx g (0, 0) + dx g (0, 0)) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with x hx using (slice_product hg he hx h₀).deriv
  simpa only [curvature, two_mul] using ht.deriv

private theorem implicit_branch {r : ℝ} (hr : 0 < r) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (box r)) (hz : g (0, 0) = 0) (hk : dx g (0, 0) ≠ 0)
    {A : ℝ} (hm : HasDerivAt (fun μ => g (0, μ)) A 0) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧ HasDerivAt φ (-A / dx g (0, 0)) 0 ∧
      (∀ᶠ μ in 𝓝 0, g (φ μ, μ) = 0) ∧ (∀ᶠ p in 𝓝 (0, 0), g p = 0 ↔ p.1 = φ p.2) := by
  have h₀ : 0 ∈ window r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hB := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (0, 0) ∈ box r from ⟨h₀, h₀⟩)
  have hG := (hg _ ⟨h₀, h₀⟩).contDiffAt hB
  -- Normalize the state partial to the identity for the implicit function theorem.
  let F (p : ℝ × ℝ) := g p.swap / dx g (0, 0)
  have hF : ContDiffAt ℝ 1 F (0, 0) := by
    apply ContDiffAt.div_const
    exact hG.comp (0, 0) (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2, p.1)) (0, 0)
      by fun_prop)
  have hs : HasDerivAt (fun x => F (0, x)) 1 0 := by
    simpa only [F, Prod.swap_prod_mk, div_self hk] using
      (dx_has (hG.differentiableAt one_ne_zero)).div_const (dx g (0, 0))
  have hi : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    exact (hasFDerivAt_iff_hasDerivAt.mpr hs).unique
      ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right 0 0))
  let φ := hF.implicitFunction one_ne_zero hi
  have hφ : ContDiffAt ℝ 1 φ 0 := hF.contDiffAt_implicitFunction one_ne_zero hi
  have hφ₀ : φ 0 = 0 := hF.implicitFunction_apply_self one_ne_zero hi
  have hroot : ∀ᶠ μ in 𝓝 0, g (φ μ, μ) = 0 := by
    simpa [F, φ, hz, hk] using hF.eventually_apply_implicitFunction one_ne_zero hi
  have hiff : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), F p = F (0, 0) ↔ φ p.1 = p.2 :=
    hF.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  refine ⟨φ, hφ₀, hφ, ?_, hroot, ?_⟩
  · apply MathlibExt.Analysis.Calculus.hasDerivAt_of_implicit (F := fun x μ => g (x, μ))
      (Fx := fun x μ => dx g (x, μ)) (s₀ := 0) (x := φ) (a := A) (by
        rw [hφ₀]; filter_upwards [hB] with p hp
        exact dx_has (((hg p hp).contDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt one_ne_zero))
      (by simpa only [hφ₀] using dx_cont hG) (by simpa only [hφ₀] using hk)
        hφ.continuousAt (by simpa only [hφ₀, hz] using hroot) (by simpa only [hφ₀] using hm)
      |>.congr_deriv
    rw [hφ₀]
  · have hsw : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
      continuous_swap.continuousAt
    filter_upwards [hsw.eventually hiff] with p hp
    change g p / dx g (0, 0) = g (0, 0) / dx g (0, 0) ↔ φ p.2 = p.1 at hp
    simpa [hz, hk] using hp.trans eq_comm

private theorem ratio_limit {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0) (hz : u 0 = 0) :
    Tendsto (fun μ => u μ / μ) (𝓝[≠] 0) (𝓝 d) := by
  exact hu.tendsto_slope.congr' (Eventually.of_forall fun μ => by simp [slope_def_field, hz])

private theorem oriented_slopes {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {A : ℝ} (hA : A ≠ 0)
    (hg : ContDiffAt ℝ 1 g (0, 0)) (hz : g (0, 0) = 0) (hφ₀ : φ 0 = 0)
    (hk : dx g (0, 0) ≠ 0) (hm : HasDerivAt (fun μ => g (0, μ)) A 0)
    (hφ : HasDerivAt φ (-A / dx g (0, 0)) 0) :
    ∀ᶠ μ in 𝓝 0, μ ≠ 0 → 0 < g (0, μ) / (μ * A) ∧
      φ μ * dx g (φ μ, μ) / (μ * A) < 0 := by
  have ht : Tendsto (fun μ => (φ μ, μ)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hφ₀] using hφ.continuousAt.tendsto.prodMk_nhds tendsto_id
  -- Dividing both linearizations by μ A gives limits +1 and -1 on the two branches.
  have hlim := ((ratio_limit hφ hφ₀).mul (((dx_cont hg).tendsto.comp ht).mono_left
    nhdsWithin_le_nhds)).div_const A
  have hlim₀ := (ratio_limit hm hz).div_const A
  have hn : -A / dx g (0, 0) * dx g (0, 0) / A = -1 := by field_simp
  rw [hn] at hlim
  rw [div_self hA] at hlim₀
  apply (eventually_nhdsWithin_iff (s := {(0 : ℝ)}ᶜ)).mp
  filter_upwards [hlim.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
    hlim₀.eventually (lt_mem_nhds zero_lt_one)] with μ h1 h0
  constructor
  · simpa only [div_div] using h0
  · change φ μ / μ * dx g (φ μ, μ) / A < 0 at h1
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using h1

private abbrev Sink (F : ℝ → ℝ) (a : ℝ) := StableAt F a ∧ AttractsNear F a

private theorem exchange {F : ℝ → ℝ} {a b u v s : ℝ} (hab : a ≠ b) (ha : F a = 0)
    (hb : F b = 0) (hu : HasDerivAt F u a) (hv : HasDerivAt F v b)
    (hF : ContDiffOn ℝ 1 F (uIcc a b)) (hsu : 0 < u / s) (hsv : v / s < 0) :
    (s < 0 → Sink F a ∧ ¬ StableAt F b) ∧ (0 < s → ¬ StableAt F a ∧ Sink F b) := by
  have huv := div_pos_iff.mp hsu
  have hvu := div_neg_iff.mp hsv
  constructor
  · intro hs
    exact ⟨stable_of_neg ha hu (by grind),
      unstable_of_pos hab.symm hb ha hv (by grind) (uIcc_comm a b ▸ hF)⟩
  · intro hs
    exact ⟨unstable_of_pos hab ha hb hu (by grind) hF, stable_of_neg hb hv (by grind)⟩

/-- **Transcritical bifurcation normal form** (Sotomayor's transcritical conditions).

Let `U ⊆ ℝ²` be an open neighborhood of `(0, 0)` and `f ∈ C²(U, ℝ)` with the trivial
equilibrium branch `f (0, μ) = 0`, vanishing linearization `f_x(0, 0) = 0`, and the
nondegeneracy conditions `f_{xμ}(0, 0) ≠ 0` and `f_{xx}(0, 0) ≠ 0` (partial derivatives
written as iterated `deriv` of the coordinate slices). Then there is a `C¹` second
equilibrium branch `φ` of slope `φ'(0) = -2 f_{xμ}(0, 0) / f_{xx}(0, 0)`, crossing `x = 0`
transversely at `μ = 0`; the equilibria of `ẋ = f (x, μ)` in a box around the origin are
exactly the two branches; and the two branches exchange local asymptotic stability as `μ`
crosses `0`, with the orientation fixed by the sign of `f_{xμ}(0, 0)`: when it is negative
the trivial branch is locally asymptotically stable for `μ > 0` (and the nontrivial branch
for `μ < 0`), and vice versa when it is positive.

Sources: J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields*, Springer, 1983, Section 3.4 (Sotomayor's transcritical
conditions, pp. 149–150, https://doi.org/10.1007/978-1-4612-1140-2); S. Wiggins,
*Introduction to Applied Nonlinear Dynamical Systems and Chaos*, 2nd ed., Springer, 2003,
Chapter 20, Section 20.1 (transcritical bifurcation, https://doi.org/10.1007/b97481).
-/
public theorem transcritical_bifurcation
    (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hU : IsOpen U) (h0U : (0, 0) ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (htriv : ∀ μ, (0, μ) ∈ U → f (0, μ) = 0)
    (hfx : deriv (fun x => f (x, 0)) 0 = 0)
    (hfxmu : deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 ≠ 0)
    (hfxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧
      ContDiffOn ℝ 1 φ (Ioo (-ε) ε) ∧
      DifferentiableAt ℝ φ 0 ∧
      deriv φ 0 = -2 * deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 /
        deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ∧
      (∀ μ ∈ Ioo (-ε) ε, (φ μ, μ) ∈ U ∧ f (φ μ, μ) = 0) ∧
      (∀ μ ∈ Ioo (-ε) ε, φ μ ∈ Ioo (-δ) δ) ∧
      (∀ μ ∈ Ioo (-ε) ε, μ ≠ 0 → φ μ ≠ 0) ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 → x = 0 ∨ x = φ μ) ∧
      ((deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 < 0 →
        (∀ μ ∈ Ioo 0 ε,
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 (Ioo (-r) r)) ∧
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ) ∧
        (∀ μ ∈ Ioo (-ε) 0,
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ)
                (Ioo (φ μ - r) (φ μ + r))))) ∧
      (0 < deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 →
        (∀ μ ∈ Ioo 0 ε,
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ)
                (Ioo (φ μ - r) (φ μ + r)))) ∧
        (∀ μ ∈ Ioo (-ε) 0,
          (IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 univ ∧
            ∃ r > 0, IsGloballyAttracting
              (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) 0 (Ioo (-r) r)) ∧
          ¬ IsLyapunovStable
            (fun x => IsIntegralCurveOn x (fun _ y => f (y, μ)) (Ici 0)) (φ μ) univ))) := by
  obtain ⟨r, hr, hrU⟩ := box_basis (P := fun p => p ∈ U) (hU.mem_nhds h0U)
  have hr₀ : 0 ∈ window r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hB := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (0, 0) ∈ box r from ⟨hr₀, hr₀⟩)
  have hfB := hf.mono (show box r ⊆ U from fun p hp => hrU p hp)
  have hz (μ : ℝ) (hμ : μ ∈ window r) := htriv μ (hrU (0, μ) ⟨hr₀, hμ⟩)
  obtain ⟨g, hg, hfg⟩ := factor hr hfB hz
  obtain ⟨hlin, hcurv⟩ := factor_jets hr hg hfg
  have hg₀ : g (0, 0) = 0 := (hlin 0 hr₀).symm.trans hfx
  have hG := (hg _ ⟨hr₀, hr₀⟩).contDiffAt hB
  have hk : dx g (0, 0) ≠ 0 := fun hk => hfxx (hcurv.trans (by rw [hk, mul_zero]))
  have heq : (fun μ => g (0, μ)) =ᶠ[𝓝 0] lin f := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with μ hμ using (hlin μ hμ).symm
  have hm : HasDerivAt (fun μ => g (0, μ)) (mixed f) 0 := by
    rw [show mixed f = deriv (fun μ => g (0, μ)) 0 from heq.deriv_eq.symm]
    exact ((hG.differentiableAt one_ne_zero).comp (f := fun μ : ℝ => ((0 : ℝ), μ)) 0
      (by fun_prop)).hasDerivAt
  obtain ⟨φ, hφ₀, hφC, hφD, hroot, hiff⟩ := implicit_branch hr hg hg₀ hk hm
  obtain ⟨δ, hδ, hrect⟩ := box_basis (hiff.and hB)
  have hδ₀ : 0 ∈ window δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hsub {x : ℝ} (hx : x ∈ window δ) : x ∈ window r := (hrect (x, 0) ⟨hx, hδ₀⟩).2.1
  have hφsmall : ∀ᶠ μ in 𝓝 0, φ μ ∈ window δ :=
    hφC.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [hφ₀] : φ 0 ∈ window δ))
  have hsign := oriented_slopes (A := mixed f) hfxmu hG hg₀ hφ₀ hk hm hφD
  have hδn : ∀ᶠ μ in 𝓝 0, μ ∈ window δ := isOpen_Ioo.mem_nhds hδ₀
  obtain ⟨ε, hε, hall⟩ := window_basis (hδn.and
    (hφsmall.and (hroot.and ((hφC.eventually (by simp)).and hsign))))
  have hφroot (μ : ℝ) (hμ : μ ∈ window ε) : f (φ μ, μ) = 0 := by
    obtain ⟨hμδ, hφδ, hgz, -⟩ := hall μ hμ
    rw [hfg (φ μ, μ) ⟨hsub hφδ, hsub hμδ⟩, hgz, mul_zero]
  have hφne (μ : ℝ) (hμ : μ ∈ window ε) (hn : μ ≠ 0) : φ μ ≠ 0 := by
    have h := ((hall μ hμ).2.2.2.2 hn).2
    intro he
    simp [he] at h
  have hcase (μ : ℝ) (hμ : μ ∈ window ε) (hn : μ ≠ 0) :
      (μ * mixed f < 0 → Sink (fun x => f (x, μ)) 0 ∧ ¬ StableAt (fun x => f (x, μ)) (φ μ)) ∧
      (0 < μ * mixed f → ¬ StableAt (fun x => f (x, μ)) 0 ∧ Sink (fun x => f (x, μ)) (φ μ)) := by
    let F (x : ℝ) := f (x, μ)
    obtain ⟨hμδ, hφδ, hgz, _, hs⟩ := hall μ hμ
    have hμr := hsub hμδ
    have hφr := hsub hφδ
    have hd₀ : HasDerivAt F (g (0, μ)) 0 := by
      simpa only [F, zero_mul, add_zero] using slice_product hg hfg hr₀ hμr
    have hdφ : HasDerivAt F (φ μ * dx g (φ μ, μ)) (φ μ) := by
      simpa only [F, hgz, zero_add] using slice_product hg hfg hφr hμr
    have hFc : ContDiffOn ℝ 1 F (uIcc 0 (φ μ)) := by
      refine (hfB.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp (by fun_prop) ?_
      exact fun x hx => ⟨ordConnected_Ioo.uIcc_subset hr₀ hφr hx, hμr⟩
    exact exchange (F := F) (hφne μ hμ hn).symm (hz μ hμr) (hφroot μ hμ) hd₀ hdφ hFc
      (hs hn).1 (hs hn).2
  have hpos {μ : ℝ} (hμ : μ ∈ Ioo 0 ε) : μ ∈ window ε := ⟨by linarith [hμ.1], hμ.2⟩
  have hneg {μ : ℝ} (hμ : μ ∈ Ioo (-ε) 0) : μ ∈ window ε := ⟨hμ.1, hμ.2.trans hε⟩
  refine ⟨δ, hδ, ε, hε, φ, hφ₀, fun μ hμ => (hall μ hμ).2.2.2.1.contDiffWithinAt,
    hφD.differentiableAt, ?_, fun μ hμ => ⟨hrU _ ⟨hsub (hall μ hμ).2.1, hsub (hall μ hμ).1⟩,
      hφroot μ hμ⟩, fun μ hμ => (hall μ hμ).2.1, hφne, ?_, ?_, ?_⟩
  · change deriv φ 0 = -2 * mixed f / curvature f
    rw [hφD.deriv, hcurv]; field_simp
  · intro x hx μ hμ hzero
    obtain ⟨hi, hb⟩ := hrect (x, μ) ⟨hx, (hall μ hμ).1⟩
    have hm := (hfg (x, μ) hb).symm.trans hzero
    exact (mul_eq_zero.mp hm).imp_right hi.mp
  · intro hA
    constructor
    · intro μ hμ
      simpa only [Sink, AttractsNear, zero_sub, zero_add] using
        (hcase μ (hpos hμ) hμ.1.ne').1 (mul_neg_of_pos_of_neg hμ.1 hA)
    · intro μ hμ
      exact (hcase μ (hneg hμ) hμ.2.ne).2 (mul_pos_of_neg_of_neg hμ.2 hA)
  · intro hA
    constructor
    · intro μ hμ
      exact (hcase μ (hpos hμ) hμ.1.ne').2 (mul_pos hμ.1 hA)
    · intro μ hμ
      simpa only [Sink, AttractsNear, zero_sub, zero_add] using
        (hcase μ (hneg hμ) hμ.2.ne).1 (mul_neg_of_neg_of_pos hμ.2 hA)
