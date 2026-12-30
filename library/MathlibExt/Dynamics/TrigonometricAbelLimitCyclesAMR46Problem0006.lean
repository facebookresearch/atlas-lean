/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit cycles of trigonometric Abel equations

The equation with linear trigonometric coefficients has at most three isolated periodic
solutions, counted by their initial values. A shooting argument produces coefficients with
a positive and a negative periodic solution, both isolated along with the zero solution.

## Main result

* `maxThreeLimitCycles_holds` proves that the maximum is three.


## Attribution
Source: A. Gasull, Some open problems in low dimensional dynamical systems, SeMA J. 78 (2021),
arXiv:2012.02524, Problem 6. UnsolvedMath record UM-04700006 (`AMR-046-0006`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006Wanted

open Real

/-- The linear trigonometric polynomial `c₀ + c₁ sin t + c₂ cos t`. -/
noncomputable def trigCoeff (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  c 0 + c 1 * sin t + c 2 * cos t

/-- A `2π`-periodic solution of
`x' = (a₀ + a₁ sin t + a₂ cos t) x³ + (b₀ + b₁ sin t + b₂ cos t) x²`. -/
def IsPeriodicSolution (a b : Fin 3 → ℝ) (x : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (trigCoeff a t * x t ^ 3 + trigCoeff b t * x t ^ 2) t) ∧
    ∀ t, x (t + 2 * π) = x t

/-- A limit cycle: a `2π`-periodic solution isolated among the `2π`-periodic solutions (by its value
at `t = 0`); the solution `x = 0` counts when it is isolated. -/
def IsLimitCycle (a b : Fin 3 → ℝ) (x : ℝ → ℝ) : Prop :=
  IsPeriodicSolution a b x ∧ ∃ δ > 0, ∀ y : ℝ → ℝ, IsPeriodicSolution a b y →
    |y 0 - x 0| < δ → y 0 = x 0

/-- The initial values `x(0)` of the limit cycles. -/
def limitCycleValues (a b : Fin 3 → ℝ) : Set ℝ :=
  {x₀ | ∃ x, IsLimitCycle a b x ∧ x 0 = x₀}

/-- Gasull's question, with a positive answer: `3` is the maximum number of `2π`-periodic limit
cycles of the trigonometric Abel equations with linear trigonometric coefficients (at most `3` for
all coefficients, and exactly `3` for some). -/
def maxThreeLimitCycles : Prop :=
  (∀ a b : Fin 3 → ℝ, (limitCycleValues a b).encard ≤ 3) ∧
    ∃ a b : Fin 3 → ℝ, (limitCycleValues a b).encard = 3

open Set MeasureTheory Filter
open scoped Topology

private lemma continuous_trigCoeff (c : Fin 3 → ℝ) : Continuous (trigCoeff c) := by
  unfold trigCoeff
  fun_prop

private lemma integrating_factor {p d r : ℝ → ℝ} (hp : Continuous p)
    (hd : ∀ t, HasDerivAt d (p t * d t + r t) t) (s t : ℝ) :
    HasDerivAt (fun u => exp (-(∫ v in s..u, p v)) * d u)
      (exp (-(∫ v in s..t, p v)) * r t) t := by
  have h := (intervalIntegral.integral_hasDerivAt_right
    (hp.intervalIntegrable s t) hp.stronglyMeasurable.stronglyMeasurableAtFilter
    hp.continuousAt).neg.exp.mul (hd t)
  convert h using 1
  simp only [Pi.neg_apply]
  ring

private lemma sign_of_linear {p d : ℝ → ℝ} (hp : Continuous p)
    (hd : ∀ t, HasDerivAt d (p t * d t) t) (s t : ℝ) :
    exp (-(∫ v in s..t, p v)) * d t = d s := by
  have h (u : ℝ) := integrating_factor (r := fun _ => 0) hp
    (fun v => by simpa using hd v) s u
  have hzero (u : ℝ) : deriv (fun v => exp (-(∫ w in s..v, p w)) * d v) u = 0 := by
    simpa using (h u).deriv
  simpa using (is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) hzero t s)

private lemma solution_difference {a b : Fin 3 → ℝ} {x z : ℝ → ℝ}
    (hx : IsPeriodicSolution a b x) (hz : IsPeriodicSolution a b z) (s t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ k * (x t - z t) = x s - z s := by
  let p : ℝ → ℝ := fun u =>
    trigCoeff a u * (x u ^ 2 + x u * z u + z u ^ 2) + trigCoeff b u * (x u + z u)
  have hcx : Continuous x := continuous_iff_continuousAt.mpr fun u => (hx.1 u).continuousAt
  have hcz : Continuous z := continuous_iff_continuousAt.mpr fun u => (hz.1 u).continuousAt
  have hp : Continuous p := by
    exact ((continuous_trigCoeff a).mul (((hcx.pow 2).add (hcx.mul hcz)).add (hcz.pow 2))).add
      ((continuous_trigCoeff b).mul (hcx.add hcz))
  have hd (u : ℝ) : HasDerivAt (fun v => x v - z v) (p u * (x u - z u)) u := by
    convert (hx.1 u).sub (hz.1 u) using 1
    dsimp [p]
    ring
  exact ⟨exp (-(∫ v in s..t, p v)), exp_pos _, sign_of_linear hp hd s t⟩

private lemma periodic_zero (a b : Fin 3 → ℝ) : IsPeriodicSolution a b (fun _ => 0) := by
  refine ⟨fun t => ?_, fun _ => rfl⟩
  simpa using hasDerivAt_const t (0 : ℝ)

private lemma solution_ne_zero {a b : Fin 3 → ℝ} {x : ℝ → ℝ}
    (hx : IsPeriodicSolution a b x) (hx0 : x 0 ≠ 0) (t : ℝ) : x t ≠ 0 := by
  obtain ⟨k, _, hk⟩ := solution_difference hx (periodic_zero a b) 0 t
  intro ht
  apply hx0
  simpa [ht] using hk.symm

private lemma hasDerivAt_inv_solution {a b : Fin 3 → ℝ} {x : ℝ → ℝ}
    (hx : IsPeriodicSolution a b x) (hx0 : x 0 ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => (x u)⁻¹)
      (-trigCoeff b t - trigCoeff a t / (x t)⁻¹) t := by
  have hn := solution_ne_zero hx hx0 t
  convert (hx.1 t).inv hn using 1
  rw [div_inv_eq_mul]
  field_simp
  ring

private structure ReciprocalSolution (A B y : ℝ → ℝ) : Prop where
  nonzero : ∀ t, y t ≠ 0
  hasDerivAt : ∀ t, HasDerivAt y (-B t - A t / y t) t
  periodic : Function.Periodic y (2 * π)

private lemma ReciprocalSolution.continuous {A B y : ℝ → ℝ} (hy : ReciprocalSolution A B y) :
    Continuous y :=
  continuous_iff_continuousAt.mpr fun t => (hy.hasDerivAt t).continuousAt

private lemma reciprocalSolution_of_periodic {a b : Fin 3 → ℝ} {x : ℝ → ℝ}
    (hx : IsPeriodicSolution a b x) (hx0 : x 0 ≠ 0) :
    ReciprocalSolution (trigCoeff a) (trigCoeff b) (fun t => (x t)⁻¹) :=
  ⟨fun t => inv_ne_zero (solution_ne_zero hx hx0 t), hasDerivAt_inv_solution hx hx0,
    fun t => congrArg Inv.inv (hx.2 t)⟩

private lemma ReciprocalSolution.sub_hasDerivAt {A B y z : ℝ → ℝ}
    (hy : ReciprocalSolution A B y) (hz : ReciprocalSolution A B z) (t : ℝ) :
    HasDerivAt (fun u => z u - y u) (A t / (y t * z t) * (z t - y t)) t := by
  convert (hz.hasDerivAt t).sub (hy.hasDerivAt t) using 1
  field_simp [hy.nonzero t, hz.nonzero t]
  ring

private lemma ReciprocalSolution.strictOrder {A B y z : ℝ → ℝ} (hA : Continuous A)
    (hy : ReciprocalSolution A B y) (hz : ReciprocalSolution A B z)
    {s : ℝ} (hlt : y s < z s) (t : ℝ) : y t < z t := by
  have hc := hA.div (hy.continuous.mul hz.continuous)
    (fun t => mul_ne_zero (hy.nonzero t) (hz.nonzero t))
  have h := sign_of_linear hc (hy.sub_hasDerivAt hz) s t
  exact sub_pos.mp (pos_of_mul_pos_right (h ▸ sub_pos.mpr hlt) (exp_pos _).le)

private lemma sign_const {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    (∀ t, 0 < f t) ∨ ∀ t, f t < 0 := by
  have hc := (isPreconnected_univ.image f hf.continuousOn).ordConnected
  rcases (hn 0).lt_or_gt with h | h
  · right
    intro t
    by_contra! ht
    obtain ⟨r, _, hr⟩ := hc.out ⟨0, mem_univ _, rfl⟩ ⟨t, mem_univ _, rfl⟩ ⟨h.le, ht⟩
    exact hn r hr
  · left
    intro t
    by_contra! ht
    obtain ⟨r, _, hr⟩ := hc.out ⟨t, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩ ⟨ht, h.le⟩
    exact hn r hr

private lemma integrating_factor_Ioo {p d r : ℝ → ℝ} {a b s t : ℝ}
    (hp : ContinuousOn p (Ioo a b)) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hd : HasDerivAt d (p t * d t + r t) t) :
    HasDerivAt (fun u => exp (-(∫ v in s..u, p v)) * d u)
      (exp (-(∫ v in s..t, p v)) * r t) t := by
  have hi : Set.uIcc s t ⊆ Ioo a b :=
    (ordConnected_Ioo (a := a) (b := b)).uIcc_subset hs ht
  have hm := hp.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have h := (intervalIntegral.integral_hasDerivAt_right
    (hp.mono hi).intervalIntegrable hm (hp.continuousAt (isOpen_Ioo.mem_nhds ht))).neg.exp.mul hd
  convert h using 1
  simp only [Pi.neg_apply]
  ring

private lemma linear_nonneg_between {p d r : ℝ → ℝ} {a b s t : ℝ}
    (hp : ContinuousOn p (Ioo a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt d (p u * d u + r u) u)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t)
    (hr : ∀ u ∈ Icc s t, 0 ≤ r u) (hds : 0 ≤ d s) :
    0 ≤ d t := by
  have hi : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
  have H (u) (hu : u ∈ Ioo a b) := integrating_factor_Ioo hp hs hu (hd u hu)
  have hmono : MonotoneOn (fun u => exp (-(∫ v in s..u, p v)) * d u) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu => (H u (hi hu)).continuousAt.continuousWithinAt)
      (fun u hu => (H u (hi (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(H u (hi (interior_subset hu))).deriv]
    exact mul_nonneg (exp_pos _).le (hr u (interior_subset hu))
  have hle := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, one_mul] at hle
  exact nonneg_of_mul_nonneg_right (hds.trans hle) (exp_pos _)

private lemma linear_nonneg_from_right {p d r : ℝ → ℝ} {a b s t : ℝ}
    (hp : ContinuousOn p (Ioo a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt d (p u * d u + r u) u)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t)
    (hr : ∀ u ∈ Icc s t, r u ≤ 0) (hdt : 0 ≤ d t) :
    0 ≤ d s := by
  have hi : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
  have H (u) (hu : u ∈ Ioo a b) := integrating_factor_Ioo hp hs hu (hd u hu)
  have hanti : AntitoneOn (fun u => exp (-(∫ v in s..u, p v)) * d u) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u hu => (H u (hi hu)).continuousAt.continuousWithinAt)
      (fun u hu => (H u (hi (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(H u (hi (interior_subset hu))).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hr u (interior_subset hu))
  have hle := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, one_mul] at hle
  exact (mul_nonneg (exp_pos _).le hdt).trans hle

private lemma no_forced_return {a b : ℝ} {p d r : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hdc : ContinuousOn d (Icc a b))
    (hdr : ∀ t ∈ Ioo a b, HasDerivAt d (p t * d t + r t) t)
    (ha : d a = 0) (hb : d b = 0) (hr : ∀ t ∈ Ioo a b, 0 ≤ r t)
    (hstrict : ∃ t ∈ Ioo a b, 0 < r t) : False := by
  obtain ⟨t, ht, hrt⟩ := hstrict
  have hab : a < b := ht.1.trans ht.2
  let F : ℝ → ℝ := fun u => exp (-(∫ v in a..u, p v)) * d u
  have hpint : IntervalIntegrable p volume a b :=
    (by simpa [uIcc_of_le hab.le] using hp : ContinuousOn p (uIcc a b)).intervalIntegrable
  have hprim : ContinuousOn (fun u => ∫ v in a..u, p v) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hpint left_mem_uIcc
  have hFc : ContinuousOn F (Icc a b) :=
    (continuous_exp.comp_continuousOn hprim.neg).mul hdc
  have hF (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt F (exp (-(∫ v in a..u, p v)) * r u) u := by
    have hmem : Icc a b ∈ 𝓝 u := mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self
    have hi : uIcc a u ⊆ Icc a b := by
      rw [uIcc_of_le hu.1.le]
      exact Icc_subset_Icc_right hu.2.le
    have he := (intervalIntegral.integral_hasDerivAt_right
      (hp.mono hi).intervalIntegrable
      ((hp.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hp.continuousAt hmem)).neg.exp.mul (hdr u hu)
    convert he using 1
    simp only [Pi.neg_apply]
    ring
  have hm : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hFc ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => (hF u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hF u hu).deriv]
      exact mul_nonneg (exp_pos _).le (hr u hu)
  have hzero : EqOn F (fun _ => 0) (Icc a b) := by
    intro u hu
    have h₁ := hm ⟨le_rfl, hab.le⟩ hu hu.1
    have h₂ := hm hu ⟨hab.le, le_rfl⟩ hu.2
    have hFa : F a = 0 := by simp [F, ha]
    have hFb : F b = 0 := by simp [F, hb]
    rw [hFa] at h₁
    rw [hFb] at h₂
    exact le_antisymm h₂ h₁
  have hfzero : HasDerivAt F 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self) hzero)
  exact (mul_pos (exp_pos _) hrt).ne' ((hF t ht).unique hfzero)

/-- An inverse of one of the two restrictions of a periodic solution gap. -/
private lemma exists_interval_inverse {g g' : ℝ → ℝ} {a b l r : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hn : ∀ t ∈ Ioo a b, g' t ≠ 0)
    (hmap : BijOn g (Icc a b) (Icc l r))
    (hends : (g a = l ∧ g b = r) ∨ (g a = r ∧ g b = l)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc l r) ∧
      (∀ x ∈ Icc l r, τ x ∈ Icc a b ∧ g (τ x) = x) ∧
      (∀ t ∈ Icc a b, τ (g t) = t) ∧ MapsTo τ (Ioo l r) (Ioo a b) ∧
      ∀ x ∈ Ioo l r, HasDerivAt τ (g' (τ x))⁻¹ x := by
  classical
  let G : Icc a b → Icc l r := fun t => ⟨g t, hmap.mapsTo t.2⟩
  have hG : Function.Bijective G := by
    refine ⟨fun t u h => Subtype.ext (hmap.injOn t.2 u.2 (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨t, ht, htx⟩ := hmap.surjOn x.2
    exact ⟨⟨t, ht⟩, Subtype.ext htx⟩
  let E := Equiv.ofBijective G hG
  let instGapCompact : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : Icc a b ≃ₜ Icc l r :=
    Continuous.homeoOfEquivCompactToT2 (f := E) (hg.domRestrict.subtype_mk fun t => hmap.mapsTo t.2)
  let τ : ℝ → ℝ := fun x => if hx : x ∈ Icc l r then (H.symm ⟨x, hx⟩ : ℝ) else 0
  have hτapply (x : ℝ) (hx : x ∈ Icc l r) : τ x = (H.symm ⟨x, hx⟩ : ℝ) :=
    dite_eq_left hx
  have hτc : ContinuousOn τ (Icc l r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (Icc l r).domRestrict τ = fun x => (H.symm x : ℝ) :=
      funext fun x => hτapply x x.2
    rw [he]
    exact continuous_subtype_val.comp H.symm.continuous
  have hτg (x : ℝ) (hx : x ∈ Icc l r) : τ x ∈ Icc a b ∧ g (τ x) = x := by
    rw [hτapply x hx]
    exact ⟨(H.symm ⟨x, hx⟩).2, congrArg Subtype.val (H.apply_symm_apply ⟨x, hx⟩)⟩
  have hgτ (t : ℝ) (ht : t ∈ Icc a b) : τ (g t) = t := by
    have hm := hmap.mapsTo ht
    rw [hτapply (g t) hm]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨t, ht⟩)
  have hτo : MapsTo τ (Ioo l r) (Ioo a b) := by
    intro x hx
    obtain ⟨hm, he⟩ := hτg x (Ioo_subset_Icc_self hx)
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · intro hh
      rw [← hh] at he
      rcases hends with h | h <;> rw [h.1] at he <;> linarith [hx.1, hx.2]
    · intro hh
      rw [hh] at he
      rcases hends with h | h <;> rw [h.2] at he <;> linarith [hx.1, hx.2]
  refine ⟨τ, hτc, hτg, hgτ, hτo, fun x hx => ?_⟩
  have hmem : Icc l r ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  exact HasDerivAt.of_local_left_inverse (hτc.continuousAt hmem)
    (hd _ (hτo hx)) (hn _ (hτo hx))
    (Filter.eventuallyEq_of_mem hmem fun t ht => (hτg t ht).2)

private lemma one_sign_switch {a b : ℝ} {p d w q : ℝ → ℝ}
    (hp : ContinuousOn p (Ioo a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt d (p s * d s - w s * q s) s)
    (hw : ∀ s ∈ Ioo a b, 0 ≤ w s) (hq : MonotoneOn q (Ioo a b))
    (hlt : ∀ s ∈ Ioo a b, ∃ u ∈ Ioo a b, u < s ∧ 0 < d u)
    (hgt : ∀ s ∈ Ioo a b, ∃ u ∈ Ioo a b, s < u ∧ 0 < d u)
    (s : ℝ) (hs : s ∈ Ioo a b) : 0 ≤ d s := by
  have hD (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt d (p u * d u + -(w u * q u)) u := by simpa [sub_eq_add_neg] using hd u hu
  rcases le_total (q s) 0 with hn | hn
  · obtain ⟨u, hu, hus, hdu⟩ := hlt s hs
    refine linear_nonneg_between hp hD hu hs hus.le ?_ hdu.le
    intro v hv
    have hvi := Icc_subset_Ioo hu.1 hs.2 hv
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw v hvi) ((hq hvi hs hv.2).trans hn))
  · obtain ⟨u, hu, hsu, hdu⟩ := hgt s hs
    refine linear_nonneg_from_right hp hD hs hu hsu.le ?_ hdu.le
    intro v hv
    have hvi := Icc_subset_Ioo hs.1 hu.2 hv
    exact neg_nonpos.mpr (mul_nonneg (hw v hvi) (hn.trans (hq hs hvi hv.1)))

private lemma locally_lt_of_deriv_pos {f : ℝ → ℝ} {v t : ℝ}
    (hd : HasDerivAt f v t) (hv : 0 < v) :
    ∀ᶠ u in 𝓝 t, (t < u → f t < f u) ∧ (u < t → f u < f t) := by
  have hh : ∀ᶠ u in 𝓝[≠] t, 0 < slope f t u := hd.tendsto_slope.eventually (lt_mem_nhds hv)
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with u hu
  refine ⟨fun hlu => ?_, fun hul => ?_⟩
  · have hp := hu (by simpa using hlu.ne')
    rw [slope_def_field] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlu)).mp hp)
  · have hp := hu (by simpa using hul.ne)
    rw [slope_def_field] at hp
    have hh := (div_pos_iff.mp hp).resolve_left
      (fun h => hul.not_ge (sub_nonneg.mp h.2.le))
    exact sub_neg.mp hh.1

private lemma near_endpoint_gt {f τ₁ τ₂ : ℝ → ℝ} {a b v₁ v₂ : ℝ}
    {s : Set ℝ} {x : ℝ}
    (hτ₁ : ContinuousWithinAt τ₁ s x) (hτ₂ : ContinuousWithinAt τ₂ s x)
    (h₁x : τ₁ x = a) (h₂x : τ₂ x = b) (he : f a = f b)
    (h₁ : HasDerivAt f v₁ a) (h₂ : HasDerivAt f v₂ b)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∀ᶠ u in 𝓝[s] x, a < τ₁ u → τ₂ u < b → f (τ₂ u) < f (τ₁ u) := by
  rw [← h₁x] at h₁
  rw [← h₂x] at h₂
  filter_upwards [hτ₁.eventually (locally_lt_of_deriv_pos h₁ hv₁),
    hτ₂.eventually (locally_lt_of_deriv_pos h₂ hv₂)] with u hu₁ hu₂ hlt hgt
  rw [h₁x] at hu₁
  rw [h₂x] at hu₂
  exact (hu₂.2 hgt).trans (he ▸ hu₁.1 hlt)

private lemma exists_near_left {l r : ℝ} {P : ℝ → Prop}
    (he : ∀ᶠ u in 𝓝[Icc l r] l, l < u → u < r → P u)
    {s : ℝ} (hs : s ∈ Ioo l r) :
    ∃ u ∈ Ioo l r, u < s ∧ P u := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at he
  obtain ⟨ε, hε, h⟩ := he
  obtain ⟨u, hlu, hu⟩ := exists_between (lt_min hs.1 (lt_add_of_pos_right _ hε))
  have hus : u < s := hu.trans_le (min_le_left ..)
  have hur : u < r := hus.trans hs.2
  have hdist : dist u l < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlu)]
    linarith [hu.trans_le (min_le_right s (l + ε))]
  exact ⟨u, ⟨hlu, hur⟩, hus, h hdist ⟨hlu.le, hur.le⟩ hlu hur⟩

private lemma exists_near_right {l r : ℝ} {P : ℝ → Prop}
    (he : ∀ᶠ u in 𝓝[Icc l r] r, l < u → u < r → P u)
    {s : ℝ} (hs : s ∈ Ioo l r) :
    ∃ u ∈ Ioo l r, s < u ∧ P u := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at he
  obtain ⟨ε, hε, h⟩ := he
  obtain ⟨u, hu, hur⟩ := exists_between (max_lt hs.2 (sub_lt_self _ hε))
  have hsu : s < u := (le_max_left ..).trans_lt hu
  have hlu : l < u := hs.1.trans hsu
  have hdist : dist u r < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hur)]
    linarith [(le_max_right s (r - ε)).trans_lt hu]
  exact ⟨u, ⟨hlu, hur⟩, hsu, h hdist ⟨hlu.le, hur.le⟩ hlu hur⟩

private lemma inverse_gap_derivatives {A B p q w τ : ℝ → ℝ}
    (hp : ReciprocalSolution A B p) (hq : ReciprocalSolution A B q)
    (hw : ReciprocalSolution A B w) {s : ℝ}
    (hs : 0 < s) (hs' : q (τ s) - p (τ s) = s) (hA : A (τ s) ≠ 0)
    (hτ : HasDerivAt τ ((A (τ s) / (p (τ s) * q (τ s)) * (q (τ s) - p (τ s)))⁻¹) s) :
    HasDerivAt (p ∘ τ)
      (-(p (τ s) + s) / s - B (τ s) / A (τ s) * p (τ s) * (p (τ s) + s) / s) s ∧
    HasDerivAt ((fun t => w t - q t) ∘ τ)
      ((w (τ s) - q (τ s)) * p (τ s) / (s * w (τ s))) s := by
  constructor
  · convert (hp.hasDerivAt (τ s)).comp s hτ using 1
    have he : p (τ s) + s = q (τ s) := by linarith
    rw [he, hs']
    field_simp [hA, hp.nonzero (τ s), hq.nonzero (τ s), hs.ne']
    ring
  · convert (hq.sub_hasDerivAt hw (τ s)).comp s hτ using 1
    rw [hs']
    field_simp [hA, hp.nonzero (τ s), hq.nonzero (τ s), hw.nonzero (τ s), hs.ne']

/-- Compare the two time intervals on which the gap between two solutions is monotone. -/
private lemma no_third_reciprocal_solution {A B p q w : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hp : ReciprocalSolution A B p) (hq : ReciprocalSolution A B q)
    (hw : ReciprocalSolution A B w)
    (hpq : ∀ t, p t < q t) (hprod : ∀ t, 0 < p t * q t)
    (horder : (∀ t, q t < w t) ∨ (∀ t, w t < p t))
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc : c = a + 2 * π)
    (hAa : A a = 0) (hAb : A b = 0) (hAc : A c = 0)
    (hAp : ∀ t ∈ Ioo a b, 0 < A t) (hAn : ∀ t ∈ Ioo b c, A t < 0)
    (hBa : B a < 0) (hBb : 0 < B b) (hBp : Function.Periodic B (2 * π))
    (hR₁ : MonotoneOn (fun t => B t / A t) (Ioo a b))
    (hR₂ : MonotoneOn (fun t => B t / A t) (Ioo b c)) : False := by
  let g (t : ℝ) := q t - p t
  let g' (t : ℝ) := A t / (p t * q t) * g t
  let l := g a
  let r := g b
  have hl : 0 < l := sub_pos.mpr (hpq a)
  have hg : Continuous g := hq.continuous.sub hp.continuous
  have hd (t : ℝ) : HasDerivAt g (g' t) t := hp.sub_hasDerivAt hq t
  have hgc : g c = l := by simp [g, l, hc, hp.periodic a, hq.periodic a]
  have h₁pos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < g' t :=
    mul_pos (div_pos (hAp t ht) (hprod t)) (sub_pos.mpr (hpq t))
  have h₂neg (t : ℝ) (ht : t ∈ Ioo b c) : g' t < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (hAn t ht) (hprod t)) (sub_pos.mpr (hpq t))
  have hm : StrictMonoOn g (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hg.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact h₁pos t ht
  have hn : StrictAntiOn g (Icc b c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b c) hg.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact h₂neg t ht
  have hI₁ := hg.continuousOn.image_Icc_of_monotoneOn hab.le hm.monotoneOn
  have hI₂ : g '' Icc b c = Icc l r := by
    rw [hg.continuousOn.image_Icc_of_antitoneOn hbc.le hn.antitoneOn, hgc]
  obtain ⟨τ₁, hτ₁c, hτ₁g, hgτ₁, hτ₁o, hτ₁d⟩ := exists_interval_inverse hg.continuousOn
    (fun t _ => hd t) (fun t ht => (h₁pos t ht).ne')
    ⟨fun t ht => hI₁ ▸ mem_image_of_mem g ht, hm.injOn,
      fun t ht => hI₁.symm ▸ ht⟩ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨τ₂, hτ₂c, hτ₂g, hgτ₂, hτ₂o, hτ₂d⟩ := exists_interval_inverse hg.continuousOn
    (fun t _ => hd t) (fun t ht => (h₂neg t ht).ne)
    ⟨fun t ht => hI₂ ▸ mem_image_of_mem g ht, hn.injOn,
      fun t ht => hI₂.symm ▸ ht⟩ (Or.inr ⟨rfl, hgc⟩)
  have hlr : l < r := hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hτ₁l : τ₁ l = a := hgτ₁ a ⟨le_rfl, hab.le⟩
  have hτ₂l : τ₂ l = c := hgc ▸ hgτ₂ c ⟨hbc.le, le_rfl⟩
  have hτ₁r : τ₁ r = b := hgτ₁ b ⟨hab.le, le_rfl⟩
  have hτ₂r : τ₂ r = b := hgτ₂ b ⟨le_rfl, hbc.le⟩
  let u₁ := p ∘ τ₁
  let u₂ := p ∘ τ₂
  let v₁ := (fun t => w t - q t) ∘ τ₁
  let v₂ := (fun t => w t - q t) ∘ τ₂
  let β₁ := (fun t => B t / A t) ∘ τ₁
  let β₂ := (fun t => B t / A t) ∘ τ₂
  have hleft : ∀ s ∈ Ioo l r, ∃ u ∈ Ioo l r, u < s ∧ 0 < u₁ u - u₂ u := by
    have hBc : B c = B a := by rw [hc, hBp]
    have h₁ : HasDerivAt p (-B a) a := by simpa [hAa] using hp.hasDerivAt a
    have h₂ : HasDerivAt p (-B a) c := by simpa [hAc, hBc] using hp.hasDerivAt c
    have h : ∀ᶠ s in 𝓝[Icc l r] l, l < s → s < r → 0 < u₁ s - u₂ s := by
      filter_upwards [near_endpoint_gt (hτ₁c l ⟨le_rfl, hlr.le⟩)
        (hτ₂c l ⟨le_rfl, hlr.le⟩) hτ₁l hτ₂l (by rw [hc, hp.periodic]) h₁ h₂
        (neg_pos.mpr hBa) (neg_pos.mpr hBa)] with s hs hls hsr
      exact sub_pos.mpr (hs (hτ₁o ⟨hls, hsr⟩).1 (hτ₂o ⟨hls, hsr⟩).2)
    exact fun s hs => exists_near_left h hs
  have hright : ∀ s ∈ Ioo l r, ∃ u ∈ Ioo l r, s < u ∧ 0 < u₁ u - u₂ u := by
    have h₁ : HasDerivAt (-p) (B b) b := by simpa [hAb] using (hp.hasDerivAt b).neg
    have h : ∀ᶠ s in 𝓝[Icc l r] r, l < s → s < r → 0 < u₁ s - u₂ s := by
      filter_upwards [near_endpoint_gt (hτ₂c r ⟨hlr.le, le_rfl⟩)
        (hτ₁c r ⟨hlr.le, le_rfl⟩) hτ₂r hτ₁r rfl h₁ h₁ hBb hBb]
        with s hs hls hsr
      exact sub_pos.mpr (neg_lt_neg_iff.mp (hs (hτ₂o ⟨hls, hsr⟩).1 (hτ₁o ⟨hls, hsr⟩).2))
    exact fun s hs => exists_near_right h hs
  have hβ : MonotoneOn (fun s => β₁ s - β₂ s) (Ioo l r) := by
    intro x hx y hy hxy
    have hx' := Ioo_subset_Icc_self hx
    have hy' := Ioo_subset_Icc_self hy
    have he₁ := hτ₁g x hx'
    have he₂ := hτ₁g y hy'
    have he₃ := hτ₂g x hx'
    have he₄ := hτ₂g y hy'
    have hl₁ := (hm.le_iff_le he₁.1 he₂.1).mp (by simpa [he₁.2, he₂.2] using hxy)
    have hl₂ := (hn.le_iff_ge he₃.1 he₄.1).mp (by simpa [he₃.2, he₄.2] using hxy)
    exact sub_le_sub (hR₁ (hτ₁o hx) (hτ₁o hy) hl₁) (hR₂ (hτ₂o hy) (hτ₂o hx) hl₂)
  have hu₁ := hp.continuous.comp_continuousOn hτ₁c
  have hu₂ := hp.continuous.comp_continuousOn hτ₂c
  have hv₁ := (hw.continuous.sub hq.continuous).comp_continuousOn hτ₁c
  have hv₂ := (hw.continuous.sub hq.continuous).comp_continuousOn hτ₂c
  have hβ₂ : ContinuousOn β₂ (Ioo l r) :=
    ((hB.comp_continuousOn hτ₂c).mono Ioo_subset_Icc_self).div
      ((hA.comp_continuousOn hτ₂c).mono Ioo_subset_Icc_self)
      (fun s hs => (hAn _ (hτ₂o hs)).ne)
  have hD₁ (s) (hs : s ∈ Ioo l r) := inverse_gap_derivatives hp hq hw (hl.trans hs.1)
    (hτ₁g s (Ioo_subset_Icc_self hs)).2 (hAp _ (hτ₁o hs)).ne' (hτ₁d s hs)
  have hD₂ (s) (hs : s ∈ Ioo l r) := inverse_gap_derivatives hp hq hw (hl.trans hs.1)
    (hτ₂g s (Ioo_subset_Icc_self hs)).2 (hAn _ (hτ₂o hs)).ne (hτ₂d s hs)
  let k (s : ℝ) := -(1 + β₂ s * (u₁ s + u₂ s + s)) / s
  have hk : ContinuousOn k (Ioo l r) := by
    exact ((continuousOn_const.add (hβ₂.mul
      (((hu₁.add hu₂).mono Ioo_subset_Icc_self).add continuousOn_id))).neg).div
      continuousOn_id (fun s hs => (hl.trans hs.1).ne')
  have hdu (s) (hs : s ∈ Ioo l r) :
      HasDerivAt (fun s => u₁ s - u₂ s)
        (k s * (u₁ s - u₂ s) - (u₁ s * (u₁ s + s) / s) * (β₁ s - β₂ s)) s := by
    convert (hD₁ s hs).1.sub (hD₂ s hs).1 using 1
    dsimp [k, u₁, u₂, β₁, β₂]
    ring
  have hU (s) (hs : s ∈ Ioo l r) : 0 ≤ u₁ s - u₂ s := by
    refine one_sign_switch hk hdu (fun t ht => ?_) hβ hleft hright s hs
    have he : u₁ t + t = q (τ₁ t) := by
      dsimp [u₁]
      linarith [(hτ₁g t (Ioo_subset_Icc_self ht)).2]
    rw [he]
    exact (div_pos (hprod _) (hl.trans ht.1)).le
  let W (s : ℝ) := s * w (τ₁ s) * w (τ₂ s)
  have hW (s) (hs : s ∈ Icc l r) : 0 < W s := by
    rcases sign_const hw.continuous hw.nonzero with hpos | hneg
    · exact mul_pos (mul_pos (hl.trans_le hs.1) (hpos _)) (hpos _)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hl.trans_le hs.1) (hneg _)) (hneg _)
  let K (s : ℝ) := u₁ s * (u₂ s + s) / W s
  let R (s : ℝ) := v₂ s * (s + v₁ s) / W s * (u₁ s - u₂ s)
  have hRpos (s) (hs : s ∈ Icc l r) : 0 < v₂ s * (s + v₁ s) / W s := by
    apply div_pos _ (hW s hs)
    have he : s + v₁ s = w (τ₁ s) - p (τ₁ s) := by
      dsimp [v₁]
      linarith [(hτ₁g s hs).2]
    rw [he]
    rcases horder with h | h
    · exact mul_pos (sub_pos.mpr (h _)) (sub_pos.mpr ((hpq _).trans (h _)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((h _).trans (hpq _))) (sub_neg.mpr (h _))
  refine no_forced_return (p := K) (r := R) ?_ (hv₁.sub hv₂) ?_ ?_ ?_ ?_ ?_
  · exact (hu₁.mul (hu₂.add continuousOn_id)).div
      (((continuousOn_id.mul (hw.continuous.comp_continuousOn hτ₁c)).mul
        (hw.continuous.comp_continuousOn hτ₂c))) (fun s hs => (hW s hs).ne')
  · intro s hs
    convert (hD₁ s hs).2.sub (hD₂ s hs).2 using 1
    have he₁ : w (τ₁ s) = u₁ s + s + v₁ s := by
      dsimp [u₁, v₁]
      linarith [(hτ₁g s (Ioo_subset_Icc_self hs)).2]
    have he₂ : w (τ₂ s) = u₂ s + s + v₂ s := by
      dsimp [u₂, v₂]
      linarith [(hτ₂g s (Ioo_subset_Icc_self hs)).2]
    change K s * (v₁ s - v₂ s) + R s =
      v₁ s * u₁ s / (s * w (τ₁ s)) - v₂ s * u₂ s / (s * w (τ₂ s))
    dsimp [K, R, W]
    field_simp [(hl.trans hs.1).ne', hw.nonzero (τ₁ s), hw.nonzero (τ₂ s)]
    rw [he₁, he₂]
    ring
  · change w (τ₁ l) - q (τ₁ l) - (w (τ₂ l) - q (τ₂ l)) = 0
    rw [hτ₁l, hτ₂l, hc, hw.periodic, hq.periodic, sub_self]
  · change w (τ₁ r) - q (τ₁ r) - (w (τ₂ r) - q (τ₂ r)) = 0
    rw [hτ₁r, hτ₂r, sub_self]
  · exact fun s hs => mul_nonneg (hRpos s (Ioo_subset_Icc_self hs)).le (hU s hs)
  · obtain ⟨s, hs⟩ := exists_between hlr
    obtain ⟨u, hu, _, hdu⟩ := hleft s hs
    exact ⟨u, hu, mul_pos (hRpos u (Ioo_subset_Icc_self hu)) hdu⟩

private lemma positive_in_period {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) (hpos : ∃ t, 0 < f t) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 2 * π), 0 < f t := by
  obtain ⟨t, ht⟩ := hpos
  obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico two_pi_pos t a
  rw [he] at ht
  rcases hu.1.eq_or_lt with rfl | hau
  · have hh := hf.continuousAt.eventually (lt_mem_nhds ht)
    rw [Metric.eventually_nhds_iff] at hh
    obtain ⟨δ, hδ, hh⟩ := hh
    obtain ⟨u, hu, hui⟩ := exists_between
      (lt_min (lt_add_of_pos_right a two_pi_pos) (lt_add_of_pos_right a hδ))
    have hdist : dist u a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
      linarith [hui.trans_le (min_le_right (a + 2 * π) (a + δ))]
    exact ⟨u, ⟨hu, hui.trans_le (min_le_left ..)⟩, hh hdist⟩
  · exact ⟨u, ⟨hau, hu.2⟩, ht⟩

private lemma no_periodic_primitive_of_signed_deriv {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * π))
    (hd : ∀ t, HasDerivAt f (g t) t) (hgn : ∀ t, 0 ≤ g t) {t : ℝ} (hgp : 0 < g t) :
    False := by
  let a := t - π
  have ht : t ∈ Ioo a (a + 2 * π) := by dsimp [a]; constructor <;> linarith [pi_pos]
  have hdd : ∀ u ∈ Ioo a (a + 2 * π), HasDerivAt (fun v => f v - f a)
      ((fun _ : ℝ => (0 : ℝ)) u * (f u - f a) + g u) u := fun u _ => by
    simpa using (hd u).sub_const (f a)
  exact no_forced_return continuousOn_const
    (((continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).sub
      continuous_const).continuousOn) hdd (sub_self _) (sub_eq_zero.mpr (hf a))
    (fun u _ => hgn u) ⟨t, ht, hgp⟩

private lemma no_distinct_pair_of_signed_weight {f g W G : ℝ → ℝ}
    (hF : Function.Periodic f (2 * π)) (hG : Function.Periodic g (2 * π))
    (hGc : Continuous G) (hGn : ∀ t, G t ≠ 0)
    (hd : ∀ t, HasDerivAt (fun u => f u - g u) (W t * G t) t)
    (hWsgn : (∀ t, 0 ≤ W t) ∨ ∀ t, W t ≤ 0) (hWn : ∃ t, W t ≠ 0) :
    False := by
  obtain ⟨t, ht⟩ := hWn
  have hne : W t * G t ≠ 0 := mul_ne_zero ht (hGn t)
  have hper := hF.sub hG
  rcases hWsgn with hWpos | hWneg <;> rcases sign_const hGc hGn with hpos | hneg
  · have hs u := mul_nonneg (hWpos u) (hpos u).le
    exact no_periodic_primitive_of_signed_deriv hper hd hs
      (lt_of_le_of_ne (hs t) hne.symm)
  · have hs u := mul_nonpos_of_nonneg_of_nonpos (hWpos u) (hneg u).le
    exact no_periodic_primitive_of_signed_deriv (f := -fun u => f u - g u)
      (fun t => congrArg Neg.neg (hper t)) (fun u => (hd u).neg)
      (fun u => neg_nonneg.mpr (hs u)) (neg_pos.mpr (lt_of_le_of_ne (hs t) hne))
  · have hs u := mul_nonpos_of_nonpos_of_nonneg (hWneg u) (hpos u).le
    exact no_periodic_primitive_of_signed_deriv (f := -fun u => f u - g u)
      (fun t => congrArg Neg.neg (hper t)) (fun u => (hd u).neg)
      (fun u => neg_nonneg.mpr (hs u)) (neg_pos.mpr (lt_of_le_of_ne (hs t) hne))
  · have hs u := mul_nonneg_of_nonpos_of_nonpos (hWneg u) (hneg u).le
    exact no_periodic_primitive_of_signed_deriv hper hd hs
      (lt_of_le_of_ne (hs t) hne.symm)

private lemma no_distinct_pair_of_signed_cubic {A B y z : ℝ → ℝ}
    (hy : ReciprocalSolution A B y) (hz : ReciprocalSolution A B z)
    (hne : ∀ t, y t ≠ z t)
    (hsgn : (∀ t, 0 ≤ A t) ∨ ∀ t, A t ≤ 0) (hnz : ∃ t, A t ≠ 0) : False := by
  let f (t : ℝ) := log (z t - y t)
  have hd (t : ℝ) : HasDerivAt f (A t * (y t * z t)⁻¹) t := by
    convert (hy.sub_hasDerivAt hz t).log (sub_ne_zero.mpr (hne t).symm) using 1
    field_simp [hy.nonzero t, hz.nonzero t, sub_ne_zero.mpr (hne t).symm]
  exact no_distinct_pair_of_signed_weight (fun t => by simp [f, hy.periodic t, hz.periodic t])
    (f := f) (g := fun _ => 0) (fun _ => rfl)
    (hy.continuous.mul hz.continuous |>.inv₀ (fun t => mul_ne_zero (hy.nonzero t) (hz.nonzero t)))
    (fun t => inv_ne_zero (mul_ne_zero (hy.nonzero t) (hz.nonzero t)))
    (fun t => by simpa using hd t) hsgn hnz

private lemma no_distinct_pair_of_signed_combination {A B y z : ℝ → ℝ} {k : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAp : Function.Periodic A (2 * π))
    (hBp : Function.Periodic B (2 * π))
    (hy : ReciprocalSolution A B y) (hz : ReciprocalSolution A B z)
    (hne : ∀ t, y t ≠ z t)
    (hsgn : (∀ t, 0 ≤ B t + k * A t) ∨ ∀ t, B t + k * A t ≤ 0)
    (hnz : ∃ t, B t + k * A t ≠ 0) : False := by
  let W (t : ℝ) := B t + k * A t
  have hW : Continuous W := hB.add (continuous_const.mul hA)
  have hWp : Function.Periodic W (2 * π) := fun t => by
    simp [W, hAp t, hBp t]
  by_cases hk : k = 0
  · let F (u : ℝ → ℝ) (t : ℝ) := -(u t ^ 2 / 2)
    have hF (u : ℝ → ℝ) (hu : ReciprocalSolution A B u) (t : ℝ) :
        HasDerivAt (F u) (B t * u t + A t) t := by
      convert (((hu.hasDerivAt t).pow 2).div_const 2).neg using 1
      field_simp [hu.nonzero t]
      ring
    refine no_distinct_pair_of_signed_weight (f := F y) (g := F z)
      (fun t => by simp [F, hy.periodic t]) (fun t => by simp [F, hz.periodic t])
      (hy.continuous.sub hz.continuous) (fun t => sub_ne_zero.mpr (hne t)) ?_ hsgn hnz
    intro t
    convert (hF y hy t).sub (hF z hz t) using 1
    simp only [hk, zero_mul, add_zero, Pi.sub_apply]
    ring
  have hn (u : ℝ → ℝ) (hu : ReciprocalSolution A B u) (a : ℝ) : u a - k⁻¹ ≠ 0 := by
    intro ha
    let p (t : ℝ) := k * A t / u t
    let d (t : ℝ) := u t - k⁻¹
    have pc : Continuous p := (continuous_const.mul hA).div hu.continuous hu.nonzero
    have dc : Continuous d := hu.continuous.sub continuous_const
    have hd (t : ℝ) : HasDerivAt d (p t * d t + -W t) t := by
      convert (hu.hasDerivAt t).sub_const k⁻¹ using 1
      dsimp [p, d, W]
      field_simp [hk, hu.nonzero t]
      ring
    have hb : d (a + 2 * π) = 0 := by simpa [d, hu.periodic a] using ha
    obtain ⟨t, ht⟩ := hnz
    rcases hsgn with hpos | hneg
    · have hder (t : ℝ) : HasDerivAt (-d) (p t * (-d) t + W t) t := by
        convert (hd t).neg using 1
        simp only [Pi.neg_apply]
        ring
      exact no_forced_return pc.continuousOn dc.neg.continuousOn (fun t _ => hder t)
        (by simp [d, ha]) (by simp [hb]) (fun t _ => hpos t)
        (positive_in_period hW hWp ⟨t, lt_of_le_of_ne (hpos t) ht.symm⟩ a)
    · exact no_forced_return pc.continuousOn dc.continuousOn (fun t _ => hd t)
        ha hb (fun t _ => neg_nonneg.mpr (hneg t))
        (positive_in_period hW.neg (fun t => congrArg Neg.neg (hWp t))
          ⟨t, neg_pos.mpr (lt_of_le_of_ne (hneg t) ht)⟩ a)
  let F (u : ℝ → ℝ) (t : ℝ) := log (u t - k⁻¹) + k * u t
  have hF (u : ℝ → ℝ) (hu : ReciprocalSolution A B u) (t : ℝ) :
      HasDerivAt (F u) (-W t / (u t - k⁻¹) - k * B t) t := by
    have h := ((hu.hasDerivAt t).sub_const k⁻¹).log (hn u hu t)
    convert h.add ((hu.hasDerivAt t).const_mul k) using 1
    dsimp [W]
    have hc : k * A t / u t * (u t - k⁻¹) = k * A t - A t / u t := by
      field_simp [hk, hu.nonzero t]
    have he : -B t - A t / u t = k * A t / u t * (u t - k⁻¹) - W t := by
      rw [hc]
      dsimp [W]
      ring
    have he' : (-B t - A t / u t) / (u t - k⁻¹) =
        k * A t / u t - W t / (u t - k⁻¹) := by
      rw [he, sub_div, mul_div_cancel_right₀ _ (hn u hu t)]
    change -W t / (u t - k⁻¹) - k * B t = (-B t - A t / u t) / (u t - k⁻¹) + _
    rw [he']
    ring
  let G (t : ℝ) := (z t - k⁻¹)⁻¹ - (y t - k⁻¹)⁻¹
  have hGc : Continuous G :=
    ((hz.continuous.sub continuous_const).inv₀ (hn z hz)).sub
      ((hy.continuous.sub continuous_const).inv₀ (hn y hy))
  have hGn (t : ℝ) : G t ≠ 0 := by
    intro ht
    have he := inv_injective (sub_eq_zero.mp ht)
    exact hne t (by linarith)
  refine no_distinct_pair_of_signed_weight (f := F y) (g := F z)
    (fun t => by simp [F, hy.periodic t]) (fun t => by simp [F, hz.periodic t])
    hGc hGn ?_ hsgn hnz
  intro t
  convert (hF y hy t).sub (hF z hz t) using 1
  simp only [G, div_eq_mul_inv]
  ring

private def reciprocalValues (A B : ℝ → ℝ) : Set ℝ :=
  {u | ∃ y, ReciprocalSolution A B y ∧ y 0 = u}

private lemma reciprocalValues.encard_le_two {A B : ℝ → ℝ}
    (h : ∀ x ∈ reciprocalValues A B, ∀ y ∈ reciprocalValues A B,
      ∀ z ∈ reciprocalValues A B, x < y → y < z → False) :
    (reciprocalValues A B).encard ≤ 2 := by
  let S := reciprocalValues A B
  by_cases hs : S.Subsingleton
  · exact (Set.encard_le_one_iff_subsingleton.mpr hs).trans (by norm_num)
  have hn : ∃ x ∈ S, ∃ y ∈ S, x < y := by
    push Not at hs
    obtain ⟨x, hx, y, hy, hne⟩ := hs
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨x, hx, y, hy, hlt⟩
    · exact ⟨y, hy, x, hx, hlt⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hsub : S ⊆ {x, y} := by
    intro z hz
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · exact (h z hz x hx y hy hzx hxy).elim
    · simp
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · exact (h x hx z hz y hy hxz hzy).elim
    · simp
    · exact (h x hx y hy z hz hxy hyz).elim
  exact (Set.encard_mono hsub).trans (Set.encard_pair hxy.ne).le

private lemma reciprocalTriple {A B : ℝ → ℝ} (hA : Continuous A)
    {x y z : ℝ} (hx : x ∈ reciprocalValues A B) (hy : y ∈ reciprocalValues A B)
    (hz : z ∈ reciprocalValues A B) (hxy : x < y) (hyz : y < z) :
    ∃ p q w, ReciprocalSolution A B p ∧ ReciprocalSolution A B q ∧ ReciprocalSolution A B w ∧
      (∀ t, p t < q t) ∧ (∀ t, q t < w t) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨p, q, w, hp, hq, hw, hp.strictOrder hA hq hxy, hq.strictOrder hA hw hyz⟩

private lemma neg_reciprocalSolution {A B y : ℝ → ℝ} (hy : ReciprocalSolution A B y) :
    ReciprocalSolution A (-B) (-y) := by
  refine ⟨fun t => neg_ne_zero.mpr (hy.nonzero t), fun t => ?_,
    fun t => congrArg Neg.neg (hy.periodic t)⟩
  convert (hy.hasDerivAt t).neg using 1
  simp only [Pi.neg_apply, neg_neg, div_neg]
  ring

private lemma shift_reciprocalSolution {A B y : ℝ → ℝ} (hy : ReciprocalSolution A B y) (a : ℝ) :
    ReciprocalSolution (fun t => A (t + a)) (fun t => B (t + a)) (fun t => y (t + a)) := by
  refine ⟨fun t => hy.nonzero (t + a), fun t => ?_, fun t => ?_⟩
  · exact (hy.hasDerivAt (t + a)).comp_add_const t a
  · rw [add_right_comm, hy.periodic]

private lemma exists_phase {c s : ℝ} (h : c ≠ 0 ∨ s ≠ 0) :
    ∃ k > 0, ∃ α : ℝ, c = k * cos α ∧ s = k * sin α := by
  let z : ℂ := ⟨c, s⟩
  have hz : z ≠ 0 := by
    intro he
    exact h.elim (fun hn => hn (congrArg Complex.re he)) (fun hn => hn (congrArg Complex.im he))
  exact ⟨‖z‖, norm_pos_iff.mpr hz, Complex.arg z, (Complex.norm_mul_cos_arg z).symm,
    (Complex.norm_mul_sin_arg z).symm⟩

private lemma cosine_branches {X : ℝ} (hX₁ : -1 < X) (hX₂ : X < 1) :
    ∃ θ ∈ Ioo (0 : ℝ) π, cos θ = X ∧
      (∀ t ∈ Ioo (-θ) θ, X < cos t) ∧ (∀ t ∈ Ioo θ (2 * π - θ), cos t < X) := by
  let θ := arccos X
  have ht₁ : 0 < θ := arccos_pos.mpr hX₂
  have ht₂ : θ < π := arccos_lt_pi.mpr hX₁
  have ht₃ : cos θ = X := cos_arccos hX₁.le hX₂.le
  refine ⟨θ, ⟨ht₁, ht₂⟩, ht₃, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← ht₃, ← cos_abs t]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) ht₂.le (abs_lt.mpr ht)
  · rw [← ht₃]
    by_cases h : t ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi ht₁.le h ht.1
    · have ht' : cos (2 * π - t) = cos t := by
        rw [← neg_add_eq_sub, cos_add_two_pi, cos_neg]
      rw [← ht']
      exact cos_lt_cos_of_nonneg_of_le_pi ht₁.le (by linarith) (by linarith [ht.2])

private lemma no_triple_of_projective_case {k X d e v : ℝ}
    (hk : 0 < k) (hX₁ : -1 < X) (hX₂ : X < 1)
    (he : 0 < e) (hd : X ^ 2 + (d / e) ^ 2 < 1)
    {p q w : ℝ → ℝ}
    (hp : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) p)
    (hq : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) q)
    (hw : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) w)
    (hpq : ∀ t, p t < q t) (hqw : ∀ t, q t < w t) : False := by
  let A (t : ℝ) := k * (cos t - X)
  let B (t : ℝ) := d + e * sin t + v * A t
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  obtain ⟨θ, hθ, hcos, hpos, hneg⟩ := cosine_branches hX₁ hX₂
  have hsn : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hss : (sin θ) ^ 2 + X ^ 2 = 1 := by
    simpa [hcos] using sin_sq_add_cos_sq θ
  have hd₁ : -(sin θ) < d / e := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ -(sin θ) - d / e by linarith),
      mul_nonneg hsn.le (sub_nonneg.mpr hn)]
  have hd₂ : d / e < sin θ := by
    by_contra! hn
    nlinarith [sq_nonneg (d / e - sin θ), mul_nonneg hsn.le (sub_nonneg.mpr hn)]
  have hAa : A (-θ) = 0 := by simp [A, hcos]
  have hAb : A θ = 0 := by simp [A, hcos]
  have hAc : A (2 * π - θ) = 0 := by rw [← neg_add_eq_sub]; simp [A, hcos, cos_add_two_pi]
  have hBa : B (-θ) < 0 := by
    have hh := (div_lt_iff₀ he).mp hd₂
    simp only [B, sin_neg, hAa, mul_zero, add_zero]
    linarith
  have hBb : 0 < B θ := by
    have hh := (lt_div_iff₀ he).mp hd₁
    simp only [B, hAb, mul_zero, add_zero]
    linarith
  have hBp : Function.Periodic B (2 * π) := fun t => by simp [B, A, sin_add_two_pi, cos_add_two_pi]
  have hAp (t) (ht : t ∈ Ioo (-θ) θ) : 0 < A t := mul_pos hk (sub_pos.mpr (hpos t ht))
  have hAn (t) (ht : t ∈ Ioo θ (2 * π - θ)) : A t < 0 :=
    mul_neg_of_pos_of_neg hk (sub_neg.mpr (hneg t ht))
  have hder (t) (ht : A t ≠ 0) :
      HasDerivAt (fun t => B t / A t)
        (k * e * (1 - (X * cos t - (d / e) * sin t)) / A t ^ 2) t := by
    have hda : HasDerivAt A (k * -sin t) t :=
      ((hasDerivAt_cos t).sub_const X).const_mul k
    have hdb : HasDerivAt B (e * cos t + v * (k * -sin t)) t :=
      (((hasDerivAt_sin t).const_mul e).const_add d).add (hda.const_mul v)
    convert hdb.div hda ht using 1
    apply congrArg (fun z => z / A t ^ 2)
    have hh : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
    have hd' : e * (d / e) = d := by field_simp
    calc
      k * e * (1 - (X * cos t - d / e * sin t)) =
          k * (e * (1 - X * cos t) + d * sin t) := by
        linear_combination k * sin t * hd'
      _ = _ := by
        dsimp [A, B]
        linear_combination -k * e * hh
  have hderpos (t : ℝ) (ht : A t ≠ 0) :
      0 < deriv (fun t => B t / A t) t := by
    rw [(hder t ht).deriv]
    refine div_pos (mul_pos (mul_pos hk he) ?_) (sq_pos_of_ne_zero ht)
    nlinarith [sq_nonneg (X - cos t), sq_nonneg (-(d / e) - sin t), sin_sq_add_cos_sq t]
  have hm (a b : ℝ) (hₙ : ∀ t ∈ Ioo a b, A t ≠ 0) :
      MonotoneOn (fun t => B t / A t) (Ioo a b) := by
    apply StrictMonoOn.monotoneOn (strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (hB.continuousOn.div hA.continuousOn hₙ) ?_)
    rw [isOpen_Ioo.interior_eq]
    exact fun t ht => hderpos t (hₙ t ht)
  have h₁ : -θ < θ := by linarith [hθ.1]
  have h₂ : θ < 2 * π - θ := by linarith [hθ.2]
  have hc : 2 * π - θ = -θ + 2 * π := by ring
  have hm₁ := hm (-θ) θ (fun t ht => (hAp t ht).ne')
  have hm₂ := hm θ (2 * π - θ) (fun t ht => (hAn t ht).ne)
  rcases sign_const hq.continuous hq.nonzero with hposq | hnegq
  · exact no_third_reciprocal_solution hA hB hq hw hp hqw
      (fun t => mul_pos (hposq t) ((hposq t).trans (hqw t)))
      (Or.inr hpq) h₁ h₂ hc hAa hAb hAc hAp hAn hBa hBb hBp hm₁ hm₂
  · exact no_third_reciprocal_solution hA hB hp hq hw hpq
      (fun t => mul_pos_of_neg_of_neg ((hpq t).trans (hnegq t)) (hnegq t))
      (Or.inl hqw) h₁ h₂ hc hAa hAb hAc hAp hAn hBa hBb hBp hm₁ hm₂

private lemma no_triple_of_normalized_nonnegative_sine {k X d e v : ℝ} (hk : 0 < k)
    (he : 0 ≤ e) (hind : d ≠ 0 ∨ e ≠ 0) {p q w : ℝ → ℝ}
    (hp : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) p)
    (hq : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) q)
    (hw : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) w)
    (hpq : ∀ t, p t < q t) (hqw : ∀ t, q t < w t) : False := by
  let A (t : ℝ) := k * (cos t - X)
  let B (t : ℝ) := d + e * sin t + v * A t
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B A; fun_prop
  have hAp : Function.Periodic A (2 * π) := fun t => by simp [A, cos_add_two_pi]
  have hBp : Function.Periodic B (2 * π) := fun t => by simp [B, A, sin_add_two_pi, cos_add_two_pi]
  have hne t := (hpq t).ne
  have hcomb (z : ℝ) := no_distinct_pair_of_signed_combination (k := z) hA hB hAp hBp hp hq hne
  by_cases hX₁ : -1 < X
  swap
  · have hsign t : 0 ≤ A t :=
      mul_nonneg hk.le (sub_nonneg.mpr ((not_lt.mp hX₁).trans (neg_one_le_cos t)))
    exact no_distinct_pair_of_signed_cubic hp hq hne (Or.inl hsign)
      ⟨0, (mul_pos hk (by simp; linarith)).ne'⟩
  by_cases hX₂ : X < 1
  swap
  · have hsign t : A t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr ((cos_le_one t).trans (not_lt.mp hX₂)))
    exact no_distinct_pair_of_signed_cubic hp hq hne (Or.inr hsign)
      ⟨π, (mul_neg_of_pos_of_neg hk (by rw [cos_pi]; linarith)).ne⟩
  by_cases he₀ : e = 0
  · have hd₀ := hind.resolve_right (not_not.mpr he₀)
    have heq (t : ℝ) : B t + (-v) * A t = d := by simp [B, he₀]
    exact hcomb (-v) ((le_total 0 d).imp (fun h t => heq t ▸ h) (fun h t => heq t ▸ h))
      ⟨0, by rw [heq]; exact hd₀⟩
  have he' : 0 < e := lt_of_le_of_ne he (Ne.symm he₀)
  by_cases hQ : X ^ 2 + (d / e) ^ 2 < 1
  · exact no_triple_of_projective_case hk hX₁ hX₂ he' hQ hp hq hw hpq hqw
  obtain ⟨θ, hθ, hcos, _, _⟩ := cosine_branches hX₁ hX₂
  let S := sin θ
  have hS : 0 < S := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hunit : S ^ 2 + X ^ 2 = 1 := by simpa [S, hcos] using sin_sq_add_cos_sq θ
  have hdist : S ≤ |d / e| := by
    by_contra! hlt
    have heq : |d / e| ^ 2 = (d / e) ^ 2 := sq_abs _
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hS (abs_nonneg (d / e))),
      not_lt.mp hQ]
  rcases le_total 0 (d / e) with hdp | hdn
  · have hde : e * S ≤ d := by
      rw [abs_of_nonneg hdp] at hdist
      linarith [(le_div_iff₀ he').mp hdist]
    let z := -v - e * X / (k * S)
    have heq (t : ℝ) :
        B t + z * A t = d - e * S + e / S * (1 + S * sin t - X * cos t) := by
      dsimp [B, z, A]
      field_simp [hk.ne', hS.ne']
      linear_combination e * hunit
    have hsign t : 0 ≤ B t + z * A t := by
      rw [heq]
      apply add_nonneg (sub_nonneg.mpr hde) (mul_nonneg (div_nonneg he hS.le) _)
      nlinarith [sq_nonneg (X - cos t), sq_nonneg (-S - sin t), sin_sq_add_cos_sq t]
    exact hcomb z (Or.inl hsign) ⟨θ, by
      rw [heq, hcos]
      have hpos : 0 < 1 + S * sin θ - X * X := by
        change 0 < 1 + S * S - X * X
        nlinarith [sq_pos_of_pos hS]
      exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hde) (mul_pos (div_pos he' hS) hpos)).ne'⟩
  · have hde : d ≤ -(e * S) := by
      rw [abs_of_nonpos hdn] at hdist
      have hh : d / e ≤ -S := by linarith
      have h := (div_le_iff₀ he').mp hh
      linarith
    let z := -v + e * X / (k * S)
    have heq (t : ℝ) :
        -(B t + z * A t) = -d - e * S + e / S * (1 - S * sin t - X * cos t) := by
      dsimp [B, z, A]
      field_simp [hk.ne', hS.ne']
      linear_combination e * hunit
    have hsign t : B t + z * A t ≤ 0 := by
      apply neg_nonneg.mp
      rw [heq]
      apply add_nonneg (by linarith) (mul_nonneg (div_nonneg he hS.le) _)
      nlinarith [sq_nonneg (X - cos t), sq_nonneg (S - sin t), sin_sq_add_cos_sq t]
    exact hcomb z (Or.inr hsign) ⟨-θ, by
      apply neg_ne_zero.mp
      rw [heq, cos_neg, hcos, sin_neg]
      have hpos : 0 < 1 - S * (-sin θ) - X * X := by
        change 0 < 1 - S * (-S) - X * X
        nlinarith [sq_pos_of_pos hS]
      exact (add_pos_of_nonneg_of_pos (by linarith) (mul_pos (div_pos he' hS) hpos)).ne'⟩

private lemma no_triple_of_normalized {k X d e v : ℝ} (hk : 0 < k)
    (hind : d ≠ 0 ∨ e ≠ 0) {p q w : ℝ → ℝ}
    (hp : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) p)
    (hq : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) q)
    (hw : ReciprocalSolution (fun t => k * (cos t - X))
      (fun t => d + e * sin t + v * (k * (cos t - X))) w)
    (hpq : ∀ t, p t < q t) (hqw : ∀ t, q t < w t) : False := by
  rcases le_total 0 e with h | h
  · exact no_triple_of_normalized_nonnegative_sine hk h hind hp hq hw hpq hqw
  have H : -(fun t => d + e * sin t + v * (k * (cos t - X))) =
      (fun t => -d + (-e) * sin t + (-v) * (k * (cos t - X))) := by
    funext t
    simp only [Pi.neg_apply]
    ring
  have hn (r : ℝ → ℝ)
      (hr : ReciprocalSolution (fun t => k * (cos t - X))
        (fun t => d + e * sin t + v * (k * (cos t - X))) r) := H ▸ neg_reciprocalSolution hr
  exact no_triple_of_normalized_nonnegative_sine hk (neg_nonneg.mpr h)
    (hind.imp neg_ne_zero.mpr neg_ne_zero.mpr) (hn w hw) (hn q hq) (hn p hp)
    (fun t => neg_lt_neg (hqw t)) (fun t => neg_lt_neg (hpq t))

private lemma at_most_two_nonzero_independent (a b : Fin 3 → ℝ)
    (hA : trigCoeff a ≠ 0) (hB : ∀ v, trigCoeff b ≠ fun t => v * trigCoeff a t) :
    (reciprocalValues (trigCoeff a) (trigCoeff b)).encard ≤ 2 := by
  apply reciprocalValues.encard_le_two
  intro x hx y hy z hz hxy hyz
  obtain ⟨p, q, w, hp, hq, hw, hpq, hqw⟩ :=
    reciprocalTriple (continuous_trigCoeff a) hx hy hz hxy hyz
  by_cases h : a 2 ≠ 0 ∨ a 1 ≠ 0
  swap
  · push Not at h
    have hAc : ∀ t, trigCoeff a t = a 0 := by simp [trigCoeff, h.1, h.2]
    have han : a 0 ≠ 0 := by
      intro hz
      exact hA (funext fun t => (hAc t).trans hz)
    exact no_distinct_pair_of_signed_cubic hp hq (fun t => (hpq t).ne)
      ((le_total 0 (a 0)).imp (fun h t => by rw [hAc]; exact h)
        (fun h t => by rw [hAc]; exact h))
      ⟨0, by rwa [hAc]⟩
  obtain ⟨k, hk, α, hα₂, hα₁⟩ := exists_phase h
  let X := -a 0 / k
  let c := b 1 * sin α + b 2 * cos α
  let e := b 1 * cos α - b 2 * sin α
  let d := b 0 + c * X
  let v := c / k
  have hX : -k * X = a 0 := by dsimp [X]; field_simp
  have hv : v * k = c := by dsimp [v]; field_simp
  have haeq : (fun t => trigCoeff a (t + α)) = fun t => k * (cos t - X) := by
    funext t
    simp only [trigCoeff, cos_add, sin_add, hα₁, hα₂]
    linear_combination k * cos t * sin_sq_add_cos_sq α - hX
  have hbeq : (fun t => trigCoeff b (t + α)) =
      fun t => d + e * sin t + v * (k * (cos t - X)) := by
    funext t
    simp only [trigCoeff, cos_add, sin_add]
    dsimp [d, e, c]
    linear_combination -(cos t - X) * hv
  have hind : d ≠ 0 ∨ e ≠ 0 := by
    by_contra! h
    apply hB v
    funext t
    have ha := congrFun haeq (t - α)
    have hb := congrFun hbeq (t - α)
    simpa [h.1, h.2, ← ha] using hb
  exact no_triple_of_normalized hk hind
    (haeq ▸ hbeq ▸ shift_reciprocalSolution hp α)
    (haeq ▸ hbeq ▸ shift_reciprocalSolution hq α)
    (haeq ▸ hbeq ▸ shift_reciprocalSolution hw α)
    (fun t => hpq (t + α)) (fun t => hqw (t + α))

-- Away from equilibria, translating a primitive of 1/F produces nearby periodic solutions.
private lemma separable_nonisolated {C F x : ℝ → ℝ} (hF : Continuous F)
    (hx : ∀ t, HasDerivAt x (C t * F (x t)) t)
    (hper : Function.Periodic x (2 * π)) (hn : ∀ t, F (x t) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → ℝ, (∀ t, HasDerivAt y (C t * F (y t)) t) ∧
      Function.Periodic y (2 * π) ∧ |y 0 - x 0| < δ ∧ y 0 ≠ x 0 := by
  let R := range x
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hRc : IsCompact R := by
    change IsCompact (range x)
    rw [← hper.image_Icc two_pi_pos (0 : ℝ)]
    exact isCompact_Icc.image hxc
  have hnon : R.Nonempty := ⟨x 0, 0, rfl⟩
  obtain ⟨m, hm⟩ := hRc.exists_isLeast hnon
  obtain ⟨M, hM⟩ := hRc.exists_isGreatest hnon
  have hRord : R.OrdConnected := by
    change (range x).OrdConnected
    rw [← image_univ]
    exact (isPreconnected_univ.image x hxc.continuousOn).ordConnected
  have hcover := hRord.out hm.1 hM.1
  obtain ⟨c, hc, hsign⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ R, 0 < c * F z := by
    rcases sign_const (hF.comp hxc) hn with h | h
    · exact ⟨1, one_ne_zero, by rintro _ ⟨t, rfl⟩; simpa using h t⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by
        rintro _ ⟨t, rfl⟩
        simpa using neg_pos.mpr (h t)⟩
  let U := {z | 0 < c * F z}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul hF)
  obtain ⟨lm, rm, hIm, hUm⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hsign m hm.1))
  obtain ⟨lM, rM, hIM, hUM⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hsign M hM.1))
  obtain ⟨l, hml, hlm⟩ := exists_between hIm.1
  obtain ⟨r, hMr, hrM⟩ := exists_between hIM.2
  have hmM : m ≤ M := hM.2 hm.1
  have hlr : l < r := hlm.trans_le (hmM.trans hMr.le)
  have hIU : Icc l r ⊆ U := by
    intro z hz
    by_cases hz₁ : z < m
    · exact hUm ⟨hml.trans_le hz.1, hz₁.trans hIm.2⟩
    by_cases hz₂ : M < z
    · exact hUM ⟨hIM.1.trans hz₂, hz.2.trans_lt hrM⟩
    exact hsign z (hcover ⟨not_lt.mp hz₁, not_lt.mp hz₂⟩)
  have hzF (z : ℝ) (hz : z ∈ Icc l r) : F z ≠ 0 :=
    (mul_ne_zero_iff.mp (hIU hz).ne').2
  let P (z : ℝ) := c / F z
  have hP : ContinuousOn P (Icc l r) := continuousOn_const.div hF.continuousOn hzF
  have hPpos (z : ℝ) (hz : z ∈ Icc l r) : 0 < P z := by
    have h : 0 < c * F z := hIU hz
    have he : P z = c * F z / (F z) ^ 2 := by
      dsimp [P]
      field_simp [hzF z hz]
    rw [he]
    exact div_pos h (sq_pos_of_ne_zero (hzF z hz))
  let g (z : ℝ) := ∫ v in l..z, P v
  have hg : ContinuousOn g (Icc l r) := by
    have hi : ContinuousOn P (uIcc l r) := by simpa only [uIcc_of_le hlr.le] using hP
    simpa only [uIcc_of_le hlr.le, g] using
      intervalIntegral.continuousOn_primitive_interval' hi.intervalIntegrable left_mem_uIcc
  have hgd (z : ℝ) (hz : z ∈ Ioo l r) : HasDerivAt g (P z) z := by
    have hsub : uIcc l z ⊆ Icc l r := by
      rw [uIcc_of_le hz.1.le]
      exact Icc_subset_Icc_right hz.2.le
    have hmem : Icc l r ∈ 𝓝 z := mem_of_superset (isOpen_Ioo.mem_nhds hz) Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right ((hP.mono hsub).intervalIntegrable)
      ((hP.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hP.continuousAt hmem)
  have hgm : StrictMonoOn g (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r) hg
    rw [interior_Icc]
    intro z hz
    rw [(hgd z hz).deriv]
    exact hPpos z (Ioo_subset_Icc_self hz)
  have hI := hg.image_Icc_of_monotoneOn hlr.le hgm.monotoneOn
  obtain ⟨τ, hτc, hτg, hgτ, hτo, hτd⟩ := exists_interval_inverse hg hgd
    (fun z hz => (hPpos z (Ioo_subset_Icc_self hz)).ne')
    ⟨fun z hz => hI ▸ mem_image_of_mem g hz, hgm.injOn, fun z hz => hI.symm ▸ hz⟩
    (Or.inl ⟨rfl, rfl⟩)
  have hmin : g l < g m := hgm ⟨le_rfl, hlr.le⟩ ⟨hlm.le, hmM.trans hMr.le⟩ hlm
  have hmax : g M < g r := hgm ⟨hlm.le.trans hmM, hMr.le⟩ ⟨hlr.le, le_rfl⟩ hMr
  have hxmap (t : ℝ) : x t ∈ Ioo l r := by
    have ht : x t ∈ R := ⟨t, rfl⟩
    exact ⟨hlm.trans_le (hm.2 ht), (hM.2 ht).trans_lt hMr⟩
  have hgmX (t : ℝ) : g m ≤ g (x t) :=
    hgm.monotoneOn ⟨hlm.le, hmM.trans hMr.le⟩ (Ioo_subset_Icc_self (hxmap t)) (hm.2 ⟨t, rfl⟩)
  have hMXg (t : ℝ) : g (x t) ≤ g M :=
    hgm.monotoneOn (Ioo_subset_Icc_self (hxmap t)) ⟨hlm.le.trans hmM, hMr.le⟩ (hM.2 ⟨t, rfl⟩)
  have hxg (t : ℝ) : g (x t) ∈ Ioo (g l) (g r) :=
    ⟨hmin.trans_le (hgmX t), (hMXg t).trans_lt hmax⟩
  have hgτ₀ := hgτ _ (Ioo_subset_Icc_self (hxmap 0))
  have hcont : ContinuousAt (fun ε : ℝ => τ (g (x 0) + ε)) 0 := by
    have hmem : Icc (g l) (g r) ∈ 𝓝 (g (x 0)) :=
      mem_of_superset (isOpen_Ioo.mem_nhds (hxg 0)) Ioo_subset_Icc_self
    have h := hτc.continuousAt hmem
    exact h.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero _)
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), |τ (g (x 0) + ε) - x 0| < δ := by
    have hmem : Ioo (x 0 - δ) (x 0 + δ) ∈ 𝓝 (τ (g (x 0) + 0)) := by
      rw [add_zero, hgτ₀]
      exact Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
    have h := hcont.eventually hmem
    filter_upwards [h] with ε he
    exact abs_lt.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
  obtain ⟨ε₁, ε₂, hε, hsmall⟩ := he.exists_Ioo_subset
  obtain ⟨ε, hεp, hεq⟩ := exists_between (lt_min hε.2 (sub_pos.mpr hmax))
  have hεr : ε < g r - g M := hεq.trans_le (min_le_right ..)
  have hεsmall : |τ (g (x 0) + ε) - x 0| < δ :=
    hsmall ⟨hε.1.trans hεp, hεq.trans_le (min_le_left ..)⟩
  let y (t : ℝ) := τ (g (x t) + ε)
  have hyin (t : ℝ) : g (x t) + ε ∈ Ioo (g l) (g r) := by
    exact ⟨by linarith [(hxg t).1], by linarith [hMXg t]⟩
  have hyd (t : ℝ) : HasDerivAt y (C t * F (y t)) t := by
    have h₁ := (hgd _ (hxmap t)).comp t (hx t)
    have h₂ := hτd _ (hyin t)
    convert h₂.comp t (h₁.add_const ε) using 1
    · rfl
    change C t * F (y t) = (c / F (y t))⁻¹ * (c / F (x t) * (C t * F (x t)))
    field_simp [hc, hn t, hzF _ (Ioo_subset_Icc_self (hτo (hyin t)))]
  refine ⟨y, hyd, fun t => by dsimp [y]; rw [hper], hεsmall, ?_⟩
  intro heq
  have hh := (hτg _ (Ioo_subset_Icc_self (hyin 0))).2
  change g (y 0) = g (x 0) + ε at hh
  rw [heq] at hh
  linarith

private lemma limit_cycle_is_equilibrium_of_separable {a b : Fin 3 → ℝ}
    {C F x : ℝ → ℝ} (hF : Continuous F)
    (he : ∀ t z : ℝ, trigCoeff a t * z ^ 3 + trigCoeff b t * z ^ 2 = C t * F z)
    (hx : IsLimitCycle a b x) : F (x 0) = 0 := by
  by_contra hh
  have hn (t : ℝ) : F (x t) ≠ 0 := by
    intro ht
    have hc : IsPeriodicSolution a b (fun _ => x t) := by
      refine ⟨fun u => ?_, fun _ => rfl⟩
      rw [he, ht, mul_zero]
      exact hasDerivAt_const u (x t)
    obtain ⟨k, _, hk⟩ := solution_difference hx.1 hc 0 t
    have heq : x 0 = x t := by simpa [sub_eq_zero] using hk.symm
    exact hh (heq ▸ ht)
  obtain ⟨δ, hδ, hIso⟩ := hx.2
  obtain ⟨y, hyd, hyp, hyδ, hyne⟩ := separable_nonisolated hF
    (fun t => he t (x t) ▸ hx.1.1 t) hx.1.2 hn hδ
  have hy : IsPeriodicSolution a b y := ⟨fun t => (he t (y t)).symm ▸ hyd t, hyp⟩
  exact hyne (hIso y hy hyδ)

private lemma encard_at_most_three (a b : Fin 3 → ℝ) : (limitCycleValues a b).encard ≤ 3 := by
  let S := limitCycleValues a b
  by_cases hA : trigCoeff a = 0
  · have hs : S ⊆ {0} := by
      rintro u ⟨x, hx, rfl⟩
      have he (t z : ℝ) :
          trigCoeff a t * z ^ 3 + trigCoeff b t * z ^ 2 = trigCoeff b t * (z ^ 2) := by
        simp [hA]
      have h := limit_cycle_is_equilibrium_of_separable (continuous_id.pow 2) he hx
      simpa using h
    exact (Set.encard_mono hs).trans (by simp)
  by_cases hB : ∃ k, trigCoeff b = fun t => k * trigCoeff a t
  · obtain ⟨k, hk⟩ := hB
    have hs : S ⊆ {0, -k} := by
      rintro u ⟨x, hx, rfl⟩
      have he (t z : ℝ) :
          trigCoeff a t * z ^ 3 + trigCoeff b t * z ^ 2 =
            trigCoeff a t * (z ^ 2 * (z + k)) := by rw [hk]; ring
      have h := limit_cycle_is_equilibrium_of_separable
        ((continuous_id.pow 2).mul (continuous_id.add continuous_const)) he hx
      change x 0 ^ 2 * (x 0 + k) = 0 at h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)
    exact (Set.encard_mono hs).trans (by
      exact (Set.encard_insert_le ({-k} : Set ℝ) 0).trans (by
        rw [Set.encard_singleton]
        norm_num))
  push Not at hB
  let V := reciprocalValues (trigCoeff a) (trigCoeff b)
  have hmap : MapsTo Inv.inv (S \ {0}) V := by
    intro u hu
    obtain ⟨⟨x, hx, rfl⟩, hn⟩ := hu
    exact ⟨fun t => (x t)⁻¹, reciprocalSolution_of_periodic hx.1 hn, rfl⟩
  have hcount := (Set.encard_le_encard_of_injOn hmap inv_injective.injOn).trans
    (at_most_two_nonzero_independent a b hA hB)
  refine (Set.encard_le_encard_sdiff_add_encard S {0}).trans ?_
  rw [Set.encard_singleton]
  exact (add_le_add_left hcount (1 : ℕ∞)).trans (by norm_num)

open scoped NNReal
open Metric

-- Write the reciprocal solution as y(t) = σ u(t) - sin t, where σ is 1 or -1.
-- Truncating u below at 3/2 keeps the shooting field Lipschitz for all initial data.
-- The displacement estimate below keeps the returning trajectory above that cutoff.
private noncomputable def shootingTerm (σ t u : ℝ) : ℝ :=
  sin t / (σ * max u (3 / 2) - sin t)

private lemma shooting_den_lower {σ : ℝ} (hσ : |σ| = 1) (t u : ℝ) :
    1 / 2 ≤ |σ * max u (3 / 2) - sin t| := by
  have h := abs_sub_abs_le_abs_sub (σ * max u (3 / 2)) (sin t)
  have hm : 0 ≤ max u (3 / 2) := (by norm_num : (0 : ℝ) ≤ 3 / 2).trans (le_max_right ..)
  rw [abs_mul, hσ, one_mul, abs_of_nonneg hm] at h
  linarith [abs_sin_le_one t, le_max_right u (3 / 2 : ℝ)]

private lemma shooting_den_ne {σ : ℝ} (hσ : |σ| = 1) (t u : ℝ) :
    σ * max u (3 / 2) - sin t ≠ 0 := by
  exact abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (shooting_den_lower hσ t u))

private lemma shooting_term_abs {σ : ℝ} (hσ : |σ| = 1) (t u : ℝ) :
    |shootingTerm σ t u| ≤ 2 := by
  rw [shootingTerm, abs_div, div_le_iff₀ (abs_pos.mpr (shooting_den_ne hσ t u))]
  linarith [abs_sin_le_one t, shooting_den_lower hσ t u]

private lemma shooting_lipschitz {σ : ℝ} (hσ : |σ| = 1) (t u v : ℝ) :
    |shootingTerm σ t u - shootingTerm σ t v| ≤ 4 * |u - v| := by
  unfold shootingTerm
  let a := σ * max u (3 / 2) - sin t
  let b := σ * max v (3 / 2) - sin t
  have ha : a ≠ 0 := shooting_den_ne hσ t u
  have hb : b ≠ 0 := shooting_den_ne hσ t v
  change |sin t / a - sin t / b| ≤ _
  rw [div_sub_div _ _ ha hb, mul_comm a (sin t), ← mul_sub, abs_div, abs_mul, abs_mul]
  have hab : 0 < |a| * |b| := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hb)
  rw [div_le_iff₀ hab]
  have hd : b - a = σ * (max v (3 / 2) - max u (3 / 2)) := by dsimp [a, b]; ring
  rw [hd, abs_mul, hσ, one_mul]
  have hdiff : |max v (3 / 2) - max u (3 / 2)| ≤ |u - v| := by
    rw [abs_sub_comm u v]
    exact abs_max_sub_max_le_abs v u _
  calc
    |sin t| * |max v (3 / 2) - max u (3 / 2)| ≤ 1 * |u - v| :=
      mul_le_mul (abs_sin_le_one t) hdiff (abs_nonneg _) zero_le_one
    _ ≤ 4 * |u - v| * (|a| * |b|) := by
      have h : (1 : ℝ) / 4 ≤ |a| * |b| := by
        have ha' := shooting_den_lower hσ t u
        have hb' := shooting_den_lower hσ t v
        exact (by norm_num : (1 : ℝ) / 4 = 1 / 2 * (1 / 2)).le.trans
          (mul_le_mul ha' hb' (by norm_num) (abs_nonneg _))
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (u - v))]

private lemma shooting_term_continuous {σ : ℝ} (hσ : |σ| = 1) (u : ℝ) :
    Continuous (fun t => shootingTerm σ t u) :=
  continuous_sin.div (continuous_const.sub continuous_sin) (fun t => shooting_den_ne hσ t u)

-- Pair the two half-periods. The resulting integral is independent of the choice of sign.
private lemma baseline_shooting_integral {σ r : ℝ} (hσ : |σ| = 1) (hr : 3 / 2 ≤ r) :
    (∫ t in 0..2 * π, shootingTerm σ t r) =
      ∫ t in 0..π, 2 * sin t ^ 2 / (r ^ 2 - sin t ^ 2) := by
  let f := fun t => shootingTerm σ t r
  have hf : Continuous f := shooting_term_continuous hσ r
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := f)
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π))
  have hshift : (∫ t in π..2 * π, f t) = ∫ t in 0..π, f (t + π) := by
    simpa only [zero_add, two_mul] using (intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := π) f π).symm
  rw [hshift, ← intervalIntegral.integral_add (f := f) (g := fun t => f (t + π))
    (hf.intervalIntegrable 0 π)
    ((hf.comp (continuous_id.add continuous_const)).intervalIntegrable 0 π)] at hsplit
  change (∫ t in 0..2 * π, f t) = _
  rw [← hsplit]
  apply intervalIntegral.integral_congr
  intro t _
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have ha : σ * r - sin t ≠ 0 := by
    simpa only [max_eq_left hr] using shooting_den_ne hσ t r
  have hb : σ * r + sin t ≠ 0 := by
    simpa only [max_eq_left hr, sin_add_pi, sub_neg_eq_add] using shooting_den_ne hσ (t + π) r
  simp only [f, shootingTerm, max_eq_left hr, sin_add_pi, sub_neg_eq_add]
  rw [div_add_div _ _ ha hb]
  have he : (σ * r - sin t) * (σ * r + sin t) = r ^ 2 - sin t ^ 2 := by
    linear_combination r ^ 2 * hσ₂
  rw [he]
  congr 1
  ring

private lemma baseline_shooting_bounds {σ : ℝ} (hσ : |σ| = 1) :
    π / 4 ≤ (∫ t in 0..2 * π, shootingTerm σ t 2) ∧
    (∫ t in 0..2 * π, shootingTerm σ t 4) ≤ π / 15 := by
  rw [baseline_shooting_integral hσ (by norm_num : (3 : ℝ) / 2 ≤ 2),
    baseline_shooting_integral hσ (by norm_num : (3 : ℝ) / 2 ≤ 4)]
  have hs (t : ℝ) : sin t ^ 2 ≤ 1 := by
    nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
  have hi : (∫ t in 0..π, sin t ^ 2) = π / 2 := by
    rw [integral_sin_sq]
    simp
  have hl : (∫ t in 0..π, (1 / 2 : ℝ) * sin t ^ 2) = π / 4 := by
    rw [intervalIntegral.integral_const_mul, hi]
    ring
  have hu : (∫ t in 0..π, (2 / 15 : ℝ) * sin t ^ 2) = π / 15 := by
    rw [intervalIntegral.integral_const_mul, hi]
    ring
  have hp (r : ℝ) (hr : 2 ≤ r) (t : ℝ) : 0 < r ^ 2 - sin t ^ 2 := by
    nlinarith [hs t, sq_nonneg (r - 2)]
  have hc (r : ℝ) (hr : 2 ≤ r) :
      Continuous (fun t => 2 * sin t ^ 2 / (r ^ 2 - sin t ^ 2)) :=
    (continuous_const.mul (continuous_sin.pow 2)).div
      (continuous_const.sub (continuous_sin.pow 2)) (fun t => (hp r hr t).ne')
  constructor
  · rw [← hl]
    refine intervalIntegral.integral_mono_on pi_pos.le
      ((continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable ..)
      ((hc 2 le_rfl).intervalIntegrable ..) (fun t _ => ?_)
    rw [le_div_iff₀ (hp 2 le_rfl t)]
    nlinarith [sq_nonneg (sin t ^ 2)]
  · rw [← hu]
    refine intervalIntegral.integral_mono_on pi_pos.le ((hc 4 (by norm_num)).intervalIntegrable ..)
      ((continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable ..) (fun t _ => ?_)
    rw [div_le_iff₀ (hp 4 (by norm_num) t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hs t)) (sq_nonneg (sin t))]

private noncomputable def shootingField (σ t u : ℝ) : ℝ :=
  σ / 10000 * (shootingTerm σ t u - 1 / 16)

private lemma shooting_field_bound {σ : ℝ} (hs : |σ| = 1) (t u : ℝ) :
    ‖shootingField σ t u‖ ≤ 3 / 10000 := by
  have h := abs_sub (shootingTerm σ t u) (1 / 16)
  rw [Real.norm_eq_abs, shootingField, abs_mul, abs_div, hs]
  norm_num at h ⊢
  linarith [shooting_term_abs hs t u]

private lemma shooting_flow {σ : ℝ} (hs : |σ| = 1) :
    ∃ α : ℝ → ℝ → ℝ, (∀ r ∈ Icc (2 : ℝ) 4, α r 0 = r ∧
      ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt (α r) (shootingField σ t (α r t))
        (Icc 0 (2 * π)) t) ∧ ContinuousOn (fun r => α r (2 * π)) (Icc 2 4) := by
  let t₀ : Icc 0 (2 * π) := ⟨0, le_rfl, two_pi_pos.le⟩
  have hPL : IsPicardLindelof (shootingField σ) t₀ 3 2 1 (3 / 10000) 1 := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro u _ v _
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, shootingField, ← mul_sub,
        sub_sub_sub_cancel_right, abs_mul, abs_div, hs]
      norm_num
      linarith [shooting_lipschitz hs t u v, abs_nonneg (u - v)]
    · intro u _
      exact (continuous_const.mul
        ((shooting_term_continuous hs u).sub continuous_const)).continuousOn
    · intro t _ u _
      simpa using shooting_field_bound hs t u
    · change (3 / 10000 : ℝ) * max (2 * π - 0) (0 - 0) ≤ 2 - 1
      rw [sub_zero, sub_self, max_eq_left two_pi_pos.le]
      linarith [pi_le_four]
  obtain ⟨α, hα, L, hL⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hsub : Icc (2 : ℝ) 4 ⊆ closedBall (3 : ℝ) (1 : ℝ≥0) := by
    intro u hu
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> norm_num <;> linarith [hu.1, hu.2]
  exact ⟨α, fun r hr => hα r (hsub hr),
    ((hL _ ⟨two_pi_pos.le, le_rfl⟩).continuousOn).mono hsub⟩

private lemma shooting_close {σ r : ℝ} (hs : |σ| = 1) {u : ℝ → ℝ} (hu : u 0 = r)
    (hd : ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt u (shootingField σ t (u t)) (Icc 0 (2 * π)) t)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) : |u t - r| ≤ 1 / 400 := by
  have h := (convex_Icc (0 : ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s _ => shooting_field_bound hs s (u s)) (left_mem_Icc.mpr two_pi_pos.le) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hu, sub_zero, abs_of_nonneg ht.1] at h
  linarith [ht.2, pi_le_four]

private lemma shooting_error {σ r : ℝ} (hs : |σ| = 1) {u : ℝ → ℝ} (hu : u 0 = r)
    (hd : ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt u (shootingField σ t (u t)) (Icc 0 (2 * π)) t) :
    |10000 * σ * (u (2 * π) - r) - ((∫ t in 0..2 * π, shootingTerm σ t r) - 2 * π / 16)| ≤
      (2 * π) / 100 := by
  let T := 2 * π
  have hT : 0 < T := two_pi_pos
  have hc : ContinuousOn u (Icc 0 T) := HasDerivWithinAt.continuousOn hd
  have hterm : ContinuousOn (fun t => shootingTerm σ t (u t)) (Icc 0 T) := by
    apply continuous_sin.continuousOn.div
      ((continuousOn_const.mul (hc.sup continuousOn_const)).sub continuous_sin.continuousOn)
    exact fun t _ => shooting_den_ne hs t (u t)
  have hi : IntervalIntegrable (fun t => shootingTerm σ t (u t)) volume 0 T :=
    (uIcc_of_le hT.le ▸ hterm : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hprim (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => 10000 * σ * u s) (shootingTerm σ t (u t) - 1 / 16) t := by
    convert ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).const_mul (10000 * σ) using 1
    unfold shootingField
    linear_combination -(shootingTerm σ t (u t) - 1 / 16) * hσ₂
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (continuousOn_const.mul hc) hprim (hi.sub (intervalIntegrable_const))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, Pi.mul_apply, Pi.mul_apply, hu] at he
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => shootingTerm σ t (u t) - shootingTerm σ t r) (C := 1 / 100) (by
      intro t ht
      rw [uIoc_of_le hT.le] at ht
      rw [Real.norm_eq_abs]
      linarith [shooting_lipschitz hs t (u t) r, shooting_close hs hu hd (Ioc_subset_Icc_self ht)])
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hi
    ((shooting_term_continuous hs r).intervalIntegrable ..), sub_zero, abs_of_pos hT] at hb
  change |10000 * σ * (u T - r) - ((∫ t in 0..T, shootingTerm σ t r) - T / 16)| ≤ T / 100
  rw [abs_le] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

-- The signed return displacement changes sign between initial heights 2 and 4.
private lemma shooting_return {σ : ℝ} (hs : |σ| = 1) :
    ∃ u : ℝ → ℝ, u (2 * π) = u 0 ∧ (∀ t ∈ Icc 0 (2 * π), 3 / 2 ≤ u t) ∧
      ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt u (shootingField σ t (u t)) (Icc 0 (2 * π)) t := by
  obtain ⟨α, hα, hc⟩ := shooting_flow hs
  let D (r : ℝ) := 10000 * σ * (α r (2 * π) - r)
  have hD : ContinuousOn D (Icc 2 4) := continuousOn_const.mul (hc.sub continuousOn_id)
  have h₂ := hα 2 (by norm_num)
  have h₄ := hα 4 (by norm_num)
  obtain ⟨hb₂, hb₄⟩ := baseline_shooting_bounds hs
  have he₂ := (abs_le.mp (shooting_error hs h₂.1 h₂.2)).1
  have he₄ := (abs_le.mp (shooting_error hs h₄.1 h₄.2)).2
  have hsign : (0 : ℝ) ∈ Icc (D 4) (D 2) := by
    constructor <;> dsimp [D] <;> linarith [pi_pos]
  obtain ⟨r, hr, hDr⟩ := intermediate_value_Icc' (by norm_num) hD hsign
  obtain ⟨h₀, hd⟩ := hα r hr
  have hσ : σ ≠ 0 := abs_pos.mp (hs ▸ zero_lt_one)
  have hret : α r (2 * π) = r := by
    simpa [D, hσ, sub_eq_zero] using hDr
  refine ⟨α r, hret.trans h₀.symm, fun t ht => ?_, hd⟩
  linarith [(abs_le.mp (shooting_close hs h₀ hd ht)).1, hr.1]

private lemma periodic_extension {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : ∀ t x, F (t + T) x = F t x) (hret : u T = u 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F t (u t)) (Icc 0 T) t) :
    ∃ g : ℝ → ℝ, Function.Periodic g T ∧ (∀ t, HasDerivAt g (F t (g t)) t) ∧
      ∀ t, g t = u (toIcoMod hT 0 t) := by
  let g (t : ℝ) := u (toIcoMod hT 0 t)
  have hp : Function.Periodic g T := fun t => congrArg u (toIcoMod_add_right hT 0 t)
  let G (t : ℝ) := F t (g t)
  have hG : Function.Periodic G T := fun t => by dsimp [G]; rw [hp t, hF]
  have heq : EqOn g u (Icc 0 T) := by
    intro t ht
    rcases ht.2.lt_or_eq with hl | rfl
    · exact congrArg u ((toIcoMod_eq_self hT).mpr ⟨ht.1, by simpa using hl⟩)
    · simpa [g, ← hret] using congrArg u (toIcoMod_apply_right hT (0 : ℝ))
  have hright (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt g (G t) (Icc 0 T) t := by
    dsimp only [G]
    rw [heq ht]
    exact (hd t ht).congr_of_mem heq ht
  have hz : HasDerivAt g (G 0) 0 := by
    have hshift : MapsTo (fun v : ℝ => v + T) (Icc (-T) 0) (Icc 0 T) := by
      intro v hv
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have ht : HasDerivWithinAt g (G 0) (Icc 0 T) (0 + T) := by
      rw [← hG 0, zero_add]
      exact hright _ (right_mem_Icc.mpr hT.le)
    have hl := ht.comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).add_const T).hasDerivWithinAt) hshift
    have hleft : HasDerivWithinAt g (G 0) (Icc (-T) 0) 0 := by
      have he : (fun t => g (t + T)) = g := funext hp
      simpa only [Function.comp_def, mul_one, he] using hl
    have hh := hleft.union (hright 0 (left_mem_Icc.mpr hT.le))
    rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le] at hh
    exact hh.hasDerivAt (Icc_mem_nhds (neg_lt_zero.mpr hT) hT)
  refine ⟨g, hp, fun t => ?_, fun _ => rfl⟩
  let n := toIcoDiv hT 0 t
  have hm : t - n • T = toIcoMod hT 0 t := by
    change t - toIcoDiv hT 0 t • T = toIcoMod hT 0 t
    rw [← self_sub_toIcoMod hT 0 t, sub_sub_cancel]
  have ht : t - n • T ∈ Ico 0 T := hm ▸ toIcoMod_mem_Ico' hT t
  have hder : HasDerivAt g (G (t - n • T)) (t - n • T) := by
    rcases ht.1.eq_or_lt with he | hl
    · rw [← he]
      exact hz
    · exact (hright _ (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hl ht.2)
  simpa only [hp.sub_zsmul_eq, hG.sub_zsmul_eq] using hder.comp_sub_const t (n • T)

private noncomputable def sharpA : Fin 3 → ℝ := ![0, -1 / 10000, 0]
private noncomputable def sharpB : Fin 3 → ℝ := ![1 / 160000, 0, 1]

private lemma sharp_coeff_a (t : ℝ) : trigCoeff sharpA t = -sin t / 10000 := by
  norm_num [trigCoeff, sharpA]
  ring

private lemma sharp_coeff_b (t : ℝ) : trigCoeff sharpB t = 1 / 160000 + cos t := by
  norm_num [trigCoeff, sharpB]

private lemma sharp_periodic {σ : ℝ} (hs : |σ| = 1) :
    ∃ x : ℝ → ℝ, IsPeriodicSolution sharpA sharpB x ∧ 0 < σ * x 0 := by
  obtain ⟨u, hr, hlarge, hd⟩ := shooting_return hs
  have hF (t v : ℝ) : shootingField σ (t + 2 * π) v = shootingField σ t v := by
    simp only [shootingField, shootingTerm, sin_add_two_pi]
  obtain ⟨g, hper, hder, hg⟩ := periodic_extension two_pi_pos hF hr hd
  have hgl (t : ℝ) : 3 / 2 ≤ g t :=
    hg t ▸ hlarge _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' two_pi_pos t))
  let y (t : ℝ) := σ * g t - sin t
  have hne (t : ℝ) : y t ≠ 0 := by
    simpa only [y, max_eq_left (hgl t)] using shooting_den_ne hs t (g t)
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hy (t : ℝ) : HasDerivAt y (-trigCoeff sharpB t - trigCoeff sharpA t / y t) t := by
    convert ((hder t).const_mul σ).sub (hasDerivAt_sin t) using 1
    rw [sharp_coeff_a, sharp_coeff_b]
    simp only [shootingField, shootingTerm, max_eq_left (hgl t)]
    change _ = σ * (σ / 10000 * (sin t / y t - 1 / 16)) - cos t
    have hmul (q : ℝ) : σ * (σ / 10000 * q) = q / 10000 := by
      linear_combination q / 10000 * hσ₂
    rw [hmul]
    ring
  have hyp : Function.Periodic y (2 * π) := fun t => by dsimp [y]; rw [hper, sin_add_two_pi]
  refine ⟨fun t => (y t)⁻¹, ⟨fun t => ?_, fun t => congrArg Inv.inv (hyp t)⟩, ?_⟩
  · convert (hy t).inv (hne t) using 1
    field_simp [hne t]
    ring
  · change 0 < σ * (σ * g 0 - sin 0)⁻¹
    have hσ : σ ≠ 0 := abs_pos.mp (hs ▸ zero_lt_one)
    simp only [sin_zero, sub_zero, mul_inv_rev]
    rw [mul_left_comm, mul_inv_cancel₀ hσ, mul_one]
    exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) (hgl 0))

private lemma sharp_isolated {x : ℝ → ℝ} (hx : IsPeriodicSolution sharpA sharpB x) :
    IsLimitCycle sharpA sharpB x := by
  have hA : trigCoeff sharpA ≠ 0 := by
    intro he
    have h := congrFun he (π / 2)
    norm_num [sharp_coeff_a, sin_pi_div_two] at h
  have hB (v : ℝ) : trigCoeff sharpB ≠ fun t => v * trigCoeff sharpA t := by
    intro he
    have h := congrFun he 0
    norm_num [sharp_coeff_a, sharp_coeff_b] at h
  let V := reciprocalValues (trigCoeff sharpA) (trigCoeff sharpB)
  have hfin : V.Finite := finite_of_encard_le_coe (k := 2)
    (at_most_two_nonzero_independent sharpA sharpB hA hB)
  let S := insert 0 (Inv.inv '' V)
  have hmem {z : ℝ → ℝ} (hz : IsPeriodicSolution sharpA sharpB z) : z 0 ∈ S := by
    by_cases hn : z 0 = 0
    · exact Or.inl hn
    · exact Or.inr ⟨(z 0)⁻¹, ⟨_, reciprocalSolution_of_periodic hz hn, rfl⟩, inv_inv _⟩
  have hS : S.Finite := (hfin.image Inv.inv).insert 0
  obtain ⟨δ, hδ, hball⟩ := exists_ball_inter_eq_singleton_of_mem_discrete hS.isDiscrete (hmem hx)
  refine ⟨hx, δ, hδ, fun y hy hh => ?_⟩
  have hm : y 0 ∈ ball (x 0) δ ∩ S := ⟨by simpa [mem_ball, Real.dist_eq] using hh, hmem hy⟩
  simpa only [hball, mem_singleton_iff] using hm

private lemma sharp_count : (limitCycleValues sharpA sharpB).encard = 3 := by
  obtain ⟨p, hp, hp₀⟩ := sharp_periodic (σ := 1) (by norm_num)
  obtain ⟨n, hn, hn₀⟩ := sharp_periodic (σ := -1) (by norm_num)
  have hpos : 0 < p 0 := by simpa using hp₀
  have hneg : n 0 < 0 := by simpa using hn₀
  have hzero : 0 ∈ limitCycleValues sharpA sharpB :=
    ⟨_, sharp_isolated (periodic_zero sharpA sharpB), rfl⟩
  have hp' : p 0 ∈ limitCycleValues sharpA sharpB := ⟨_, sharp_isolated hp, rfl⟩
  have hn' : n 0 ∈ limitCycleValues sharpA sharpB := ⟨_, sharp_isolated hn, rfl⟩
  have hsub : {n 0, 0, p 0} ⊆ limitCycleValues sharpA sharpB := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hn', hzero, hp'⟩
  have hc : ({n 0, 0, p 0} : Set ℝ).encard = 3 :=
    encard_eq_three.mpr ⟨_, _, _, hneg.ne, (hneg.trans hpos).ne, hpos.ne, rfl⟩
  exact le_antisymm (encard_at_most_three ..) (hc ▸ encard_mono hsub)

/--
Resolved true: Yu, Huang and Liu (Theorem 1.3) prove that the equation has at most three limit
cycles, `x = 0` included, for all real parameters, and that the bound three is attained. Source: A.
Gasull, Some open problems in low dimensional dynamical systems, SeMA J. 78 (2021),
arXiv:2012.02524, Problem 6; resolution: X. Yu, J. Huang and C. Liu, Maximum number of limit cycles
for Abel equation having coefficients with linear trigonometric functions, J. Differential Equations
410 (2024); arXiv:2309.00510, Theorem 1.3: equation (3) with arbitrary real parameters a₀, a₁, a₂,
b₀, b₁, b₂ has at most three limit cycles (including x = 0), and this upper bound is sharp,
https://doi.org/10.1016/j.jde.2024.07.030.
-/
public theorem maxThreeLimitCycles_holds : maxThreeLimitCycles :=
  ⟨encard_at_most_three, sharpA, sharpB, sharp_count⟩

end MathlibExt.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006Wanted
