/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Perturbation
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The meridian as a graph

Use the increasing axial distance as the new independent variable on each wing. The sign
of the second derivative can be checked before inverting the parametrization.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

section Graph

variable {a b : ℝ} {x z : ℝ → ℝ}

private lemma inverse_interval (hab : a < b) (hx : ContinuousOn x (Icc a b))
    (hm : StrictMonoOn x (Icc a b)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (x a) (x b)) ∧ LeftInvOn g x (Icc a b) ∧
      RightInvOn g x (Icc (x a) (x b)) ∧ MapsTo g (Icc (x a) (x b)) (Icc a b) ∧
      MapsTo g (Ioo (x a) (x b)) (Ioo a b) := by
  have hmap := hm.monotoneOn.mapsTo_Icc
  have hsur : SurjOn x (Icc a b) (Icc (x a) (x b)) :=
    (hx.image_Icc_of_monotoneOn hab.le hm.monotoneOn).symm.subset
  let X := hmap.restrict x (Icc a b) (Icc (x a) (x b))
  have hm' : StrictMono X := fun _ _ h => hm (Subtype.property _) (Subtype.property _) h
  have hs' : Function.Surjective X := by
    intro u
    obtain ⟨t, ht, het⟩ := hsur u.property
    exact ⟨⟨t, ht⟩, Subtype.ext het⟩
  let E := StrictMono.orderIsoOfSurjective X hm' hs'
  have hab' := hm.monotoneOn (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  let g (u : ℝ) := (E.symm (projIcc (x a) (x b) hab' u)).val
  have hgc : Continuous g := continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
  have hl : LeftInvOn g x (Icc a b) := by
    intro t ht
    unfold g
    rw [projIcc_of_mem hab' (hmap ht)]
    exact congrArg Subtype.val (E.symm_apply_apply ⟨t, ht⟩)
  refine ⟨g, hgc.continuousOn, hl, ?_, fun u _ => (E.symm (projIcc _ _ hab' u)).property, ?_⟩
  · intro u hu
    unfold g
    rw [projIcc_of_mem hab' hu]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨u, hu⟩)
  · intro u hu
    rw [← hx.image_Ioo_of_strictMonoOn hab.le hm] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    rwa [hl (Ioo_subset_Icc_self ht)]

private lemma inverse_smooth {g : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < deriv x t) (hg : ContinuousOn g (Icc (x a) (x b)))
    (hi : RightInvOn g x (Icc (x a) (x b))) (hm : MapsTo g (Ioo (x a) (x b)) (Ioo a b)) :
    ContDiffOn ℝ ∞ g (Ioo (x a) (x b)) := by
  have hd (u : ℝ) (hu : u ∈ Ioo (x a) (x b)) : HasDerivAt g (deriv x (g u))⁻¹ u := by
    have hgu := hm hu
    have hxd := (hx.contDiffAt (Ioo_mem_nhds hgu.1 hgu.2)).differentiableAt (by simp)
    exact HasDerivAt.of_local_left_inverse (hg.continuousAt (Icc_mem_nhds hu.1 hu.2))
      hxd.hasDerivAt (hpos _ hgu).ne'
      (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun _ h => hi h)
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hg.mono Ioo_subset_Icc_self
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hx' := hx.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
    exact (((contDiffOn_infty.mp hx' n).comp ih hm).fun_inv
      fun u hu => (hpos _ (hm hu)).ne').congr fun u hu => (hd u hu).deriv

private lemma negative_curvature {f : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hf : ContDiffOn ℝ ∞ f (Ioo (x a) (x b))) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (he : ∀ t ∈ Icc a b, f (x t) = z t) (hm : MapsTo x (Ioo a b) (Ioo (x a) (x b)))
    {t : ℝ} (ht : t ∈ Ioo a b) (hp : 0 < deriv x t)
    (hneg : deriv (deriv z) t * deriv x t < deriv z t * deriv (deriv x) t) :
    deriv (deriv f) (x t) < 0 := by
  have dh {p q y : ℝ} {g : ℝ → ℝ} (h : ContDiffOn ℝ ∞ g (Ioo p q)) (hy : y ∈ Ioo p q) :
      HasDerivAt g (deriv g y) y :=
    ((h.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt (by simp)).hasDerivAt
  have h1 (v : ℝ) (hv : v ∈ Ioo a b) : deriv z v = deriv f (x v) * deriv x v := by
    have h := (dh hf (hm hv)).comp v (dh hx hv)
    exact (dh hz hv).unique (h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hv.1 hv.2) fun s hs => (he s hs).symm))
  have h2 : deriv (deriv z) t =
      deriv (deriv f) (x t) * deriv x t * deriv x t + deriv f (x t) * deriv (deriv x) t := by
    have h := ((dh (hf.deriv_of_isOpen isOpen_Ioo (by simp)) (hm ht)).comp t (dh hx ht)).mul
      (dh (hx.deriv_of_isOpen isOpen_Ioo (by simp)) ht)
    exact (h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h1 : deriv z =ᶠ[𝓝 t] _)).deriv
  rw [h2, h1 t ht] at hneg
  by_contra! h
  nlinarith [mul_nonneg h (pow_pos hp 3).le]

/-- A parametrized real curve on `[a,b]` with `a < b`, continuous on the closed interval
and smooth inside, gives a continuous graph on `[x a,x b]` smooth with negative second
derivative inside if the axial velocity is positive and the signed curvature numerator
is negative throughout `(a,b)`. -/
theorem meridian_graph (hab : a < b) (hxc : ContinuousOn x (Icc a b))
    (hzc : ContinuousOn z (Icc a b)) (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hz : ContDiffOn ℝ ∞ z (Ioo a b)) (hp : ∀ t ∈ Ioo a b, 0 < deriv x t)
    (hneg : ∀ t ∈ Ioo a b, deriv (deriv z) t * deriv x t < deriv z t * deriv (deriv x) t) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (x a) (x b)) ∧ ContDiffOn ℝ ∞ f (Ioo (x a) (x b)) ∧
      (∀ u ∈ Ioo (x a) (x b), deriv (deriv f) u < 0) ∧ ∀ t ∈ Icc a b, f (x t) = z t := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) hxc (by rwa [interior_Icc])
  obtain ⟨g, hg, hleft, hright, hclosed, hopen⟩ := inverse_interval hab hxc hm
  have hg' := inverse_smooth hx hp hg hright hopen
  have hf := hz.comp hg' hopen
  have he (t : ℝ) (ht : t ∈ Icc a b) : (z ∘ g) (x t) = z t := congrArg z (hleft ht)
  refine ⟨z ∘ g, hzc.comp hg hclosed, hf, ?_, he⟩
  intro u hu
  have ht := hopen hu
  rw [← hright (Ioo_subset_Icc_self hu)]
  exact negative_curvature hx hf hz he hm.mapsTo_Ioo ht (hp _ ht) (hneg _ ht)

end Graph

section Stability

local notation "Plane" => ℝ × ℝ × ℝ
local notation "Jet" => ℝ × ℝ × ℝ × ℝ

private def first (f : Plane → ℝ) (p : Jet) : ℝ :=
  fderiv ℝ f (p.1, p.2.1, p.2.2.1) (1, 0, p.2.2.2)

private def second (f : Plane → ℝ) (u : ℝ) (p : Jet) : ℝ :=
  fderiv ℝ (first f) (u, p.1, p.2.1, p.2.2.1) (1, 0, p.2.2.1, p.2.2.2)

private lemma smooth_first {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (first f) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  unfold first
  fun_prop

private lemma jet_formula {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {X V : ℝ → ℝ} {u : ℝ}
    (hX : ∀ᶠ t in 𝓝 u, HasDerivAt X (V t) t) (hV : DifferentiableAt ℝ V u) (e : ℝ) :
    let z (t : ℝ) := f (t, e, X t)
    deriv z u = first f (u, e, X u, V u) ∧
      deriv (deriv z) u = second f u (e, X u, V u, deriv V u) := by
  dsimp only
  have he : deriv (fun t => f (t, e, X t)) =ᶠ[𝓝 u] fun t => first f (t, e, X t, V t) := by
    filter_upwards [hX] with t ht
    exact ((hf.differentiable (by simp) (t, e, X t)).hasFDerivAt.comp_hasDerivAt t
      (f := fun s => (s, e, X s)) (f' := (1, 0, V t))
      (HasDerivAt.prodMk (hasDerivAt_id' t) (HasDerivAt.prodMk (hasDerivAt_const t e) ht))).deriv
  refine ⟨he.self_of_nhds, he.deriv_eq.trans ?_⟩
  exact (((smooth_first hf).differentiable (by simp) (u, e, X u, V u)).hasFDerivAt.comp_hasDerivAt u
    (f := fun t => (t, e, X t, V t)) (f' := (1, 0, V u, deriv V u))
    (HasDerivAt.prodMk (hasDerivAt_id' u) (HasDerivAt.prodMk (hasDerivAt_const u e)
      (HasDerivAt.prodMk hX.self_of_nhds hV.hasDerivAt)))).deriv

private lemma reference_jets {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {u : ℝ} (hu : 0 < u) (hx : (fun t => f (t, 0, 0)) =ᶠ[𝓝 u] Real.sqrt)
    (hz : (fun t => g (t, 0, 0)) =ᶠ[𝓝 u] fun t => 1 - t) :
    0 < first f (u, 0, 0, 0) ∧ second g u 0 * first f (u, 0, 0, 0) <
      first g (u, 0, 0, 0) * second f u 0 := by
  have h0 : ∀ᶠ t in 𝓝 u, HasDerivAt (fun _ => (0 : ℝ)) 0 t :=
    Eventually.of_forall fun t => hasDerivAt_const t 0
  have he (F : Plane → ℝ) (hF : ContDiff ℝ ∞ F) :
      deriv (fun t => F (t, 0, 0)) u = first F (u, 0, 0, 0) ∧
      deriv (deriv (fun t => F (t, 0, 0))) u = second F u 0 := by
    have h := jet_formula hF (X := fun _ => 0) (V := fun _ => 0) h0
      (differentiableAt_const _) 0
    rw [deriv_const] at h
    exact h
  have hder : deriv Real.sqrt =ᶠ[𝓝 u] fun t => 1 / (2 * √t) := by
    filter_upwards [lt_mem_nhds hu] with t ht using (Real.hasDerivAt_sqrt ht.ne').deriv
  have hpos := Real.sqrt_pos_of_pos hu
  have hneg : deriv (deriv Real.sqrt) u < 0 := by
    rw [hder.deriv_eq]
    have hd := (hasDerivAt_const u (1 : ℝ)).div
      ((Real.hasDerivAt_sqrt hu.ne').const_mul 2) (by positivity)
    refine hd.deriv.trans_lt ?_
    simp only [zero_mul, one_mul, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hl : deriv (fun t : ℝ => 1 - t) = fun _ => -1 := by
    funext t
    exact ((hasDerivAt_id' t).const_sub 1).deriv
  rw [← (he f hf).1, ← (he f hf).2, ← (he g hg).1, ← (he g hg).2,
    hx.deriv_eq, hx.deriv.deriv_eq, hz.deriv_eq, hz.deriv.deriv_eq, hl, deriv_const,
    hder.self_of_nhds, zero_mul, neg_one_mul]
  exact ⟨by positivity, neg_pos.mpr hneg⟩

private lemma curvature_tube {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hx : ∀ u ∈ Icc (1 / 10 : ℝ) 1, (fun t => f (t, 0, 0)) =ᶠ[𝓝 u] Real.sqrt)
    (hz : ∀ u ∈ Icc (1 / 10 : ℝ) 1, (fun t => g (t, 0, 0)) =ᶠ[𝓝 u] fun t => 1 - t) :
    ∀ᶠ p : Jet in 𝓝 0, ∀ u ∈ Icc (1 / 10 : ℝ) 1,
      0 < first f (u, p.1, p.2.1, p.2.2.1) ∧
        second g u p * first f (u, p.1, p.2.1, p.2.2.1) <
          first g (u, p.1, p.2.1, p.2.2.1) * second f u p := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  have hp := reference_jets hf hg ((by norm_num : (0 : ℝ) < 1 / 10).trans_le hu.1)
    (hx u hu) (hz u hu)
  have h1 (F : Plane → ℝ) (hF : ContDiff ℝ ∞ F) : Continuous
      (fun z : Jet × ℝ => first F (z.2, z.1.1, z.1.2.1, z.1.2.2.1)) :=
    (smooth_first hF).continuous.comp (by fun_prop : Continuous (fun z : Jet × ℝ =>
      (z.2, z.1.1, z.1.2.1, z.1.2.2.1)))
  have h2 (F : Plane → ℝ) (hF : ContDiff ℝ ∞ F) :
      Continuous (fun z : Jet × ℝ => second F z.2 z.1) := by
    have h := (smooth_first hF).continuous_fderiv (by simp)
    unfold second
    fun_prop
  exact ((h1 f hf).continuousAt.eventually (lt_mem_nhds hp.1)).and
    ((isOpen_lt ((h2 g hg).mul (h1 f hf)) ((h1 g hg).mul (h2 f hf))).eventually_mem hp.2)

/-- The signed wing formula for squared height at parameter `u` and axial distance `x`,
with side coefficient `σ` and amplitude `e`. -/
def Offset.height (h : Offset) (σ e u x : ℝ) : ℝ :=
  x ^ 2 * (1 / u - 1) + 2 * σ * x * e * h.linear u + e ^ 2 * h.square u

/-- For any fixed `σ` there is a uniform positive bound on the absolute values of the
amplitude and the displacement and its first two derivatives on `(1/10,1)`. Whenever
these bounds hold, with `X' = V` and `V` differentiable there, the axial velocity is
positive and the signed curvature numerator is negative there. -/
theorem Offset.curvature (h : Offset) (σ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (e : ℝ) (X V : ℝ → ℝ),
      (∀ u ∈ Ioo (1 / 10 : ℝ) 1, HasDerivAt X (V u) u ∧ DifferentiableAt ℝ V u ∧
        ‖(e, X u, V u, deriv V u)‖ ≤ d) →
      let x (u : ℝ) := √u + X u
      let z (u : ℝ) := h.height σ e u (x u)
      ∀ t ∈ Ioo (1 / 10 : ℝ) 1, 0 < deriv x t ∧
        deriv (deriv z) t * deriv x t < deriv z t * deriv (deriv x) t := by
  obtain ⟨c, hc, hp, hi⟩ := smooth_pos_extension (by norm_num : (0 : ℝ) < 1 / 20)
  let f (p : Plane) := √(c p.1) + p.2.2
  let g (p : Plane) := h.height σ p.2.1 (c p.1) (f p)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop (disch := intro x; exact (hp _).ne')
  have hg : ContDiff ℝ ∞ g := by
    have hl := h.smooth_linear
    have hs := h.smooth_square
    unfold g Offset.height
    fun_prop (disch := intro x; exact (hp _).ne')
  have hfx (u : ℝ) (hu : u ∈ Icc (1 / 10 : ℝ) 1) :
      (fun t => f (t, 0, 0)) =ᶠ[𝓝 u] Real.sqrt := by
    filter_upwards [lt_mem_nhds (show 1 / 20 < u by linarith [hu.1])] with t ht
    simp [f, hi t ht.le]
  have hgz (u : ℝ) (hu : u ∈ Icc (1 / 10 : ℝ) 1) :
      (fun t => g (t, 0, 0)) =ᶠ[𝓝 u] fun t => 1 - t := by
    filter_upwards [lt_mem_nhds (show 1 / 20 < u by linarith [hu.1])] with t ht
    have ht0 : 0 < t := by linarith
    simp [g, Offset.height, f, hi t ht.le, Real.sq_sqrt ht0.le]
    field_simp
  obtain ⟨d, hd, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (curvature_tube hf hg hfx hgz)
  refine ⟨d, hd, ?_⟩
  intro e X V hXV x z t ht
  obtain ⟨_, hV, hsmall⟩ := hXV t ht
  have hn := Ioo_mem_nhds ht.1 ht.2
  have hX : ∀ᶠ u in 𝓝 t, HasDerivAt X (V u) u :=
    Filter.eventually_of_mem hn fun u hu => (hXV u hu).1
  have hxe : x =ᶠ[𝓝 t] fun u => f (u, e, X u) := by
    filter_upwards [hn] with u hu
    simp only [x, f, hi _ (by linarith [hu.1] : 1 / 20 ≤ u)]
  have hze : z =ᶠ[𝓝 t] fun u => g (u, e, X u) := by
    filter_upwards [hn, hxe] with u hu hux
    simp only [z, g, hux, hi _ (by linarith [hu.1] : 1 / 20 ≤ u)]
  obtain ⟨h1, h2⟩ := jet_formula hf hX hV e
  obtain ⟨h3, h4⟩ := jet_formula hg hX hV e
  rw [hxe.deriv_eq, hxe.deriv.deriv_eq, hze.deriv_eq, hze.deriv.deriv_eq, h1, h2, h3, h4]
  exact hb (show (e, X t, V t, deriv V t) ∈ Metric.closedBall (0 : Jet) d by
    rwa [Metric.mem_closedBall, dist_zero_right]) t (Ioo_subset_Icc_self ht)

end Stability

local notation "u₀" => (1 / 10 : ℝ)
local notation "r₀" => (√(1 / 10 : ℝ))

/-- Endpoint distance obtained by adding the displacement `X` to the spherical distance. -/
def distanceAt (X : ℝ → ℝ) (t : ℝ) : ℝ := √t + X t

/-- Rate of change of the endpoint distance corresponding to a velocity change `V`. -/
def speedAt (V : ℝ → ℝ) (t : ℝ) : ℝ := 1 / (2 * √t) + V t

/-- A meridian wing on side `σ` at amplitude `e`, with an increasing distance parameter
and smooth, negatively curved squared profile `f`. Its initial part is spherical. -/
structure Wing (σ e : ℝ) (X V f : ℝ → ℝ) : Prop where
  continuous : Continuous (distanceAt X)
  speed : ContinuousOn (speedAt V) (Icc u₀ 1)
  derivative : ∀ t ∈ Ioo u₀ 1, HasDerivAt (distanceAt X) (speedAt V t) t
  positive : ∀ t ∈ Ioo u₀ 1, 0 < speedAt V t
  increasing : StrictMonoOn (distanceAt X) (Icc u₀ 1)
  start : distanceAt X u₀ = r₀
  initial : ∃ q > r₀, ∀ x ∈ Icc r₀ q, f x = 1 - x ^ 2
  graph : ∀ t ∈ Icc u₀ 1, f (distanceAt X t) = bumpOffset.height σ e t (distanceAt X t)
  continuousOn : ContinuousOn f (Icc r₀ (distanceAt X 1))
  smooth : ContDiffOn ℝ ∞ f (Ioo r₀ (distanceAt X 1))
  curvature : ∀ x ∈ Ioo r₀ (distanceAt X 1), deriv (deriv f) x < 0

private lemma wing_of_small (σ : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ (e : ℝ) (X V : ℝ → ℝ),
    Continuous X → Continuous V → ContDiffOn ℝ ∞ V (Ioo u₀ 1) →
    (∃ t > u₀, ∀ u ∈ Icc u₀ t, X u = 0) →
    (∀ u ∈ Ioo u₀ 1, HasDerivAt X (V u) u ∧ ‖(e, X u, V u, deriv V u)‖ ≤ d) →
    ∃ f, Wing σ e X V f := by
  obtain ⟨d, hd, hcurv⟩ := bumpOffset.curvature σ
  refine ⟨d, hd, ?_⟩
  intro e X V hX hV hVs hinit hder
  have hcur := hcurv e X V (fun u hu => ⟨(hder u hu).1,
    (hVs.contDiffAt (Ioo_mem_nhds hu.1 hu.2)).differentiableAt (by simp), (hder u hu).2⟩)
  have hX' : ContDiffOn ℝ ∞ X (Ioo u₀ 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun u hu => (hder u hu).1.differentiableAt.differentiableWithinAt,
      hVs.congr (fun u hu => (hder u hu).1.deriv)⟩
  have hp {u : ℝ} (hu : u ∈ Icc u₀ 1) : 0 < u := (by norm_num : 0 < u₀).trans_le hu.1
  have hx : Continuous (distanceAt X) := Real.continuous_sqrt.add hX
  have hv : ContinuousOn (speedAt V) (Icc u₀ 1) := by
    unfold speedAt
    fun_prop (disch := intro u hu; exact (mul_pos (by norm_num : (0 : ℝ) < 2)
      (Real.sqrt_pos_of_pos (hp hu))).ne')
  have hx' : ContDiffOn ℝ ∞ (distanceAt X) (Ioo u₀ 1) :=
    (contDiffOn_id.sqrt fun _ hu => (hp (Ioo_subset_Icc_self hu)).ne').add hX'
  let z (u : ℝ) := bumpOffset.height σ e u (distanceAt X u)
  have hl := bumpOffset.smooth_linear
  have hs := bumpOffset.smooth_square
  have hz : ContinuousOn z (Icc u₀ 1) := by
    have h1 := hl.continuous
    have h2 := hs.continuous
    unfold z Offset.height
    fun_prop (disch := intro u hu; exact (hp hu).ne')
  have hz' : ContDiffOn ℝ ∞ z (Ioo u₀ 1) := by
    unfold z Offset.height
    fun_prop (disch := intro u hu; exact (hp (Ioo_subset_Icc_self hu)).ne')
  have hpos (u : ℝ) (hu : u ∈ Ioo u₀ 1) : 0 < deriv (distanceAt X) u := (hcur u hu).1
  have hm := strictMonoOn_of_deriv_pos (convex_Icc u₀ 1) hx.continuousOn
    (by rw [interior_Icc]; exact hpos)
  obtain ⟨f, hf, hf', hf'', he⟩ := meridian_graph (by norm_num : u₀ < 1) hx.continuousOn hz
    hx' hz' hpos (fun u hu => (hcur u hu).2)
  obtain ⟨t, ht, ht0⟩ := hinit
  have hstart : distanceAt X u₀ = r₀ := by rw [distanceAt, ht0 _ ⟨le_rfl, ht.le⟩, add_zero]
  rw [hstart] at hf hf' hf''
  have hdiff (u : ℝ) (hu : u ∈ Ioo u₀ 1) : HasDerivAt (distanceAt X) (speedAt V u) u :=
    (Real.hasDerivAt_sqrt (hp (Ioo_subset_Icc_self hu)).ne').add (hder u hu).1
  refine ⟨f, hx, hv, hdiff, ?_, hm, hstart, ?_, he, hf, hf', hf''⟩
  · intro u hu
    rw [← (hdiff u hu).deriv]
    exact hpos u hu
  · let s := min t (1 / 5 : ℝ)
    have h0 : u₀ < s := lt_min ht (by norm_num)
    refine ⟨√s, Real.sqrt_lt_sqrt (by norm_num) h0, ?_⟩
    intro x hx
    have hx0 := (Real.sqrt_nonneg _).trans hx.1
    have hxu : x ^ 2 ≤ s := by
      nlinarith [hx.2, Real.sq_sqrt ((by norm_num : 0 ≤ u₀).trans h0.le)]
    have hxl := (Real.sqrt_le_iff.mp hx.1).2
    have hxb := hxu.trans (min_le_right _ _)
    have hxv : x ^ 2 ∈ Icc u₀ 1 := ⟨hxl, by linarith⟩
    have hxe : distanceAt X (x ^ 2) = x := by
      rw [distanceAt, ht0 _ ⟨hxl, hxu.trans (min_le_left _ _)⟩, add_zero, Real.sqrt_sq hx0]
    have hx2 := he _ hxv
    unfold z Offset.height at hx2
    obtain ⟨hl, hs, _⟩ := bumpOffset.zero _ hxb
    rw [hxe, hl, hs] at hx2
    rw [hx2]
    have hne := (hp hxv).ne'
    have hxx : x ≠ 0 := by intro hh; simp [hh] at hne
    field_simp
    ring

/-- A pair of wings for a strictly positive amplitude. Their two moment differences equal
the correction on the spherical core for every cut parameter in `[1/10,1]`, and the
squared-height difference factors are positive on the whole parameter square. -/
structure Meridian (n : ℕ) where
  /-- Amplitude of the offset of the cutting lines. -/
  e : ℝ
  positive : 0 < e
  /-- Changes in the two endpoint distances, positive side first. -/
  X : ℝ → ℝ × ℝ
  /-- Changes in the two endpoint velocities, positive side first. -/
  V : ℝ → ℝ × ℝ
  /-- Squared radius at positive axial distances on the right wing. -/
  right : ℝ → ℝ
  /-- Squared radius at positive axial distances on the left wing. -/
  left : ℝ → ℝ
  pos : Wing 1 e (fun t => (X t).1) (fun t => (V t).1) right
  neg : Wing (-1) e (fun t => (X t).2) (fun t => (V t).2) left
  factors : ∀ u ∈ Icc u₀ 1, ∀ v ∈ Icc u₀ 1,
    u₀ < bumpOffset.factor id u v e (√v + (X v).1) ∧
    u₀ < bumpOffset.factor id u v e (-(√v + (X v).2))
  moments : ∀ u ∈ Icc u₀ 1,
    (∫ v in u₀..u, √(u - v) ^ n • bumpOffset.changeKernel n id (u, v, e, X v, V v)) =
      bumpOffset.core n id (u, e)

/-- For every natural power of the section radius there is a pair of meridian wings
with positive amplitude satisfying the two moment equations. -/
theorem exists_meridian (n : ℕ) : Nonempty (Meridian n) := by
  obtain ⟨p, hp, hpos⟩ := wing_of_small 1
  obtain ⟨q, hq, hneg⟩ := wing_of_small (-1)
  obtain ⟨d, hd, htube⟩ := Metric.nhds_basis_closedBall.mem_iff.mp bumpOffset.wing_tube
  let r := min d (min p q)
  have hr : 0 < r := lt_min hd (lt_min hp hq)
  have hsmall := (bumpOffset.exists_wings n hr).and
    (show ∀ᶠ e in 𝓝 (0 : ℝ), ‖e‖ ≤ r by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with e he
      simpa [Metric.mem_closedBall] using he)
  obtain ⟨e, ⟨⟨X, V, hX, hV, hctl, he⟩, her⟩, he0⟩ :=
    ((hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hD (u : ℝ) (hu : u ∈ Ioo u₀ 1) : HasDerivAt X (V u) u := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable u₀ u)
      (hV.stronglyMeasurableAtFilter _ _) hV.continuousAt
    exact hi.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2)
      fun v hv => (he v hv).2.2.1)
  have hD' (u : ℝ) (hu : u ∈ Ioo u₀ 1) :=
    ((hctl.smooth.contDiffAt (Ioo_mem_nhds hu.1 hu.2)).differentiableAt (by simp)).hasDerivAt
  have hfstd {Y : ℝ → ℝ × ℝ} {y : ℝ × ℝ} {u : ℝ} (h : HasDerivAt Y y u) :
      HasDerivAt (fun t => (Y t).1) y.1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h
  have hsndd {Y : ℝ → ℝ × ℝ} {y : ℝ × ℝ} {u : ℝ} (h : HasDerivAt Y y u) :
      HasDerivAt (fun t => (Y t).2) y.2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h
  obtain ⟨t, ht, hinit⟩ := hctl.initial
  obtain ⟨f, hf⟩ := hpos e (fun t => (X t).1) (fun t => (V t).1) hX.fst hV.fst hctl.smooth.fst
    ⟨t, ht, fun u hu => by rw [(hinit u hu).1]; rfl⟩ (by
      intro u hu
      obtain ⟨hx, hv, _⟩ := he u (Ioo_subset_Icc_self hu)
      refine ⟨hfstd (hD u hu), ?_⟩
      rw [(hfstd (hD' u hu)).deriv, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
      exact (max_le her (max_le ((norm_fst_le _).trans hx) (max_le ((norm_fst_le _).trans hv)
        ((norm_fst_le _).trans (hctl.bound u hu))))).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨g, hg⟩ := hneg e (fun t => (X t).2) (fun t => (V t).2) hX.snd hV.snd hctl.smooth.snd
    ⟨t, ht, fun u hu => by rw [(hinit u hu).1]; rfl⟩ (by
      intro u hu
      obtain ⟨hx, hv, _⟩ := he u (Ioo_subset_Icc_self hu)
      refine ⟨hsndd (hD u hu), ?_⟩
      rw [(hsndd (hD' u hu)).deriv, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
      exact (max_le her (max_le ((norm_snd_le _).trans hx) (max_le ((norm_snd_le _).trans hv)
        ((norm_snd_le _).trans (hctl.bound u hu))))).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨e, he0, X, V, f, g, hf, hg, ?_, fun u hu => (he u hu).2.2.2⟩⟩
  intro u hu v hv
  have hm : (e, X v) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) d := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact (max_le her (he v hv).1).trans (min_le_left _ _)
  exact htube hm (u, v) ⟨hu, hv⟩

namespace Wing

variable {σ e : ℝ} {X V f : ℝ → ℝ}

/-- A wing extends strictly beyond the edge of the spherical core. -/
theorem beyond (w : Wing σ e X V f) : r₀ < distanceAt X 1 := by
  rw [← w.start]
  exact w.increasing (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num)

/-- The squared radius at the tip of a wing vanishes. -/
theorem tip (w : Wing σ e X V f) : f (distanceAt X 1) = 0 := by
  rw [w.graph 1 (by norm_num)]
  have hh := (bump_zero_near (u := 1) (Or.inr (by norm_num))).self_of_nhds
  simp [Offset.height, bumpOffset, hh]

/-- The squared radius at the junction agrees with the sphere. -/
theorem junction (w : Wing σ e X V f) : f r₀ = 1 - r₀ ^ 2 := by
  obtain ⟨q, hq, h⟩ := w.initial
  exact h _ ⟨le_rfl, hq.le⟩

end Wing

namespace Meridian

variable {n : ℕ} (m : Meridian n)

/-- Distance from the origin to the left tip. -/
def L : ℝ := distanceAt (fun t => (m.X t).2) 1

/-- Distance from the origin to the right tip. -/
def R : ℝ := distanceAt (fun t => (m.X t).1) 1

/-- The closed interval of axial coordinates. -/
def axis : Set ℝ := Icc (-m.L) m.R

/-- The squared profile, using the spherical core and the two wing graphs. -/
def F (x : ℝ) : ℝ := if r₀ < x then m.right x else if x < -r₀ then m.left (-x) else 1 - x ^ 2

/-- The left half-length is positive. -/
theorem L_pos : 0 < m.L := (Real.sqrt_nonneg _).trans_lt m.neg.beyond

/-- The right half-length is positive. -/
theorem R_pos : 0 < m.R := (Real.sqrt_nonneg _).trans_lt m.pos.beyond

/-- The left tip precedes the right tip. -/
theorem ordered : -m.L < m.R := (neg_neg_of_pos m.L_pos).trans m.R_pos

/-- On the core the squared profile is that of the unit sphere. -/
theorem on_core {x : ℝ} (hx : x ∈ Icc (-r₀) r₀) : m.F x = 1 - x ^ 2 := by
  simp only [F, ite_eq_right (not_lt.mpr hx.2), ite_eq_right (not_lt.mpr hx.1)]

/-- At and beyond the right junction the profile uses the right graph. -/
theorem on_right {x : ℝ} (hx : r₀ ≤ x) : m.F x = m.right x := by
  rcases hx.eq_or_lt with rfl|h
  · exact (m.on_core ⟨neg_le_self (Real.sqrt_nonneg _), le_rfl⟩).trans m.pos.junction.symm
  · exact ite_eq_left h

/-- At and beyond the left junction the profile uses the reflected left graph. -/
theorem on_left {x : ℝ} (hx : x ≤ -r₀) : m.F x = m.left (-x) := by
  rcases hx.eq_or_lt with rfl|h
  · rw [m.on_core ⟨le_rfl, neg_le_self (Real.sqrt_nonneg _)⟩, neg_neg, neg_sq, m.neg.junction]
  · rw [F, ite_eq_right (not_lt.mpr (h.le.trans (neg_le_self (Real.sqrt_nonneg _)))), ite_eq_left h]

/-- Both endpoint values of the squared profile are zero. -/
theorem tips : m.F (-m.L) = 0 ∧ m.F m.R = 0 := by
  rw [m.on_left (x := -m.L) (neg_le_neg m.neg.beyond.le), neg_neg,
    m.on_right (x := m.R) m.pos.beyond.le]
  exact ⟨m.neg.tip, m.pos.tip⟩

/-- The glued squared profile is continuous including the two tips. -/
theorem continuousOn : ContinuousOn m.F m.axis := by
  have hl : ContinuousOn m.F (Icc (-m.L) (-r₀)) := by
    apply (m.neg.continuousOn.comp (continuous_neg.continuousOn)
      (show MapsTo (fun x : ℝ => -x) (Icc (-m.L) (-r₀)) (Icc r₀ m.L) from
        fun _ hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).congr
    exact fun _ hx => m.on_left hx.2
  have hc : ContinuousOn m.F (Icc (-r₀) r₀) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x ^ 2) (Icc (-r₀) r₀)).congr
      fun _ hx => m.on_core hx
  have hr : ContinuousOn m.F (Icc r₀ m.R) := m.pos.continuousOn.congr fun _ hx => m.on_right hx.1
  have h := (hl.union_of_isClosed hc isClosed_Icc isClosed_Icc).union_of_isClosed hr
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have h₁ : -m.L ≤ -r₀ := neg_le_neg m.neg.beyond.le
  have h₂ := neg_le_self (Real.sqrt_nonneg u₀)
  have h₃ : r₀ ≤ m.R := m.pos.beyond.le
  rw [Icc_union_Icc_eq_Icc h₁ h₂, Icc_union_Icc_eq_Icc (h₁.trans h₂) h₃] at h
  exact h

private lemma local_core {x : ℝ} (hx : x ∈ Icc (-r₀) r₀) :
    m.F =ᶠ[𝓝 x] fun y => 1 - y ^ 2 := by
  obtain ⟨p, hp, hpr⟩ := m.pos.initial
  obtain ⟨q, hq, hql⟩ := m.neg.initial
  filter_upwards [Ioo_mem_nhds ((neg_lt_neg hq).trans_le hx.1) (hx.2.trans_lt hp)] with y hy
  by_cases hr : r₀ ≤ y
  · exact (m.on_right hr).trans (hpr _ ⟨hr, hy.2.le⟩)
  by_cases hl : y ≤ -r₀
  · rw [m.on_left hl, hql (-y) ⟨by linarith, by linarith [hy.1]⟩, neg_sq]
  exact m.on_core ⟨le_of_not_ge hl, le_of_not_ge hr⟩

private lemma interior_properties {x : ℝ} (hx : x ∈ Ioo (-m.L) m.R) :
    ContDiffAt ℝ ∞ m.F x ∧ deriv (deriv m.F) x < 0 := by
  by_cases hr : r₀ < x
  · have he : m.F =ᶠ[𝓝 x] m.right :=
      Filter.eventually_of_mem (lt_mem_nhds hr) fun _ h => m.on_right h.le
    exact ⟨(m.pos.smooth.contDiffAt (Ioo_mem_nhds hr hx.2)).congr_of_eventuallyEq he,
      he.deriv.deriv_eq.trans_lt (m.pos.curvature x ⟨hr, hx.2⟩)⟩
  by_cases hl : x < -r₀
  · have ht : -x ∈ Ioo r₀ m.L := ⟨by linarith, by linarith [hx.1]⟩
    have he : m.F =ᶠ[𝓝 x] fun y => m.left (-y) :=
      Filter.eventually_of_mem (gt_mem_nhds hl) fun _ h => m.on_left h.le
    have hc := m.neg.smooth.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
    refine ⟨(hc.comp x (contDiffAt_id.neg)).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv.deriv_eq, show deriv (fun y : ℝ => m.left (-y)) =
      fun y => -deriv m.left (-y) from funext (deriv_comp_neg m.left), deriv.fun_neg,
      deriv_comp_neg, neg_neg]
    exact m.neg.curvature _ ht
  have he := m.local_core ⟨le_of_not_gt hl, le_of_not_gt hr⟩
  refine ⟨(by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ => 1 - y ^ 2) x).congr_of_eventuallyEq he, ?_⟩
  have h1 : deriv (fun y : ℝ => 1 - y ^ 2) = fun y => -(2 * y) := by
    funext y
    simp
  rw [he.deriv.deriv_eq, h1]
  simp

/-- The squared profile is smooth between the tips, including the two junctions. -/
theorem smooth : ContDiffOn ℝ ∞ m.F (Ioo (-m.L) m.R) :=
  isOpen_Ioo.contDiffOn_iff.mpr fun _ hx => (m.interior_properties hx).1

/-- The squared profile is strictly concave on the entire axial interval. -/
theorem strictly_concave : StrictConcaveOn ℝ m.axis m.F := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) m.continuousOn
  rw [interior_Icc]
  exact fun _ hx => (m.interior_properties hx).2

/-- The squared profile is positive everywhere between the two tips. -/
theorem positive_inside {x : ℝ} (hx : x ∈ Ioo (-m.L) m.R) : 0 < m.F x := by
  have h := m.strictly_concave.lt_on_openSegment (left_mem_Icc.mpr m.ordered.le)
    (right_mem_Icc.mpr m.ordered.le) m.ordered.ne (by rwa [openSegment_eq_Ioo m.ordered] :
      x ∈ openSegment ℝ (-m.L) m.R)
  rwa [m.tips.1, m.tips.2, min_self] at h

/-- The squared profile is nonnegative on the closed axial interval. -/
theorem nonneg {x : ℝ} (hx : x ∈ m.axis) : 0 ≤ m.F x := by
  rcases hx.1.eq_or_lt with he|hl
  · rw [← he, m.tips.1]
  rcases hx.2.eq_or_lt with he|hr
  · rw [he, m.tips.2]
  exact (m.positive_inside ⟨hl, hr⟩).le

end Meridian

end MathlibExt.Geometry.UlamWanted.Ulam
