/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HorizontalRadialEquation

/-!
# Horizontal sections in a ball

Let `A` be a one-form with values in the bounded endomorphisms of a real Banach
space, smooth on a ball of positive radius about zero. For endpoints near zero,
the derivative of the radial solution gives a variation equation. If the curvature
vanishes on the ball, this yields a smooth horizontal section near zero with any
prescribed initial value. Local uniqueness holds without flatness.
-/

set_option backward.isDefEq.respectTransparency false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalRadial

open Set Filter Topology Metric
open scoped unitInterval ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "extend" => IccExtend (zero_le_one : (0 : ℝ) ≤ 1)

omit [CompleteSpace E] in
private theorem defect_deriv {p q : ℝ → E} {b : ℝ → E →L[ℝ] E} (t : ℝ)
    (a c d : E →L[ℝ] E)
    (hp : HasDerivAt p (-a (p t)) t)
    (hq : HasDerivAt q (-(b t (p t) + t • d (p t)) - a (q t)) t)
    (hb : HasDerivAt b c t)
    (flat : c (p t) - d (p t) + a (b t (p t)) - b t (a (p t)) = 0) :
    HasDerivAt (fun s => q s + s • b s (p s)) (-a (q t + t • b t (p t))) t := by
  have hc : c (p t) - b t (a (p t)) = d (p t) - a (b t (p t)) := by
    rw [sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_zero] at flat
    rw [← flat]
    abel
  refine (hq.add ((hasDerivAt_id' t).smul (hb.clm_apply hp))).congr_deriv ?_
  rw [one_smul, map_neg, ← sub_eq_add_neg, hc, smul_sub, map_add, map_smul]
  abel

variable {A : V → V →L[ℝ] E →L[ℝ] E} {r : ℝ}
  (hA : ∀ z ∈ ball (0 : V) r, ContDiffAt ℝ ∞ A z)
  (flat : ∀ z ∈ ball (0 : V) r, ∀ v w : V, ∀ e : E,
    fderiv ℝ A z v w e - fderiv ℝ A z w v e + A z v (A z w e) - A z w (A z v e) = 0)

include hA flat in
private theorem defect_zero {v : V} (hv : v ∈ ball (0 : V) r)
    (hi : (system A v).IsInvertible) (w : V) (u : E) (p q : C(I, E))
    (hp : system A v p = .const I u)
    (b : C(I, E →L[ℝ] E))
    (hb : ∀ s : I, b s = A (s.val • v) w + s.val • fderiv ℝ A (s.val • v) w v)
    (hq : q 0 = 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (extend q) (-extend (act (coeff A v) q + act b p) t) t) :
    q 1 = -A v w (p 1) := by
  obtain ⟨h0, hqd⟩ := hq
  have hpd := ((system_iff p u).mp hp).2
  let B (t : ℝ) := A (t • v) w
  have hc : Continuous (fun t : I => B t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hA _ (radial_mem hv t)).continuousAt.comp (f := fun z : I => z.val • v)
      (continuous_subtype_val.smul continuous_const).continuousAt).clm_apply continuousAt_const
  let d : C(I, E) := ⟨fun t => q t + t.val • B t (p t),
    q.continuous.add (continuous_subtype_val.smul (hc.clm_apply p.continuous))⟩
  have hd : system A v d = 0 := by
    refine (system_iff (A := A) (v := v) d 0).mpr ⟨by simp [d, h0], ?_⟩
    intro t ht
    let s : I := ⟨t, ht.1.le, ht.2.le⟩
    have hs := radial_mem hv s
    have ha : HasDerivAt (fun x : ℝ => x • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    have hB : HasDerivAt B (fderiv ℝ A (t • v) v w) t := by
      have hh := (((hA _ hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun x : ℝ => x • v) t ha).clm_apply (hasDerivAt_const t w)
      simpa [B, Function.comp_def, s] using hh
    have hct : coeff A v s = A (t • v) v := coeff_apply hA hv s
    have hp' := hpd t ht
    have hq'' := hqd t ht
    have ht' : projIcc 0 1 zero_le_one t = s := projIcc_of_mem _ s.property
    change HasDerivAt _ (-coeff A v (projIcc 0 1 zero_le_one t) (extend p t)) t at hp'
    change HasDerivAt _ (-(coeff A v (projIcc 0 1 zero_le_one t) (extend q t) +
      b (projIcc 0 1 zero_le_one t) (extend p t))) t at hq''
    rw [ht', hct] at hp'
    rw [ht', hct, hb, add_apply, smul_apply,
      add_comm, neg_add, ← sub_eq_add_neg] at hq''
    have hh := defect_deriv (p := extend p) (q := extend q) t (A (t • v) v)
      (fderiv ℝ A (t • v) v w) (fderiv ℝ A (t • v) w v) hp' hq'' hB
      (flat _ hs v w (extend p t))
    change HasDerivAt _ (-coeff A v (projIcc 0 1 zero_le_one t) (extend d t)) t
    rw [ht', hct]
    have he : extend d =ᶠ[𝓝 t] fun x => extend q x + x • B x (extend p x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      simp only [IccExtend_of_mem zero_le_one _ (show x ∈ I from ⟨hx.1.le, hx.2.le⟩)]
      rfl
    rw [he.eq_of_nhds]
    exact hh.congr_of_eventuallyEq he
  have hz := DFunLike.congr_fun (hi.injective (hd.trans (map_zero _).symm)) (1 : I)
  change q 1 + (1 : I).val • B (1 : I).val (p 1) = 0 at hz
  simpa [B] using eq_neg_of_add_eq_zero_left hz

omit [CompleteSpace E] in
private theorem bootstrap {f : V → E}
    (hs : ∀ v ∈ ball (0 : V) r, ContDiffAt ℝ ∞ A v)
    (hd : ∀ v ∈ ball (0 : V) r, HasFDerivAt f (-(A v).flip (f v)) v) :
    ContDiffOn ℝ ∞ f (ball 0 r) := by
  have hdiff : DifferentiableOn ℝ f (ball 0 r) :=
    fun v hv => (hd v hv).differentiableAt.differentiableWithinAt
  have h : ContDiffOn ℝ ∞ A (ball 0 r) := fun v hv => (hs v hv).contDiffWithinAt
  rw [contDiffOn_infty] at h ⊢
  intro n
  induction n with
  | zero => simpa using hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨hdiff, by simp, ?_⟩
    have hf := (LinearIsometryEquiv.contDiff (F := E →L[ℝ] V →L[ℝ] E)
      (ContinuousLinearMap.flipₗᵢ ℝ V E E)).comp_contDiffOn (h n)
    exact (hf.clm_apply ih).neg.congr fun v hv => (hd v hv).fderiv

include hA flat in
/-- If a one-form with values in the bounded endomorphisms of a real Banach
space is smooth and has zero curvature on a ball of positive radius about
zero, every initial vector extends to a smooth horizontal section near zero. -/
theorem exists_horizontal (hr : 0 < r) (u : E) :
    ∃ f : V → E, f 0 = u ∧ ∀ᶠ v in 𝓝 (0 : V), ContDiffAt ℝ ∞ f v ∧
      ∀ w : V, fderiv ℝ f v w = -A v w (f v) := by
  let f (v : V) := solution A u v 1
  have h := solution_variation hA hr u
  have hd : ∀ᶠ v in 𝓝 (0 : V), HasFDerivAt f (-(A v).flip (f v)) v := by
    filter_upwards [h, system_invertible hA hr, ball_mem_nhds (0 : V) hr] with v hv hi hv'
    have he := (ContinuousMap.evalCLM ℝ (1 : I) (M := E)).hasFDerivAt.comp
      (f := solution A u) v hv.2.1.hasFDerivAt
    convert! he using 1
    ext w
    obtain ⟨b, hb, hq⟩ := hv.2.2 w
    exact (defect_zero hA flat hv' hi w u _ _ hv.1 b hb hq).symm
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (ball_mem_nhds (0 : V) hr : ∀ᶠ v in 𝓝 (0 : V), v ∈ ball 0 r))
  have hs := bootstrap (A := A) (r := δ) (f := f)
    (fun v hv => hA v (hδ' hv).2) (fun v hv => (hδ' hv).1)
  refine ⟨f, ?_, ?_⟩
  · have he := h.self_of_nhds.1
    rw [system_zero] at he
    exact DFunLike.congr_fun he (1 : I)
  · filter_upwards [ball_mem_nhds (0 : V) hδ, hd] with v hv h'
    exact ⟨hs.contDiffAt (isOpen_ball.mem_nhds hv), fun w => DFunLike.congr_fun h'.fderiv w⟩

include hA in
private theorem solution_eq (hr : 0 < r) {f : V → E}
    (hf : ∀ᶠ v in 𝓝 (0 : V), DifferentiableAt ℝ f v ∧
      ∀ w : V, fderiv ℝ f v w = -A v w (f v)) :
    ∀ᶠ v in 𝓝 (0 : V), f v = solution A (f 0) v 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hf
  filter_upwards [ball_mem_nhds (0 : V) hδ, ball_mem_nhds (0 : V) hr, system_invertible hA hr]
    with v hv hv' hi
  let p : C(I, E) := ⟨fun t => f (t.val • v), by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (h (radial_mem hv t)).1.continuousAt.comp (f := fun z : I => z.val • v)
      (continuous_subtype_val.smul continuous_const).continuousAt⟩
  have hp : system A v p = .const I (f 0) := by
    refine (system_iff (A := A) (v := v) p (f 0)).mpr ⟨by simp [p], ?_⟩
    intro t ht
    let s : I := ⟨t, ht.1.le, ht.2.le⟩
    have ha : HasDerivAt (fun x : ℝ => x • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    obtain ⟨hd, he⟩ := h (radial_mem hv s)
    have hh := hd.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x • v) t ha
    rw [he v] at hh
    change HasDerivAt _ (-extend (act (coeff A v) p) s) t
    rw [IccExtend_val]
    change HasDerivAt _ (-coeff A v s (p s)) t
    rw [coeff_apply hA hv']
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    simp only [IccExtend_of_mem zero_le_one _ (show x ∈ I from ⟨hx.1.le, hx.2.le⟩)]
    rfl
  have he : p = solution A (f 0) v := hi.injective (hp.trans (hi.self_apply_inverse _).symm)
  simpa [p] using DFunLike.congr_fun he (1 : I)

include hA in
/-- Let a one-form with values in the bounded endomorphisms of a real Banach
space be smooth on a ball of positive radius about zero. Two differentiable
local horizontal sections agreeing at zero agree near zero, even without flatness. -/
theorem horizontal_unique (hr : 0 < r) {f g : V → E}
    (hf : ∀ᶠ v in 𝓝 (0 : V), DifferentiableAt ℝ f v ∧
      ∀ w : V, fderiv ℝ f v w = -A v w (f v))
    (hg : ∀ᶠ v in 𝓝 (0 : V), DifferentiableAt ℝ g v ∧
      ∀ w : V, fderiv ℝ g v w = -A v w (g v))
    (he : f 0 = g 0) : f =ᶠ[𝓝 0] g := by
  filter_upwards [solution_eq hA hr hf, solution_eq hA hr hg] with v h h'
  rw [h, h', he]

end MathlibExt.AlgebraicGeometry.HorizontalRadial
