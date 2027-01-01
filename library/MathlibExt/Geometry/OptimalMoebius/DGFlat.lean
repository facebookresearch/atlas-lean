/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.DGBasic

/-!
# Paper Moebius bands: flat regions and the non-flat set

For $f$ smooth on the strip with isometric derivative:

* `affine_of_flat`: on an open convex region of the interior free of non-flat points, $f$ is
  affine, also on the closure of the region;
* `nonflatSet_eq_inter`: the non-flat set is relatively open in the strip;
* `period_mem_nonflatSet_iff`: the non-flat set of a Moebius band is invariant under the glide
  reflection;
* `nonflatSet_nonempty`: a Moebius band has non-flat points.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Topology Set
open MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {f : ℝ² → ℝ³}

/-! ### Flat regions -/

/-- **Flat regions are affine.** Let $f$ be smooth on the unit strip. If $V$ is an open convex
subset of the interior of the strip containing no non-flat point, then $f$ agrees with an affine map
on the closure of $V$. -/
theorem affine_of_flat (hs : ContDiffOn ℝ ∞ f unitStrip) {V : Set ℝ²} (hVo : IsOpen V)
    (hVc : Convex ℝ V) (hVs : V ⊆ interior unitStrip) (hVU : V ∩ nonflatSet f = ∅) :
    ∃ (L : ℝ² →L[ℝ] ℝ³) (c : ℝ³), ∀ x ∈ closure V, f x = L x + c := by
  rw [interior_unitStrip] at hVs
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun x hx => by simp at hx⟩
  have hflat : ∀ q ∈ V, fderiv ℝ (fderiv ℝ f) q = 0 := by
    intro q hq
    rw [← stripHess_eq (hVs hq)]
    by_contra h
    exact (Set.eq_empty_iff_forall_notMem.1 hVU) q ⟨hq, openStrip_subset_unitStrip (hVs hq), h⟩
  have hdiff1 : DifferentiableOn ℝ (fderiv ℝ f) V := fun q hq =>
    (hasFDerivAt_fderiv_fderiv hs (hVs hq)).differentiableAt.differentiableWithinAt
  have hconst1 : ∀ q ∈ V, fderiv ℝ f q = fderiv ℝ f x₀ := fun q hq =>
    hVo.is_const_of_fderiv_eq_zero hVc.isPreconnected hdiff1 hflat hq hx₀
  set L := fderiv ℝ f x₀
  have hderiv : ∀ q ∈ V, HasFDerivAt (fun y => f y - L y) (0 : ℝ² →L[ℝ] ℝ³) q := by
    intro q hq
    have := (hasFDerivAt_fderiv hs (hVs hq)).sub L.hasFDerivAt
    rwa [hconst1 q hq, sub_self] at this
  have hdiff2 : DifferentiableOn ℝ (fun y => f y - L y) V := fun q hq =>
    (hderiv q hq).differentiableAt.differentiableWithinAt
  have hconst2 : ∀ q ∈ V, f q - L q = f x₀ - L x₀ := fun q hq =>
    hVo.is_const_of_fderiv_eq_zero hVc.isPreconnected hdiff2
      (fun y hy => (hderiv y hy).fderiv) hq hx₀
  refine ⟨L, f x₀ - L x₀, fun x hx => ?_⟩
  have hcl : closure V ⊆ unitStrip :=
    closure_minimal (hVs.trans openStrip_subset_unitStrip) isClosed_unitStrip
  refine EqOn.of_subset_closure (g := fun y => L y + (f x₀ - L x₀)) (fun q hq => ?_)
    (hs.continuousOn.mono hcl) (L.continuous.add continuous_const).continuousOn subset_closure
    le_rfl hx
  have := hconst2 q hq
  simp only at this ⊢
  rw [← this]
  abel

/-- **Flat regions are affine**, chord form. Let $f$ be smooth on the unit strip. If $V$ is an open
convex subset of the interior of the strip containing no non-flat point, then $f$ maps every segment
with endpoints in the closure of $V$ affinely. -/
theorem lineMap_of_flat (hs : ContDiffOn ℝ ∞ f unitStrip) {V : Set ℝ²} (hVo : IsOpen V)
    (hVc : Convex ℝ V) (hVs : V ⊆ interior unitStrip) (hVU : V ∩ nonflatSet f = ∅)
    {p q : ℝ²} (hp : p ∈ closure V) (hq : q ∈ closure V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (AffineMap.lineMap p q t) = AffineMap.lineMap (f p) (f q) t := by
  obtain ⟨L, c, hL⟩ := affine_of_flat hs hVo hVc hVs hVU
  have hmem : AffineMap.lineMap p q t ∈ closure V :=
    hVc.closure.segment_subset hp hq (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  rw [hL _ hmem, hL _ hp, hL _ hq]
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul]
  rw [show (1 - t) • (L p + c) + t • (L q + c) = (1 - t) • L p + t • L q + ((1 - t) + t) • c by
    rw [add_smul, smul_add, smul_add]; abel]
  simp

/-! ### The non-flat set is relatively open -/

set_option synthInstance.maxHeartbeats 400000 in
-- Finding the `T2Space` instance on iterated continuous linear maps needs a longer search.
/-- Let $f$ be smooth on the unit strip. Then its non-flat set is the trace on the strip of an open
set. -/
theorem nonflatSet_eq_inter (hs : ContDiffOn ℝ ∞ f unitStrip) :
    ∃ W : Set ℝ², IsOpen W ∧ nonflatSet f = W ∩ unitStrip := by
  have : T2Space (ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ³) := inferInstance
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 (continuousOn_stripHess hs) {0}ᶜ
    isOpen_compl_singleton
  refine ⟨W, hW, ?_⟩
  rw [← hWeq]
  ext x
  simp only [nonflatSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
    mem_singleton_iff]
  tauto

/-- Let $f$ be smooth on the unit strip. Then every non-flat point has a neighborhood within the
strip consisting of non-flat points. -/
theorem eventually_mem_nonflatSet (hs : ContDiffOn ℝ ∞ f unitStrip) {p : ℝ²}
    (hp : p ∈ nonflatSet f) : ∀ᶠ q in 𝓝[unitStrip] p, q ∈ nonflatSet f := by
  obtain ⟨W, hW, hWeq⟩ := nonflatSet_eq_inter hs
  rw [hWeq] at hp ⊢
  filter_upwards [inter_mem_nhdsWithin unitStrip (hW.mem_nhds hp.1), self_mem_nhdsWithin]
    with q hq hq' using ⟨hq.2, hq'⟩

/-! ### Glide invariance -/

/-- The linear part $(x, y) \mapsto (-x, y)$ of the glide reflection. -/
noncomputable def glideLin : ℝ² →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 0, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero]
          ring
        · simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

lemma glideLin_apply (x : ℝ²) : glideLin x = !₂[-x 0, x 1] := rfl

lemma glideLin_glideLin (x : ℝ²) : glideLin (glideLin x) = x := by
  ext i; fin_cases i <;> simp [glideLin_apply]

lemma period_eq (a : ℝ) (x : ℝ²) : period a x = glideLin x + !₂[1, a] := by
  ext i; fin_cases i <;> simp [period, glideLin_apply, sub_eq_neg_add]

lemma hasFDerivAt_period (a : ℝ) (x : ℝ²) : HasFDerivAt (period a) glideLin x := by
  have : period a = fun y => glideLin y + !₂[1, a] := funext (period_eq a)
  rw [this]
  exact glideLin.hasFDerivAt.add_const _

lemma continuous_period (a : ℝ) : Continuous (period a) := by
  have : period a = fun y => glideLin y + !₂[1, a] := funext (period_eq a)
  rw [this]
  exact glideLin.continuous.add continuous_const

lemma period_mem_unitStrip {a : ℝ} {x : ℝ²} (hx : x ∈ unitStrip) : period a x ∈ unitStrip := by
  simp only [unitStrip, mem_ofPred_eq, mem_Icc, period] at hx ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero]
  constructor <;> linarith [hx.1, hx.2]

lemma period_mem_openStrip {a : ℝ} {x : ℝ²} (hx : x ∈ openStrip) : period a x ∈ openStrip := by
  simp only [openStrip, mem_ofPred_eq, period] at hx ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero]
  constructor <;> linarith [hx.1, hx.2]

section Glide

variable {a : ℝ} (hs : ContDiffOn ℝ ∞ f unitStrip) (hp : ∀ x ∈ unitStrip, f (period a x) = f x)
include hs hp

lemma fderiv_eq_period {x : ℝ²} (hx : x ∈ openStrip) :
    fderiv ℝ f x = (fderiv ℝ f (period a x)).comp glideLin := by
  have heq : f =ᶠ[𝓝 x] f ∘ period a := by
    filter_upwards [mem_openStrip_nhds hx] with q hq
    exact (hp q (openStrip_subset_unitStrip hq)).symm
  rw [heq.fderiv_eq]
  exact ((hasFDerivAt_fderiv hs (period_mem_openStrip hx)).comp x (hasFDerivAt_period a x)).fderiv

lemma fderiv_fderiv_period {x : ℝ²} (hx : x ∈ openStrip) (X Y : ℝ²) :
    fderiv ℝ (fderiv ℝ f) x X Y =
      fderiv ℝ (fderiv ℝ f) (period a x) (glideLin X) (glideLin Y) := by
  have heq : fderiv ℝ f =ᶠ[𝓝 x] fun q => (fderiv ℝ f (period a q)).comp glideLin := by
    filter_upwards [mem_openStrip_nhds hx] with q hq
    exact fderiv_eq_period hs hp hq
  have hc := (hasFDerivAt_fderiv_fderiv hs (period_mem_openStrip hx)).comp x
    (hasFDerivAt_period a x)
  have h := hc.clm_comp (hasFDerivAt_const glideLin x)
  rw [heq.fderiv_eq, show (fun q => (fderiv ℝ f (period a q)).comp glideLin) =
    fun y => (fderiv ℝ f ∘ period a) y ∘SL glideLin from rfl, h.fderiv]
  simp

lemma stripHess_period {x : ℝ²} (hx : x ∈ unitStrip) (X Y : ℝ²) :
    stripHess f x X Y = stripHess f (period a x) (glideLin X) (glideLin Y) := by
  refine eqOn_unitStrip_of_openStrip (continuousOn_stripHess_apply₂ hs X Y)
    ((continuousOn_stripHess_apply₂ hs (glideLin X) (glideLin Y)).comp
      (continuous_period a).continuousOn (fun q hq => period_mem_unitStrip hq)) (fun q hq => ?_) hx
  simp only [Function.comp_apply, stripHess_eq hq, stripHess_eq (period_mem_openStrip hq)]
  exact fderiv_fderiv_period hs hp hq X Y

/-- **Glide invariance.** Let $f$ be smooth on the unit strip with $f(1 - x, y + a) = f(x, y)$
there. For a point $x$ of the strip, its image $(1 - x_0, x_1 + a)$ under the glide reflection
is in the non-flat set if and only if $x$ is. -/
theorem period_mem_nonflatSet_iff {x : ℝ²} (hx : x ∈ unitStrip) :
    period a x ∈ nonflatSet f ↔ x ∈ nonflatSet f := by
  have hgx := period_mem_unitStrip (a := a) hx
  change (period a x ∈ unitStrip ∧ stripHess f (period a x) ≠ 0) ↔
    (x ∈ unitStrip ∧ stripHess f x ≠ 0)
  rw [and_iff_right hgx, and_iff_right hx, ne_eq, ne_eq, not_iff_not]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
    rw [stripHess_period hs hp hx, h]
    rfl
  · intro h
    refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
    rw [← glideLin_glideLin X, ← glideLin_glideLin Y, ← stripHess_period hs hp hx, h]
    rfl

end Glide

/-! ### Non-emptiness -/

/-- **A Moebius band is not flat.** Let $f$ be a Moebius embedding of aspect ratio $a$. Then
some point of the strip is non-flat. -/
theorem nonflatSet_nonempty {a : ℝ} (hf : IsMoebiusEmbedding a f) : (nonflatSet f).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨L, c, hL⟩ := affine_of_flat hf.smooth isOpen_openStrip convex_openStrip
    interior_unitStrip.ge (by rw [hne, inter_empty])
  rw [closure_openStrip] at hL
  set x₀ : ℝ² := !₂[1 / 2, 0]
  have hx₀ : x₀ ∈ openStrip := by norm_num [x₀, openStrip]
  have hderiv : fderiv ℝ f x₀ = L := by
    have heq : f =ᶠ[𝓝 x₀] fun y => L y + c := by
      filter_upwards [mem_openStrip_nhds hx₀] with q hq
      exact hL q (openStrip_subset_unitStrip hq)
    rw [heq.fderiv_eq]
    exact (L.hasFDerivAt.add_const c).fderiv
  have hiso : Isometry L := by
    rw [← hderiv, ← fderivWithin_unitStrip_eq hx₀]
    exact hf.isometry x₀ (openStrip_subset_unitStrip hx₀)
  set p : ℝ² := !₂[0, 0]
  have hp : p ∈ unitStrip := by norm_num [p, unitStrip]
  have hgp := hf.periodic p hp
  rw [hL _ (period_mem_unitStrip hp), hL _ hp, add_left_inj] at hgp
  have := congrArg (fun q : ℝ² => q 0) (hiso.injective hgp)
  norm_num [p, period] at this

end MathlibExt.Geometry.OptimalMoebius
