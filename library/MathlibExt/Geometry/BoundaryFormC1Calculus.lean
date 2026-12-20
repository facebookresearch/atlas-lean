/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.BoundaryDifferentialForms

import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Calculus of forms up to a smooth boundary

We extend relative C¹ coefficients across the boundary by reflection. The coordinate
change formula then reduces the differential to naturality of `extDerivWithin`.
-/

noncomputable section

namespace WantedExt.Geometry.BoundaryDifferentialFormsWanted

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

local notation "E" n:max => EuclideanSpace ℝ (Fin n)
local notation "H" n:max => range (𝓡∂ n)

variable {n k : ℕ}

local notation "b" n:max => EuclideanSpace.basisFun (Fin n) ℝ

/-! ### Alternating forms in coordinates -/

open exteriorPower in
private lemma expandForm (A : E n [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E n) :
    A v = ∑ i : Fin k ↪o Fin n, A (fun r ↦ (b n) (i r)) * coordinateWedge i v := by
  let B := (b n).toBasis
  let L := alternatingMapLinearEquiv A.toAlternatingMap
  have h := congrArg L ((B.exteriorPower k).sum_repr (ιMulti ℝ k v))
  unfold L at h
  rw [map_sum, alternatingMapLinearEquiv_apply_ιMulti] at h
  refine h.symm.trans ?_
  rw [← (powersetCard.ofFinEmbEquiv (I := Fin n) (n := k)).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, basis_repr_apply, ιMultiDual_apply_ιMulti,
    basis_apply, ιMulti_family]
  unfold coordinateWedge
  rw [alternatingMapLinearEquiv_apply_ιMulti, ← Matrix.det_transpose]
  refine congrArg (fun x : ℝ ↦ _ * x) (congrArg Matrix.det ?_)
  ext i j
  simp [B, Module.Basis.coord_apply]

private lemma wedge_cons (j : Fin n) (i : Fin k ↪o Fin n) (v : Fin (k + 1) → E n) :
    coordinateWedge (Fin.cons j i) v =
      ∑ r : Fin (k + 1), (-1 : ℝ) ^ r.val * v r j * coordinateWedge i (r.removeNth v) := by
  unfold coordinateWedge
  refine (Matrix.det_succ_row_zero (Matrix.of fun r c : Fin (k + 1) ↦
    v c ((Fin.cons j i : Fin (k + 1) → Fin n) r))).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fin.removeNth]
  congr 2

private lemma expandDerivative (L : E n →L[ℝ] E n [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k + 1) → E n) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      ∑ i : Fin k ↪o Fin n, ∑ j : Fin n,
        L ((b n) j) (fun r ↦ (b n) (i r)) * coordinateWedge (Fin.cons j i) v := by
  have hv (r : Fin (k + 1)) (w : Fin k → E n) :
      L (v r) w = ∑ j, v r j * ∑ i : Fin k ↪o Fin n,
        L ((b n) j) (fun a ↦ (b n) (i a)) * coordinateWedge i w := by
    have h := congrArg (fun u ↦ L u w) ((b n).sum_repr (v r))
    simp_rw [← expandForm]
    simpa [map_sum, ContinuousAlternatingMap.sum_apply] using h.symm
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp_rw [hv, wedge_cons, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

-- Evaluation on increasing tuples has a linear left inverse. Its domain is finite
-- dimensional, so composing with it recovers the regularity of the entire form.
private lemma formRegular {m : ℕ∞ω} {D : Set (E n)} {F : E n → E n [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ i : Fin k ↪o Fin n, ContDiffOn ℝ m (fun x ↦ F x (fun r ↦ (b n) (i r))) D) :
    ContDiffOn ℝ m F D := by
  let T : (E n [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin k ↪o Fin n) → ℝ) :=
    LinearMap.pi fun i ↦ (ContinuousAlternatingMap.apply ℝ (E n) ℝ
      (fun r ↦ (b n) (i r))).toLinearMap
  have hinj : Function.Injective T := by
    intro A B hAB
    ext v
    rw [expandForm A, expandForm B]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * coordinateWedge i v) (congrFun hAB i)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hT : ContDiffOn ℝ m (fun x ↦ T (F x)) D := contDiffOn_pi.mpr h
  exact (S.toContinuousLinearMap.contDiff.comp_contDiffOn hT).congr fun x _ ↦
    (LinearMap.congr_fun hS (F x)).symm

private lemma regularApply {m : ℕ∞ω} {D : Set (E n)} {F : E n → E n [⋀^Fin k]→L[ℝ] ℝ}
    {L : E n → E n →L[ℝ] E n} (hF : ContDiffOn ℝ m F D) (hL : ContDiffOn ℝ m L D)
    (w : Fin k → E n) : ContDiffOn ℝ m (fun x ↦ F x (fun r ↦ L x (w r))) D := by
  have heq (x : E n) : F x (fun r ↦ L x (w r)) =
      ∑ i : Fin k ↪o Fin n, F x (fun r ↦ (b n) (i r)) *
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ j, L x (w j) (i (σ j)) := by
    rw [expandForm]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun y ↦ _ * y) ?_
    exact Matrix.det_apply' (Matrix.of fun r c ↦ L x (w c) (i r))
  simp_rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ?_
  refine ((ContinuousAlternatingMap.apply ℝ (E n) ℝ (fun r ↦ (b n) (i r))).contDiff.comp_contDiffOn
    hF).mul ?_
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun j _ ↦ ?_)
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) (i (σ j))).contDiff.comp_contDiffOn
    (hL.clm_apply contDiffOn_const)

/-! ### Relative C¹ regularity and reflection -/

private lemma localToRelative {D : Set (E n)} {a : E n → ℝ} (h : LocalC1 D a) :
    ContDiffOn ℝ 1 a D := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, f, hU, hxU, hf, heq⟩ := h x hx
  exact ⟨U, hU, hxU, (hf.mono inter_subset_right).congr heq.symm⟩

private lemma extensionAgrees {a g : E n → ℝ} {D V : Set (E n)} {z : E n}
    (hd : UniqueDiffWithinAt ℝ D z) (hz : z ∈ D) (hv : IsOpen V) (hzv : z ∈ V)
    (hg : ContDiffOn ℝ 1 g V) (heq : EqOn g a (D ∩ V)) :
    fderivWithin ℝ a D z = fderiv ℝ g z := by
  have h : a =ᶠ[𝓝[D] z] g := heq.symm.eventuallyEq_of_mem
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hzv)))
  rw [h.fderivWithin_eq (heq.symm ⟨hz, hzv⟩)]
  exact ((hg.differentiableOn one_ne_zero z hzv).differentiableAt
    (hv.mem_nhds hzv)).fderivWithin hd

variable [NeZero n]

private lemma half_mem {x : E n} : x ∈ H n ↔ 0 ≤ x 0 :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

private lemma half_interior : interior (H n) = {x : E n | 0 < x 0} := by
  rw [show H n = {x : E n | 0 ≤ x 0} from Set.ext fun _ ↦ half_mem]
  exact interior_halfSpace 2 0 0

private lemma glueDerivatives {W : Set (E n)} (hW : IsOpen W) {f : E n → ℝ}
    {d : E n → E n →L[ℝ] ℝ}
    (hp : ∀ x ∈ W ∩ H n, HasFDerivWithinAt f (d x) (W ∩ H n) x ∧
      ContinuousWithinAt d (W ∩ H n) x)
    (hm : ∀ x ∈ W ∩ {y : E n | y 0 ≤ 0},
      HasFDerivWithinAt f (d x) (W ∩ {y : E n | y 0 ≤ 0}) x ∧
      ContinuousWithinAt d (W ∩ {y : E n | y 0 ≤ 0}) x) : ContDiffOn ℝ 1 f W := by
  have hc : Continuous (fun x : E n ↦ x 0) := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin n)).continuous
  have both (x : E n) (hx : x ∈ W) : HasFDerivAt f (d x) x ∧ ContinuousAt d x := by
    have aux (s : Set (E n)) (hs : s ∈ 𝓝 x) (hd : HasFDerivWithinAt f (d x) s x)
        (hc : ContinuousWithinAt d s x) := And.intro (hd.hasFDerivAt hs) (hc.continuousAt hs)
    rcases lt_trichotomy 0 (x 0) with h|h|h
    · have hi : x ∈ interior (H n) := by rw [half_interior]; exact h
      exact aux _ (inter_mem (hW.mem_nhds hx) (mem_interior_iff_mem_nhds.mp hi))
        (hp x ⟨hx, half_mem.mpr h.le⟩).1 (hp x ⟨hx, half_mem.mpr h.le⟩).2
    · obtain ⟨dp, cp⟩ := hp x ⟨hx, half_mem.mpr h.le⟩
      obtain ⟨dm, cm⟩ := hm x ⟨hx, h.ge⟩
      refine aux _ ?_ (dp.union dm) (cp.union cm)
      filter_upwards [hW.mem_nhds hx] with y hy
      exact (le_total 0 (y 0)).imp (fun h ↦ ⟨hy, half_mem.mpr h⟩) (fun h ↦ ⟨hy, h⟩)
    · refine aux _ (inter_mem (hW.mem_nhds hx) ?_) (hm x ⟨hx, h.le⟩).1 (hm x ⟨hx, h.le⟩).2
      exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h ↦ le_of_lt h
  exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    hW.uniqueDiffOn).mpr ⟨by simp, d, contDiffOn_zero.mpr fun x hx ↦
      (both x hx).2.continuousWithinAt, fun x hx ↦ (both x hx).1.hasFDerivWithinAt⟩

/-- Reflect across the hyperplane with the formula `2 a(P x) - a(R x)`, where `P` projects
onto the hyperplane and `R = 2P - id`. Both the value and the full derivative match there. -/
private lemma reflectC1 {D : Set (E n)} {a : E n → ℝ} (hs : D ⊆ H n)
    (ho : ∀ x ∈ D, D ∈ 𝓝[H n] x) (ha : ContDiffOn ℝ 1 a D) : LocalC1 D a := by
  intro z hz
  obtain ⟨V, hV, hzV, hVD⟩ := mem_nhdsWithin.mp (ho z hz)
  by_cases h : 0 < z 0
  · have hi : z ∈ interior (H n) := by rw [half_interior]; exact h
    exact ⟨V ∩ interior (H n), a, hV.inter isOpen_interior, ⟨hzV, hi⟩,
      ha.mono ((inter_subset_inter_right _ interior_subset).trans hVD), fun _ _ ↦ rfl⟩
  have hz0 := le_antisymm (not_lt.mp h) (half_mem.mp (hs hz))
  let N : E n →L[ℝ] ℝ := PiLp.proj 2 _ 0
  let P : E n →L[ℝ] E n := ContinuousLinearMap.id ℝ _ - N.smulRight (EuclideanSpace.single 0 1)
  let R : E n →L[ℝ] E n := (2 : ℝ) • P - ContinuousLinearMap.id ℝ _
  have fixed (x : E n) (hx : x 0 = 0) : P x = x ∧ R x = x := by
    have hp : P x = x := by simp [P, show N x = 0 from hx]
    exact ⟨hp, by simp [R, hp, two_smul]⟩
  let W := V ∩ P ⁻¹' V ∩ R ⁻¹' V
  have hW := (hV.inter (hV.preimage P.continuous)).inter (hV.preimage R.continuous)
  have hzW : z ∈ W :=
    ⟨⟨hzV, by simpa [(fixed z hz0).1] using hzV⟩, by simpa [(fixed z hz0).2] using hzV⟩
  let A := W ∩ H n
  let B := W ∩ {x : E n | x 0 ≤ 0}
  have hA : A ⊆ D := fun _ hx ↦ hVD ⟨hx.1.1.1, hx.2⟩
  have hp0 (x : E n) : P x 0 = 0 := by
    simp [P, show N x = x 0 from rfl]
  have hP : MapsTo P B D := fun x hx ↦ hVD ⟨hx.1.1.2, half_mem.mpr (hp0 x).ge⟩
  have hR : MapsTo R B D := by
    intro x hx
    refine hVD ⟨hx.1.2, half_mem.mpr ?_⟩
    simpa [R, hp0] using (show x 0 ≤ 0 from hx.2)
  let g := fderivWithin ℝ a D
  have hu : UniqueDiffOn ℝ D := fun x hx ↦
    ((𝓡∂ n).uniqueDiffOn x (hs hx)).mono_nhds (le_inf inf_le_left (le_principal_iff.mpr (ho x hx)))
  have cg := ha.continuousOn_fderivWithin hu le_rfl
  have dg (x) (hx : x ∈ D) : HasFDerivWithinAt a (g x) D x :=
    (ha.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  let f := fun x : E n ↦ if 0 ≤ x 0 then a x else (2 : ℝ) • a (P x) - a (R x)
  let d := fun x : E n ↦ if 0 ≤ x 0 then g x else
    (2 : ℝ) • (g (P x)).comp P - (g (R x)).comp R
  have ep (x) (hx : x ∈ H n) : f x = a x ∧ d x = g x := by simp [f, d, half_mem.mp hx]
  have em (x) (hx : x ∈ B) : f x = (2 : ℝ) • a (P x) - a (R x) ∧
      d x = (2 : ℝ) • (g (P x)).comp P - (g (R x)).comp R := by
    by_cases he : 0 ≤ x 0
    · obtain ⟨hp, hr⟩ := fixed x (le_antisymm hx.2 he)
      simp only [f, d, ite_eq_left he, hp, hr]
      constructor
      · rw [two_smul, add_sub_cancel_right]
      · ext v
        simp [R, two_smul]
    · simp [f, d, he]
  refine ⟨W, f, hW, hzW, glueDerivatives (d := d) hW ?_ ?_, fun x hx ↦ (ep x (hs hx.1)).1⟩
  · intro x hx
    rw [(ep x hx.2).2]
    exact ⟨((dg x (hA hx)).mono hA).congr (fun y hy ↦ (ep y hy.2).1) (ep x hx.2).1,
      ((cg x (hA hx)).mono hA).congr (fun y hy ↦ (ep y hy.2).2) (ep x hx.2).2⟩
  · intro x hx
    rw [(em x hx).2]
    have dp := (dg _ (hP hx)).comp x P.hasFDerivAt.hasFDerivWithinAt hP
    have dr := (dg _ (hR hx)).comp x R.hasFDerivAt.hasFDerivWithinAt hR
    have cp := ((cg _ (hP hx)).comp P.continuous.continuousWithinAt hP).clm_comp
      (continuousWithinAt_const («b» := P))
    have cr := ((cg _ (hR hx)).comp R.continuous.continuousWithinAt hR).clm_comp
      (continuousWithinAt_const («b» := R))
    exact ⟨((dp.const_smul (2 : ℝ)).sub dr).congr (fun y hy ↦ (em y hy).1) (em x hx).1,
      ((cp.const_smul (2 : ℝ)).sub cr).congr (fun y hy ↦ (em y hy).2) (em x hx).2⟩

/-! ### Extended charts and transfer of regularity -/

variable {M : Type*} [TopologicalSpace M]
  {e f : Chart n M} {p : M} {z : E n} {U : Set M}

private lemma target_eq (e : Chart n M) : chartDomain e univ = (e.extend (𝓡∂ n)).target := by
  simp [chartDomain]

private lemma inTarget (he : p ∈ e.source) : e.extend (𝓡∂ n) p ∈ (e.extend (𝓡∂ n)).target :=
  (e.extend (𝓡∂ n)).map_source (by rwa [e.extend_source])

private lemma inSource (hz : z ∈ (e.extend (𝓡∂ n)).target) :
    (e.extend (𝓡∂ n)).symm z ∈ e.source := by
  rw [← e.extend_source (I := 𝓡∂ n)]
  exact (e.extend (𝓡∂ n)).map_target hz

private lemma targetGerm (hz : z ∈ (e.extend (𝓡∂ n)).target) :
    (e.extend (𝓡∂ n)).target =ᶠ[𝓝 z] H n := by
  simpa only [(e.extend (𝓡∂ n)).right_inv hz] using
    e.extend_target_eventuallyEqSet (I := 𝓡∂ n) (inSource hz)

private lemma domainNhds (hU : IsOpen U) (hz : z ∈ chartDomain e U) :
    chartDomain e U ∈ 𝓝[H n] z := by
  have ht := (nhdsWithin_eq_iff_eventuallyEqSet.mpr (targetGerm hz.1)).symm
  rw [ht]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((e.continuousAt_extend_symm' hz.1).preimage_mem_nhds (hU.mem_nhds hz.2)))

private lemma targetUnique (e : Chart n M) : UniqueDiffOn ℝ (e.extend (𝓡∂ n)).target := by
  intro x hx
  exact ((𝓡∂ n).uniqueDiffOn x (e.extend_target_subset_range hx)).mono_nhds
    (nhdsWithin_eq_iff_eventuallyEqSet.mpr (targetGerm hx)).ge

variable [ChartedSpace (EuclideanHalfSpace n) M]

private lemma c1Iff (hU : IsOpen U) {α : Form n M k} :
    C1InChart α e U ↔ ContDiffOn ℝ 1 (chartForm α e) (chartDomain e U) := by
  constructor
  · intro h
    exact formRegular fun i ↦ localToRelative (h i)
  · intro h i
    exact reflectC1 (fun _ hx ↦ e.extend_target_subset_range hx.1) (fun _ ↦ domainNhds hU)
      ((ContinuousAlternatingMap.apply ℝ (E n) ℝ (fun r ↦ (b n) (i r))).contDiff.comp_contDiffOn h)

private lemma continuousIff {α : Form n M k} :
    ContinuousInChart α e U ↔ ContDiffOn ℝ 0 (chartForm α e) (chartDomain e U) := by
  constructor
  · intro h
    exact formRegular fun i ↦ contDiffOn_zero.mpr (h i)
  · intro h i
    exact (ContinuousAlternatingMap.apply ℝ (E n) ℝ
      (fun r ↦ (b n) (i r))).continuous.comp_continuousOn h.continuousOn

private abbrev forward (e : Chart n M) (p : M) : E n →L[ℝ] E n :=
  mfderiv (𝓡∂ n) (𝓡 n) (e.extend (𝓡∂ n)) p

private abbrev backward (e : Chart n M) (z : E n) : E n →L[ℝ] E n :=
  mfderivWithin (𝓡 n) (𝓡∂ n) (e.extend (𝓡∂ n)).symm (H n) z

private abbrev changeMap (e f : Chart n M) := (𝓡∂ n).extendCoordChange e f

private lemma atlasOne (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) : e ∈ maximalAtlas (𝓡∂ n) 1 M :=
  maximalAtlas_subset_of_le (by simp) he

private lemma backwardForward (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : p ∈ e.source)
    (v : E n) : backward e (e.extend (𝓡∂ n) p) (forward e p v) = v :=
  DFunLike.congr_fun (mfderivWithin_extend_symm_comp_mfderiv_extend' (atlasOne he) hp) v

private lemma forwardBackward (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : p ∈ e.source)
    (v : E n) : forward e p (backward e (e.extend (𝓡∂ n) p) v) = v :=
  DFunLike.congr_fun (mfderiv_extend_comp_mfderivWithin_extend_symm' (atlasOne he)
    (by rwa [e.extend_source] : p ∈ (e.extend (𝓡∂ n)).source)) v

private lemma chartEval (α : Form n M k) (hz : z ∈ (e.extend (𝓡∂ n)).target)
    (w : Fin k → E n) : chartForm α e z w =
      α ((e.extend (𝓡∂ n)).symm z) (fun r ↦ backward e z (w r)) := by
  unfold chartForm backward
  rw [mfderivWithin_congr_set (targetGerm hz)]
  rfl

private lemma recover (α : Form n M k) (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : p ∈ e.source)
    (v : Fin k → E n) :
    chartForm α e (e.extend (𝓡∂ n) p) (fun r ↦ forward e p (v r)) = α p v := by
  rw [chartEval α (inTarget hp)]
  simp only [backwardForward he hp]
  rw [e.extend_left_inv hp]

private lemma changeDeriv (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M) (hz : z ∈ (e.extend (𝓡∂ n)).target)
    (hp : (e.extend (𝓡∂ n)).symm z ∈ f.source) :
    fderivWithin ℝ (changeMap e f) (H n) z =
      (forward f ((e.extend (𝓡∂ n)).symm z)).comp (backward e z) := by
  have h := mfderiv_comp_mfderivWithin z (f.mdifferentiableAt_extend (atlasOne hf) hp)
    (mdifferentiableWithinAt_extend_symm (atlasOne he) hz)
    ((𝓡∂ n).uniqueMDiffOn z (e.extend_target_subset_range hz))
  rw [mfderivWithin_eq_fderivWithin] at h
  exact h

private lemma changeForm (α : Form n M k) (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M) (hz : z ∈ (e.extend (𝓡∂ n)).target)
    (hp : (e.extend (𝓡∂ n)).symm z ∈ f.source) :
    chartForm α e z = (chartForm α f (changeMap e f z)).compContinuousLinearMap
      (fderivWithin ℝ (changeMap e f) (H n) z) := by
  rw [changeDeriv he hf hz hp]
  ext w
  rw [chartEval α hz]
  exact (recover α hf hp (fun r ↦ backward e z (w r))).symm

-- Both continuity and C¹ regularity transfer on a relative neighbourhood of each
-- point of the overlap. Only the derivative of the transition loses one order.
private lemma transfer {m : ℕ∞ω} (hm : m ≤ 1) (α : Form n M k)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hz : z ∈ chartDomain e U)
    (hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : (e.extend (𝓡∂ n)).symm z ∈ f.source)
    (h : ContDiffOn ℝ m (chartForm α f) (chartDomain f U)) :
    ContDiffWithinAt ℝ m (chartForm α e) (chartDomain e U) z := by
  let T := changeMap e f
  let D := chartDomain e U ∩ T.source
  have hs : z ∈ T.source := ⟨hz.1, (by rwa [f.extend_source] :
    (e.extend (𝓡∂ n)).symm z ∈ (f.extend (𝓡∂ n)).source)⟩
  have hsrc {x} (hx : x ∈ D) : (e.extend (𝓡∂ n)).symm x ∈ f.source := by
    rw [← f.extend_source (I := 𝓡∂ n)]
    exact hx.2.2
  have hT : MapsTo T D (chartDomain f U) := by
    intro x hx
    refine ⟨inTarget (hsrc hx), ?_⟩
    change (f.extend (𝓡∂ n)).symm (f.extend (𝓡∂ n) ((e.extend (𝓡∂ n)).symm x)) ∈ U
    rw [f.extend_left_inv (hsrc hx)]
    exact hx.1.2
  have hL : ContDiffOn ℝ m (fderivWithin ℝ T (H n)) D := by
    intro x hx
    exact (((𝓡∂ n).contDiffWithinAt_extendCoordChange he hf hx.2).fderivWithin_right
      (𝓡∂ n).uniqueDiffOn ((add_le_add_left hm 1).trans (by simp))
      (e.extend_target_subset_range hx.1.1)).mono (fun _ hy ↦ e.extend_target_subset_range hy.1.1)
  have hF := h.comp (((𝓡∂ n).contDiffOn_extendCoordChange he hf).of_le
    (hm.trans (by simp)) |>.mono (show D ⊆ T.source from inter_subset_right)) hT
  have hD : ContDiffOn ℝ m (chartForm α e) D := by
    refine formRegular fun i ↦ (regularApply hF hL (fun r ↦ (b n) (i r))).congr ?_
    intro x hx
    rw [changeForm α he hf hx.1.1 (hsrc hx)]
    rfl
  exact (hD z ⟨hz, hs⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (nhdsWithin_mono _ (show chartDomain e U ⊆ H n from
      fun _ hx ↦ e.extend_target_subset_range hx.1)
      ((𝓡∂ n).extendCoordChange_source_mem_nhdsWithin hs)))

variable [IsManifold (𝓡∂ n) ∞ M]

private lemma allCharts {m : ℕ∞ω} (hm : m ≤ 1) (α : Form n M k)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (h : ∀ q : M, ContDiffOn ℝ m (chartForm α (chartAt (EuclideanHalfSpace n) q))
      (chartDomain (chartAt (EuclideanHalfSpace n) q) U)) :
    ContDiffOn ℝ m (chartForm α e) (chartDomain e U) := by
  intro x hx
  exact transfer hm α he hx (chart_mem_maximalAtlas _) (mem_chart_source _ _) (h _)

private lemma preferredCharts {m : ℕ∞ω} (hm : m ≤ 1) (α : Form n M k)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hU : U ⊆ e.source)
    (h : ContDiffOn ℝ m (chartForm α e) (chartDomain e U)) (q : M) :
    ContDiffOn ℝ m (chartForm α (chartAt (EuclideanHalfSpace n) q))
      (chartDomain (chartAt (EuclideanHalfSpace n) q) U) := by
  intro x hx
  exact transfer hm α (chart_mem_maximalAtlas _) hx he (hU hx.2) h

private lemma c1AtChart {α : Form n M k} (hα : IsC1On α univ)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) :
    ContDiffOn ℝ 1 (chartForm α e) (e.extend (𝓡∂ n)).target := by
  rw [← target_eq]
  exact allCharts le_rfl α he (fun q ↦ (c1Iff isOpen_univ).mp (hα q))

/-! ### The differential on overlaps -/

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma localHalf (α : Form n M k) (hz : z ∈ (e.extend (𝓡∂ n)).target) :
    localExteriorDerivative α e z = extDerivWithin (chartForm α e) (H n) z := by
  unfold localExteriorDerivative extDerivWithin
  rw [target_eq, fderivWithin_congr_set (targetGerm hz)]

-- Work within the entire half-space: the transition takes all its values there,
-- and only the germ of the pullback identity on the overlap is needed.
private lemma localChange {α : Form n M k} (hα : IsC1On α univ)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (hz : z ∈ (e.extend (𝓡∂ n)).target) (hp : (e.extend (𝓡∂ n)).symm z ∈ f.source) :
    localExteriorDerivative α e z =
      (localExteriorDerivative α f (changeMap e f z)).compContinuousLinearMap
        (fderivWithin ℝ (changeMap e f) (H n) z) := by
  let T := changeMap e f
  have hs : z ∈ T.source := ⟨hz, (by rwa [f.extend_source] :
    (e.extend (𝓡∂ n)).symm z ∈ (f.extend (𝓡∂ n)).source)⟩
  have ht : T z ∈ (f.extend (𝓡∂ n)).target := inTarget hp
  have hH := e.extend_target_subset_range hz
  have hform : chartForm α e =ᶠ[𝓝[H n] z] fun y ↦
      (chartForm α f (T y)).compContinuousLinearMap (fderivWithin ℝ T (H n) y) := by
    filter_upwards [(𝓡∂ n).extendCoordChange_source_mem_nhdsWithin hs] with y hy
    apply changeForm α he hf hy.1
    rw [← f.extend_source (I := 𝓡∂ n)]
    exact hy.2
  have hd := ((c1AtChart hα hf).differentiableOn one_ne_zero _ ht).mono_of_mem_nhdsWithin
    (show (f.extend (𝓡∂ n)).target ∈ 𝓝[H n] (T z) by
      rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr (targetGerm ht)]
      exact self_mem_nhdsWithin)
  rw [localHalf α hz, localHalf α ht, hform.extDerivWithin_eq_of_mem hH]
  exact extDerivWithin_pullback hd ((𝓡∂ n).contDiffWithinAt_extendCoordChange he hf hs)
    (by simp) (𝓡∂ n).uniqueDiffOn ((𝓡∂ n).range_subset_closure_interior hH) hH
    (fun x _ ↦ ⟨f ((e.extend (𝓡∂ n)).symm x), rfl⟩)

private lemma overlap {α : Form n M k} (hα : IsC1On α univ)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (hpe : p ∈ e.source) (hpf : p ∈ f.source) (v : Fin (k + 1) → E n) :
    localExteriorDerivative α e (e.extend (𝓡∂ n) p) (fun r ↦ forward e p (v r)) =
      localExteriorDerivative α f (f.extend (𝓡∂ n) p) (fun r ↦ forward f p (v r)) := by
  have hp : (e.extend (𝓡∂ n)).symm (e.extend (𝓡∂ n) p) ∈ f.source := by
    rwa [e.extend_left_inv hpe]
  rw [localChange hα he hf (inTarget hpe) hp, changeDeriv he hf (inTarget hpe) hp]
  change localExteriorDerivative α f
    (f.extend (𝓡∂ n) ((e.extend (𝓡∂ n)).symm (e.extend (𝓡∂ n) p)))
    (fun r ↦ forward f _ (backward e _ (forward e p (v r)))) = _
  simp only [e.extend_left_inv hpe, backwardForward he hpe]

private lemma chartDerivative {α : Form n M k} (hα : IsC1On α univ)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hz : z ∈ (e.extend (𝓡∂ n)).target) :
    chartForm (exteriorDerivative α) e z = localExteriorDerivative α e z := by
  obtain ⟨q, hq, rfl⟩ := (show z ∈ (e.extend (𝓡∂ n)) '' e.source by
    rwa [← e.extend_target_eq_image_source])
  ext w
  rw [chartEval _ (inTarget hq), e.extend_left_inv hq]
  have h := overlap hα (chart_mem_maximalAtlas q) he (mem_chart_source _ q) hq
    (fun r ↦ backward e (e.extend (𝓡∂ n) q) (w r))
  simp only [forwardBackward he hq] at h
  exact h

private lemma derivativeContinuous {α : Form n M k} (hα : IsC1On α univ) :
    IsContinuousOn (exteriorDerivative α) univ := by
  intro q
  let e := chartAt (EuclideanHalfSpace n) q
  have he : e ∈ maximalAtlas (𝓡∂ n) ∞ M := chart_mem_maximalAtlas q
  apply continuousIff.mpr
  rw [target_eq, contDiffOn_zero]
  have h := (c1AtChart hα he).continuousOn_fderivWithin (targetUnique e) le_rfl
  refine ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E n) ℝ).continuous.comp_continuousOn
    h).congr ?_
  intro x hx
  rw [chartDerivative hα he hx, localExteriorDerivative, target_eq]
  rfl

private lemma derivativeUnique {α : Form n M k} (hα : IsC1On α univ)
    {η : Form n M (k + 1)} (hη : IsContinuousOn η univ)
    (h : ∀ q : M, (𝓡∂ n).IsInteriorPoint q → η q = exteriorDerivative α q) :
    η = exteriorDerivative α := by
  funext q
  let e := chartAt (EuclideanHalfSpace n) q
  let D := (e.extend (𝓡∂ n)).target
  have hD : D ⊆ closure (interior D) := by
    intro x hx
    have ho := (𝓡∂ n).range_subset_closure_interior (e.extend_target_subset_range hx)
    apply mem_closure_iff.mpr
    intro V hV hxV
    obtain ⟨W, hw, hW, hxW⟩ := mem_nhds_iff.mp (show {y | y ∈ D ↔ y ∈ H n} ∈ 𝓝 x from
      targetGerm hx)
    obtain ⟨y, ⟨hyV, hyW⟩, hy⟩ := mem_closure_iff.mp ho (V ∩ W) (hV.inter hW) ⟨hxV, hxW⟩
    refine ⟨y, hyV, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hW.mem_nhds hyW, mem_interior_iff_mem_nhds.mp hy] with t ht htH
    exact (hw ht).mpr htH
  have heq : EqOn (chartForm η e) (chartForm (exteriorDerivative α) e) (interior D) := by
    intro x hx
    have hx' := interior_subset hx
    have hi : (𝓡∂ n).IsInteriorPoint ((e.extend (𝓡∂ n)).symm x) := by
      apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ q) (inSource hx')).mpr
      rw [(e.extend (𝓡∂ n)).right_inv hx']
      exact hx
    unfold chartForm
    rw [h _ hi]
  have hc := (continuousIff.mp (hη q)).continuousOn
  have hd := (continuousIff.mp (derivativeContinuous hα q)).continuousOn
  rw [target_eq] at hc hd
  have hq := heq.of_subset_closure hc hd interior_subset hD (inTarget (mem_chart_source _ q))
  ext v
  rw [← recover η (chart_mem_maximalAtlas q) (mem_chart_source _ q) v,
    ← recover (exteriorDerivative α) (chart_mem_maximalAtlas q) (mem_chart_source _ q) v]
  exact DFunLike.congr_fun hq _

/-! ### Tangential vectors and the trace -/

private lemma tangential (hb : (𝓡∂ n).IsBoundaryPoint p) (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M)
    (hp : p ∈ e.source) {w : E n} (hw : w 0 = 0) :
    backward e (e.extend (𝓡∂ n) p) w ∈ boundaryTangent (n := n) p := by
  let f := chartAt (EuclideanHalfSpace n) p
  let T := changeMap e f
  let x := e.extend (𝓡∂ n) p
  let N : E n →L[ℝ] ℝ := PiLp.proj 2 _ 0
  have hx : x ∈ (e.extend (𝓡∂ n)).target := inTarget hp
  have hH := e.extend_target_subset_range hx
  have hf : f ∈ maximalAtlas (𝓡∂ n) ∞ M := chart_mem_maximalAtlas p
  have hpf : (e.extend (𝓡∂ n)).symm x ∈ f.source := by
    rw [show (e.extend (𝓡∂ n)).symm x = p from e.extend_left_inv hp]
    exact mem_chart_source _ _
  have hT : x ∈ T.source := ⟨hx, (by rwa [f.extend_source] :
    (e.extend (𝓡∂ n)).symm x ∈ (f.extend (𝓡∂ n)).source)⟩
  have h0 : N (T x) ≤ 0 := by
    change f.extend (𝓡∂ n) ((e.extend (𝓡∂ n)).symm (e.extend (𝓡∂ n) p)) 0 ≤ 0
    rw [e.extend_left_inv hp]
    exact not_lt.mp fun h ↦ hb.2 (by rw [half_interior]; exact h)
  -- The preferred normal coordinate has a minimum, and both ±w point along the face.
  have hmin : IsLocalMinOn (N ∘ T) (H n) x := by
    filter_upwards with y
    exact h0.trans (half_mem.mp (show T y ∈ H n from ⟨f ((e.extend (𝓡∂ n)).symm y), rfl⟩))
  have cone (v : E n) (hv : v 0 = 0) : v ∈ posTangentConeAt (H n) x := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards with t
    exact half_mem.mpr (by simpa [hv] using half_mem.mp hH)
  have hd := ((𝓡∂ n).contDiffWithinAt_extendCoordChange he hf hT).differentiableWithinAt (by simp)
  have h := hmin.hasFDerivWithinAt_eq_zero
    (N.hasFDerivAt.comp_hasFDerivWithinAt x hd.hasFDerivWithinAt) (cone w hw)
    (cone (-w) (by simp [hw]))
  rw [changeDeriv he hf hx hpf, show (e.extend (𝓡∂ n)).symm x = p from e.extend_left_inv hp] at h
  exact h

/-- **Calculus of real differential forms up to a smooth boundary.** Real differential forms on a
smooth positive-dimensional manifold with smooth boundary: coefficient continuity is relative, and
$C^1$ means local restriction of ambient $C^1$ functions. These definitions are independent of
smooth boundary coordinates and give the usual interior notions. For a $C^1$ form
$\alpha = \sum_I a_I\,du_I$, the coordinate formula
$d\alpha = \sum_{I,j} (\partial_j a_I)\,du_j \wedge du_I$ is extension-independent, agrees in every
chart, and defines a continuous form, the only continuous form that agrees with it at every interior
point. The trace restricts the alternating functional to the boundary tangent subspace, preserves
degree, and discards wedges containing the normal differential. No differentiable zero extension is
assumed.

Sjamaar treats smooth forms (Definition 7.16; §7.2, before Definition 7.16, p. 99, where the
coefficients $f_I$ are smooth) and the exterior derivative on manifolds without boundary (§7.1);
none of these clauses is in the source. Provenance: Tau Ceti differential-geometry roadmap, §5.1,
revision 8cc2f79f60ebc394160c214a3d0abd16c3c0aff9, DifferentialGeometry/README.md. -/
public theorem boundaryFormC1Calculus (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    BoundaryFormC1Calculus n M where
  continuous_chart k α U e he hU := by
    rw [continuousIff]
    exact ⟨fun h ↦ allCharts (by simp) α he fun q ↦ continuousIff.mp (h q),
      fun h q ↦ continuousIff.mpr (preferredCharts (by simp) α he hU h q)⟩
  c1_chart k α U e he hU := by
    rw [c1Iff U.isOpen]
    exact ⟨fun h ↦ allCharts le_rfl α he fun q ↦ (c1Iff U.isOpen).mp (h q),
      fun h q ↦ (c1Iff U.isOpen).mpr (preferredCharts le_rfl α he hU h q)⟩
  c1_continuous _ _ _ h q i := (localToRelative (h q i)).continuousOn
  interior_c1 D a hD := ⟨localToRelative, fun h x hx ↦ ⟨D, a, hD, hx, h, fun _ _ ↦ rfl⟩⟩
  extension_derivative e a z U V f g hz hu hv hzu hzv hf hg hef heg := by
    have hd : UniqueDiffWithinAt ℝ (chartDomain e univ) z := by
      rw [target_eq] at hz ⊢
      exact targetUnique e z hz
    have h := extensionAgrees hd hz hu hzu hf hef
    exact ⟨h.symm.trans (extensionAgrees hd hz hv hzv hg heg), h⟩
  derivative_continuous _ _ h := derivativeContinuous h
  derivative_coordinate k α h e he z hz v := by
    rw [target_eq] at hz
    have hd := (c1AtChart h he).differentiableOn one_ne_zero z hz
    rw [localExteriorDerivative, target_eq, extDerivWithin, expandDerivative]
    unfold coefficient
    simp_rw [fderivWithin_continuousAlternatingMap_apply_const_apply (targetUnique e z hz) hd]
  derivative_chart _ _ h _ he _ hz := chartDerivative h he (by rwa [target_eq] at hz)
  derivative_overlap _ _ h _ _ he hf _ hp hq := by
    ext v
    exact overlap h he hf hp hq v
  derivative_interior _ α _ e _ z hz hpos := by
    rw [target_eq] at hz
    have hi : z ∈ interior (H n) := by rw [half_interior]; exact hpos
    rw [localHalf α hz, extDerivWithin, extDeriv,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)]
  derivative_unique _ _ h _ hη hq := derivativeUnique h hη hq
  trace_coordinates k α p e he hp w hw := by
    intro z B
    have hB : B = backward e z := mfderivWithin_congr_set (targetGerm (inTarget hp))
    have ht (r) : B (w r) ∈ boundaryTangent (n := n) p.val := by
      rw [hB]
      exact tangential p.property he hp (hw r)
    have hv : trace α p (fun r ↦ ⟨B (w r), ht r⟩) = chartForm α e z w := by
      change α p.val (fun r ↦ B (w r)) = _
      rw [chartEval α (inTarget hp), e.extend_left_inv hp, hB]
      rfl
    refine ⟨ht, hv, hv.trans ((expandForm (chartForm α e z) w).trans ?_)⟩
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    obtain ⟨r, hr⟩ := not_forall.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hz : coordinateWedge i w = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.of fun a c ↦ w c (i a)) r ?_
      intro c
      simpa [not_ne_iff.mp hr] using hw c
    exact mul_eq_zero_of_right _ hz

end WantedExt.Geometry.BoundaryDifferentialFormsWanted
