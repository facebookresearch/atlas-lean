/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow
public import MathlibExt.Geometry.MetricCompatibilityShared

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings
import MathlibExt.Topology.FiberBundle.Separation

/-!
# The connection map, Sasaki metric and Liouville form on the unit tangent bundle

For a smooth map `b : N → M` and a unit vector `V` along `b`, write `V = ∑ i, fᵢ • (σᵢ ∘ b)`
locally in a frame of the tangent bundle. Define the connection map on a tangent vector `ξ`
by summing `dfᵢ(ξ) • σᵢ + fᵢ • ∇_{db(ξ)} σᵢ`. The product rule against test fields identifies
the maps on overlaps. Applied a second time, it gives orthogonality to `V`. When the map
`y ↦ (b y, V y)` is an immersion, `db` and the connection map jointly detect tangent vectors,
so their two contributions to the Sasaki metric give a positive definite form. On the unit
tangent bundle we take `b` to be the projection and `V` the tautological vector.

The dimension bound, boundaryless models and torsion-free assumption specify the geometric
setting of `canonicalContactStructure`. The underlying construction needs only smoothness
and metric compatibility of the connection, not these restrictions.
-/

open MathlibExt.Geometry.MetricCompatibilityShared
open Bundle ContDiff Set VectorField Filter
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace MathlibExt.Geometry.CanonicalContactUnitTangentWanted

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Type*} [TopologicalSpace D] {J : ModelWithCorners ℝ F D}
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N]

private theorem dsum {ι : Type*} (s : Finset ι) (f : ι → N → ℝ) {q : N}
    (hf : ∀ i, MDiffAt (f i) q) (ξ : TangentSpace J q) :
    mvfderiv J (fun y ↦ ∑ i ∈ s, f i y) q ξ = ∑ i ∈ s, mvfderiv J (f i) q ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert a s ha ih =>
    have hs : MDiffAt (fun y ↦ ∑ i ∈ s, f i y) q := by
      simp_rw [← Finset.sum_apply]
      exact MDifferentiableAt.sum (fun i _ ↦ hf i)
    simp only [Finset.sum_insert ha, mvfderiv_fun_add (hf a) hs,
      add_apply, ih]

private theorem dcongr {f g : N → ℝ} {q : N} (h : f =ᶠ[𝓝 q] g) :
    mvfderiv J f q = mvfderiv J g q := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

variable [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Frames

variable {ι : Type*} [Fintype ι] {b : N → M} {V : ∀ y, TangentSpace I (b y)}
  {σ : ι → ∀ x : M, TangentSpace I x} {f : ι → N → ℝ}
  {cov : CovariantDerivative I E (TangentSpace I (M := M))}

private def frameMap (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (b : N → M) (σ : ι → ∀ x : M, TangentSpace I x) (f : ι → N → ℝ) (q : N) :
    TangentSpace J q →L[ℝ] TangentSpace I (b q) :=
  ∑ i, ((mvfderiv J (f i) q).smulRight (σ i (b q)) +
    f i q • ((cov (σ i) (b q)).comp (mfderiv J I b q)))

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem frameMap_apply (q : N) (ξ : TangentSpace J q) :
    frameMap cov b σ f q ξ = ∑ i, ((mvfderiv J (f i) q ξ) • σ i (b q) +
      f i q • (cov (σ i) (b q) (mfderiv J I b q ξ))) := by
  simp [frameMap]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
-- Differentiate a pairing by expanding only its first entry. This also works when the
-- second entry is the tautological vector, not the pullback of a base vector field.
private theorem pairing_rule {q : N} (ξ : TangentSpace J q)
    (hf : ∀ i, MDiffAt (f i) q)
    (hexp : ∀ᶠ y in 𝓝 q, V y = ∑ i, f i y • σ i (b y))
    (W : ∀ y, TangentSpace I (b y)) (L : TangentSpace I (b q))
    (hW : ∀ i, MDiffAt (fun y ↦ inner ℝ (σ i (b y)) (W y)) q)
    (hd : ∀ i, mvfderiv J (fun y ↦ inner ℝ (σ i (b y)) (W y)) q ξ =
      inner ℝ (cov (σ i) (b q) (mfderiv J I b q ξ)) (W q) + inner ℝ (σ i (b q)) L) :
    mvfderiv J (fun y ↦ inner ℝ (V y) (W y)) q ξ =
      inner ℝ (frameMap cov b σ f q ξ) (W q) + inner ℝ (V q) L := by
  let g (i : ι) (y : N) := f i y * inner ℝ (σ i (b y)) (W y)
  have he : (fun y ↦ inner ℝ (V y) (W y)) =ᶠ[𝓝 q] fun y ↦ ∑ i, g i y := by
    filter_upwards [hexp] with y hy
    simp only [hy, sum_inner, real_inner_smul_left, g]
  rw [dcongr he, dsum _ g (fun i ↦ (hf i).mul (hW i)), frameMap_apply, hexp.self_of_nhds,
    sum_inner, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [g]
  rw [mvfderiv_fun_mul (hf i) (hW i), add_apply,
    smul_apply, smul_apply, hd i, inner_add_left]
  simp only [smul_eq_mul, real_inner_smul_left]
  ring

private def IsConnectorAt (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (V : ∀ y, TangentSpace I (b y)) (q : N)
    (K : TangentSpace J q →L[ℝ] TangentSpace I (b q)) : Prop :=
  ∀ (ξ : TangentSpace J q) (W : ∀ x : M, TangentSpace I x), MDiffAt (T% W) (b q) →
    mvfderiv J (fun y ↦ inner ℝ (V y) (W (b y))) q ξ =
      inner ℝ (K ξ) (W (b q)) + inner ℝ (V q) (cov W (b q) (mfderiv J I b q ξ))

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem IsConnectorAt.unique {q : N} {K K' : TangentSpace J q →L[ℝ] TangentSpace I (b q)}
    (h : IsConnectorAt cov V q K) (h' : IsConnectorAt cov V q K') : K = K' := by
  ext ξ
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := FiberBundle.mdifferentiableAt_extend I E w
  simpa using add_right_cancel ((h ξ _ hw).symm.trans (h' ξ _ hw))

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

-- The metric derivative is tensorial. Test it on global smooth fields, obtained by
-- cutting off local extensions, to apply compatibility to fields differentiable at one point.
private theorem metric_rule (hmet : IsMetricCompatible cov) :
    cov.IsMetricCompatible (M := M) (V := TangentSpace I) := by
  have he {x : M} (v : TangentSpace I x) : ∃ Y : ∀ y : M, TangentSpace I y,
      CMDiff ∞ (T% Y) ∧ Y x = v := by
    obtain ⟨U, hU, h⟩ := FiberBundle.exists_contMDiffOn_extend I E (k := ∞) v
    obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      (interior_mem_nhds.mpr hU)
    exact ⟨(ψ : M → ℝ) • FiberBundle.extend E v,
      ψ.contMDiff.contMDiffOn.smul_section_of_tsupport isOpen_interior hψ
        (h.mono interior_subset), by simp⟩
  refine (CovariantDerivative.isMetricCompatible_iff (M := M) (V := TangentSpace I) cov).2 ?_
  intro x X Y Z _ hY hZ
  obtain ⟨Y', hY', hYx⟩ := he (Y x)
  obtain ⟨Z', hZ', hZx⟩ := he (Z x)
  have h := cov.derivMetricTensor_apply (M := M) (V := TangentSpace I) (X := X) x
    ((hY' x).mdifferentiableAt (by simp)) ((hZ' x).mdifferentiableAt (by simp))
  have h' := cov.derivMetricTensor_apply (M := M) (V := TangentSpace I) (X := X)
    (σ := Y) (τ := Z) x hY hZ
  dsimp only at h h' ⊢
  rw [hmet Y' Z' hY' hZ', hYx, hZx] at h
  linear_combination h - h'

private theorem frame_tests (hmet : IsMetricCompatible cov) (hb : CMDiff ∞ b)
    (hσ : ∀ i, CMDiff ∞ (T% (σ i))) {q : N} (hf : ∀ i, CMDiffAt ∞ (f i) q)
    (hexp : ∀ᶠ y in 𝓝 q, V y = ∑ i, f i y • σ i (b y)) :
    IsConnectorAt cov V q (frameMap (J := J) cov b σ f q) := by
  intro ξ W hW
  have hb' := (hb q).mdifferentiableAt (by simp)
  have hd (i : ι) : MDiffAt (fun x ↦ inner ℝ (σ i x) (W x)) (b q) :=
    MDifferentiableAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := id)
      (v := σ i) (w := W) ((hσ i (b q)).mdifferentiableAt (by simp)) hW
  refine pairing_rule ξ (fun i ↦ (hf i).mdifferentiableAt (by simp)) hexp
    (fun y ↦ W (b y)) _ (fun i ↦ (hd i).comp q hb') fun i ↦ ?_
  apply (mvfderiv_comp_apply q (hd i) hb' ξ).trans
  simpa using (metric_rule hmet).mvfderiv_inner_eq (FiberBundle.extend E (mfderiv J I b q ξ))
    ((hσ i (b q)).mdifferentiableAt (by simp)) hW

end Frames

section Smooth

variable [IsManifold J ∞ N] {b : N → M}
  {ι : Type*} [Fintype ι] {σ : ι → ∀ x : M, TangentSpace I x} {f : ι → N → ℝ}
  {cov : CovariantDerivative I E (TangentSpace I (M := M))}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem dbase_smooth (hb : CMDiff ∞ b) {X : ∀ y : N, TangentSpace J y} {q : N}
    (hX : CMDiffAt ∞ (T% X) q) :
    ContMDiffAt J I.tangent ∞ (fun y ↦ (⟨b y, mfderiv J I b y (X y)⟩ : TangentBundle I M)) q :=
  (hb.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp q hX

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem cov_smooth (hb : CMDiff ∞ b) (Y : ∀ x : M, TangentSpace I x)
    (hY : CMDiff ∞ (T% Y)) (X : Cₛ^∞⟮J; F, TangentSpace J (M := N)⟯) {q : N} :
    ContMDiffAt J I.tangent ∞ (fun y ↦ (⟨b y, cov Y (b y) (mfderiv J I b y (X y))⟩ :
      TangentBundle I M)) q := by
  have hc := CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := ∞)
  have hY' : CMDiff[univ] (∞ + 1) (T% Y) := by simpa using hY.contMDiffOn (s := univ)
  exact ContMDiffAt.clm_bundle_apply (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I)
    (F₁ := E) (F₂ := E) (b := b) (ϕ := fun y ↦ cov Y (b y))
    (v := fun y ↦ mfderiv J I b y (X y))
    ((contMDiffOn_univ.mp (hc.contMDiff hY')).contMDiffAt.comp q (hb q))
    (dbase_smooth hb (X.contMDiff q))

-- Smoothness against arbitrary smooth vectors along the base map, by the local formula.
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem smooth_frame_pair (hb : CMDiff ∞ b) (hσ : ∀ i, CMDiff ∞ (T% (σ i)))
    {q : N} (hf : ∀ i, CMDiffAt ∞ (f i) q) (X : Cₛ^∞⟮J; F, TangentSpace J (M := N)⟯)
    (W : ∀ y, TangentSpace I (b y))
    (hW : ∀ (Z : ∀ y, TangentSpace I (b y)),
      ContMDiffAt J I.tangent ∞ (fun y ↦ (⟨b y, Z y⟩ : TangentBundle I M)) q →
      CMDiffAt ∞ (fun y ↦ inner ℝ (Z y) (W y)) q) :
    CMDiffAt ∞ (fun y ↦ inner ℝ (frameMap cov b σ f y (X y)) (W y)) q := by
  simp only [frameMap_apply, sum_inner, inner_add_left, real_inner_smul_left]
  refine ContMDiffAt.sum fun i _ ↦ ContMDiffAt.add ?_ ?_
  · exact ((hf i).mvfderiv (X.contMDiff q) (by simp)).mul
      (hW (fun y ↦ σ i (b y)) ((hσ i (b q)).comp q (hb q)))
  · exact (hf i).mul (hW _ (cov_smooth (cov := cov) hb _ (hσ i) X))

private theorem smooth_frame_metric (hb : CMDiff ∞ b) (hσ : ∀ i, CMDiff ∞ (T% (σ i)))
    {q : N} (hf : ∀ i, CMDiffAt ∞ (f i) q) (X Y : Cₛ^∞⟮J; F, TangentSpace J (M := N)⟯) :
    CMDiffAt ∞ (fun y ↦ inner ℝ (frameMap cov b σ f y (X y)) (frameMap cov b σ f y (Y y))) q := by
  refine smooth_frame_pair hb hσ hf X _ fun Z hZ ↦ ?_
  refine (smooth_frame_pair (cov := cov) hb hσ hf Y Z ?_).congr_of_eventuallyEq
    (.of_forall fun y ↦ real_inner_comm _ _)
  intro U hU
  exact ContMDiffAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := b)
    (v := U) (w := Z) hU hZ

end Smooth

section Local

variable [FiniteDimensional ℝ E] [T2Space M] {b : N → M} {V : ∀ y, TangentSpace I (b y)}

-- Read the fiber velocity in a trivialization. Vanishing of the projection and all
-- fiber coordinate derivatives gives zero velocity in the total space.
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem zero_of_coords {q : N} (ξ : TangentSpace J q) (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)))
    (hinj : Function.Injective (mfderiv J I.tangent
      (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)) q))
    (hb0 : mfderiv J I b q ξ = 0)
    (h0 : ∀ i, mvfderiv J (fun y ↦ (Module.finBasis ℝ E).repr
      ((trivializationAt E (TangentSpace I) (b q)) ⟨b y, V y⟩).2 i) q ξ = 0) : ξ = 0 := by
  let e := trivializationAt E (TangentSpace I) (b q)
  let j (y : N) : TangentBundle I M := ⟨b y, V y⟩
  let g (y : N) := (e (j y)).2
  have hg : MDiffAt g q := (contMDiffAt_totalSpace_iff.mp (hv q)).2.mdifferentiableAt (by simp)
  have hg0 : mvfderiv J g q ξ = 0 := by
    apply (Module.finBasis ℝ E).repr.injective
    ext i
    let L := ((Module.finBasis ℝ E).coord i).toContinuousLinearMap
    have hc := mvfderiv_comp_apply q (L.differentiableAt.mdifferentiableAt (x := g q)) hg ξ
    rw [mvfderiv_eq_fderiv, L.hasFDerivAt.fderiv] at hc
    rw [map_zero, Finsupp.zero_apply]
    exact hc.symm.trans (h0 i)
  have hp := ((hb q).mdifferentiableAt (by simp)).prodMk hg
  have h0' : mfderiv J (I.prod 𝓘(ℝ, E)) (fun y ↦ (b y, g y)) q ξ = 0 := by
    rw [mfderiv_prodMk ((hb q).mdifferentiableAt (by simp)) hg]
    exact Prod.ext hb0 hg0
  have he : b q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hloc : j =ᶠ[𝓝 q] e.toOpenPartialHomeomorph.symm ∘ (fun y ↦ (b y, g y)) := by
    filter_upwards [(hb q).continuousAt.eventually (e.open_baseSet.eventually_mem he)] with y hy
    have hs : j y ∈ e.source := e.mem_source.mpr hy
    have hp' : (b y, g y) = e (j y) := Prod.ext (e.proj_toFun _ hs).symm rfl
    rw [Function.comp_apply, hp']
    exact (e.left_inv hs).symm
  have hi := (e.contMDiffAt_symm (IB := I) (n := ∞) (x := (b q, g q))
    (e.mem_target.mpr he)).mdifferentiableAt (by simp)
  apply hinj
  change mfderiv J I.tangent j q ξ = _
  rw [hloc.mfderiv_eq, mfderiv_comp q hi hp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h0', map_zero, map_zero, map_zero]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem local_expansion (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M))) (q : N)
    (hinj : Function.Injective (mfderiv J I.tangent
      (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)) q)) :
    ∃ (σ : Fin (Module.finrank ℝ E) → ∀ x : M, TangentSpace I x)
      (f : Fin (Module.finrank ℝ E) → N → ℝ),
      (∀ i, CMDiff ∞ (T% (σ i))) ∧ LinearIndependent ℝ (fun i ↦ σ i (b q)) ∧
      (∀ ξ : TangentSpace J q, mfderiv J I b q ξ = 0 → (∀ i, mvfderiv J (f i) q ξ = 0) →
        ξ = 0) ∧ ∀ᶠ y in 𝓝 q, (∀ i, CMDiffAt ∞ (f i) y) ∧ V y = ∑ i, f i y • σ i (b y) := by
  let e := trivializationAt E (TangentSpace I) (b q)
  let B := Module.finBasis ℝ E
  have he : b q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (b q)).mem_iff.mp
    (e.open_baseSet.mem_nhds he)
  let σ := fun i ↦ (ψ : M → ℝ) • e.localFrame B i
  let f := fun i (y : N) ↦ B.repr (e ⟨b y, V y⟩).2 i
  refine ⟨σ, f, fun i ↦ ψ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hψ
    (e.contMDiffOn_localFrame_baseSet ∞ B i), ?_, fun ξ ↦ zero_of_coords ξ hb hv hinj, ?_⟩
  · simpa [σ] using (e.isLocalFrameOn_localFrame_baseSet I ∞ B).linearIndependent he
  filter_upwards [(hb q).continuousAt.eventually (e.open_baseSet.eventually_mem he),
    (hb q).continuousAt.eventually ψ.eventuallyEq_one] with y hy hyψ
  constructor
  · intro i
    exact ((B.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp y
      (((e.contMDiffAt (IB := I) (n := ∞) (e.mem_source.mpr hy)).comp y (hv y)).snd))
  · change ψ (b y) = 1 at hyψ
    have h := B.sum_repr (e ⟨b y, V y⟩).2
    apply (e.linearEquivAt ℝ (b y) hy).injective
    rw [map_sum, e.linearEquivAt_apply]
    refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    change f i y • B i = (e.linearEquivAt ℝ (b y) hy)
      (f i y • (ψ (b y) • e.localFrame B i (b y)))
    rw [hyψ, one_smul, map_smul, e.localFrame_apply_of_mem_baseSet B hy]
    simp [Trivialization.basisAt, hy]

end Local

section Form

variable [IsManifold J ∞ N] [FiniteDimensional ℝ F]

-- Read a covector in a tangent trivialization by testing on the corresponding local frame.
private theorem smooth_form (a : ∀ y : N, TangentSpace J y →L[ℝ] ℝ)
    (h : ∀ (q : N) (X : ∀ y : N, TangentSpace J y), CMDiffAt ∞ (T% X) q →
      CMDiffAt ∞ (fun y ↦ a y (X y)) q) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun z ↦ TangentSpace J z →L[ℝ] ℝ) y (a y)) := by
  intro q
  let e := trivializationAt F (TangentSpace J) q
  let B := Module.finBasis ℝ F
  have he : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let L := fun i ↦ (B.coord i).toContinuousLinearMap
  have hs : CMDiffAt ∞ (fun y ↦ ∑ i, a y (e.localFrame B i y) • L i) q :=
    ContMDiffAt.sum fun i _ ↦ (h q _ ((e.contMDiffOn_localFrame_baseSet ∞ B i).contMDiffAt
      (e.open_baseSet.mem_nhds he))).smul contMDiffAt_const
  rw [contMDiffAt_hom_bundle (E₁ := TangentSpace J (M := N)) (E₂ := Trivial N ℝ)
    (F₁ := F) (F₂ := ℝ)]
  refine ⟨contMDiffAt_id, hs.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds he] with y hy
  ext v
  change ContinuousLinearMap.inCoordinates F (TangentSpace J) ℝ (Trivial N ℝ) q y q y (a y) v = _
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply, smul_eq_mul]
  rw [e.symmL_apply hy, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp)]
  change a y (e.symm y v) = _
  rw [← e.linearEquivAt_symm_apply (R := ℝ) y hy]
  conv_lhs => rw [← B.sum_repr v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm, e.localFrame_apply_of_mem_baseSet B hy]
  rfl

private theorem exists_form {b : N → M} {V : ∀ y, TangentSpace I (b y)} (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M))) :
    ∃ α : Cₛ^∞⟮J; F →L[ℝ] ℝ, fun y : N ↦ TangentSpace J y →L[ℝ] ℝ⟯,
      ∀ y ξ, α y ξ = inner ℝ (V y) (mfderiv J I b y ξ) := by
  let a := fun y ↦ (innerSL ℝ (V y)).comp (mfderiv J I b y)
  refine ⟨⟨a, smooth_form a ?_⟩, fun _ _ ↦ rfl⟩
  intro q X hX
  exact ContMDiffAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := b)
    (v := V) (w := fun y ↦ mfderiv J I b y (X y)) (hv q) (dbase_smooth hb hX)

end Form

section Construction

variable {b : N → M} {V : ∀ y, TangentSpace I (b y)}
  {cov : CovariantDerivative I E (TangentSpace I (M := M))}

private theorem orthogonal {ι : Type*} [Fintype ι] {σ : ι → ∀ x : M, TangentSpace I x}
    {f : ι → N → ℝ} (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)))
    (hunit : ∀ y, ‖V y‖ = 1) (hσ : ∀ i, CMDiff ∞ (T% (σ i))) {q : N}
    (hf : ∀ i, CMDiffAt ∞ (f i) q) (hexp : ∀ᶠ y in 𝓝 q, V y = ∑ i, f i y • σ i (b y))
    (ht : IsConnectorAt cov V q (frameMap (J := J) cov b σ f q)) (ξ : TangentSpace J q) :
    inner ℝ (frameMap cov b σ f q ξ) (V q) = 0 := by
  have hw (i : ι) : MDiffAt (fun y ↦ inner ℝ (σ i (b y)) (V y)) q := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    exact ContMDiffAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := b)
      (v := fun y ↦ σ i (b y)) (w := V) ((hσ i (b q)).comp q (hb q)) (hv q)
  have hsum := pairing_rule (cov := cov) ξ (fun i ↦ (hf i).mdifferentiableAt (by simp)) hexp V
    (frameMap cov b σ f q ξ) hw (by
      intro i
      have he : (fun y ↦ inner ℝ (σ i (b y)) (V y)) = fun y ↦ inner ℝ (V y) (σ i (b y)) :=
        funext fun _ ↦ real_inner_comm _ _
      rw [he, ht ξ _ ((hσ i _).mdifferentiableAt (by simp)), add_comm,
        real_inner_comm (V q), real_inner_comm (frameMap cov b σ f q ξ)])
  have hu : (fun y ↦ inner ℝ (V y) (V y)) = fun _ ↦ (1 : ℝ) := by
    funext y
    simp [hunit]
  rw [hu, mvfderiv_const, zero_apply, real_inner_comm (frameMap cov b σ f q ξ)] at hsum
  linarith

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [IsManifold J ∞ N] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

private theorem exists_connection (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)))
    (hinj : ∀ q, Function.Injective (mfderiv J I.tangent
      (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)) q))
    (hunit : ∀ y, ‖V y‖ = 1) (hmet : IsMetricCompatible cov) :
    ∃ K : ∀ y, TangentSpace J y →L[ℝ] TangentSpace I (b y),
      (∀ q, IsConnectorAt cov V q (K q)) ∧ (∀ q ξ, inner ℝ (K q ξ) (V q) = 0) ∧
      (∀ q ξ, mfderiv J I b q ξ = 0 → K q ξ = 0 → ξ = 0) ∧
      ∀ X Y : Cₛ^∞⟮J; F, TangentSpace J (M := N)⟯,
        CMDiff ∞ (fun y ↦ inner ℝ (K y (X y)) (K y (Y y))) := by
  choose σ f hσ hli hzero hl using fun q ↦ local_expansion hb hv q (hinj q)
  let K := fun q ↦ frameMap (J := J) cov b (σ q) (f q) q
  have ht (q : N) : IsConnectorAt cov V q (K q) :=
    frame_tests hmet hb (hσ q) (hl q).self_of_nhds.1 ((hl q).mono fun _ h ↦ h.2)
  refine ⟨K, ht, fun q ↦ orthogonal hb hv hunit (hσ q) (hl q).self_of_nhds.1
    ((hl q).mono fun _ h ↦ h.2) (ht q), ?_, ?_⟩
  · intro q ξ hξ hK
    apply hzero q ξ hξ
    apply Fintype.linearIndependent_iff.mp (hli q)
    simpa only [K, frameMap_apply, hξ, map_zero, smul_zero, add_zero] using hK
  · intro X Y q
    have hpair := smooth_frame_metric (cov := cov) hb (hσ q) (hl q).self_of_nhds.1 X Y
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [(hl q).eventually_nhds] with y hy
    have he : K y = frameMap (J := J) cov b (σ q) (f q) y :=
      (ht y).unique (frame_tests hmet hb (hσ q) hy.self_of_nhds.1 (hy.mono fun _ h ↦ h.2))
    rw [he]

end Construction

section Sasaki

variable [IsManifold J ∞ N] {b : N → M}

private theorem exists_metric [FiniteDimensional ℝ F] [T2Space N] (hb : CMDiff ∞ b)
    (K : ∀ y, TangentSpace J y →L[ℝ] TangentSpace I (b y))
    (hsep : ∀ q ξ, mfderiv J I b q ξ = 0 → K q ξ = 0 → ξ = 0)
    (hs : ∀ X Y : Cₛ^∞⟮J; F, TangentSpace J (M := N)⟯,
      CMDiff ∞ (fun y ↦ inner ℝ (K y (X y)) (K y (Y y)))) :
    ∃ G : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y),
      ∀ y ξ η, G.inner y ξ η = inner ℝ (mfderiv J I b y ξ) (mfderiv J I b y η) +
        inner ℝ (K y ξ) (K y η) := by
  let g (y : N) : LinearMap.BilinForm ℝ (TangentSpace J y) :=
    (innerₗ (TangentSpace I (b y))).compl₁₂ (mfderiv J I b y).toLinearMap
        (mfderiv J I b y).toLinearMap +
      (innerₗ (TangentSpace I (b y))).compl₁₂ (K y).toLinearMap (K y).toLinearMap
  refine (exists_contMDiffRiemannianMetric_inner_eq_iff (I := J) (F := F) (n := ⊤) g).2
    ⟨fun y ξ η ↦ ?_, fun y ξ hξ ↦ ?_, fun X Y ↦ ?_⟩
  · exact congrArg₂ (· + ·) (real_inner_comm (mfderiv J I b y η) (mfderiv J I b y ξ))
      (real_inner_comm (K y η) (K y ξ))
  · change 0 < inner ℝ (mfderiv J I b y ξ) (mfderiv J I b y ξ) + inner ℝ (K y ξ) (K y ξ)
    by_cases h : mfderiv J I b y ξ = 0
    · have hk : K y ξ ≠ 0 := fun hk ↦ hξ (hsep y ξ h hk)
      exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.mpr hk)
    exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr h) real_inner_self_nonneg
  · intro q
    have hd : CMDiffAt ∞ (fun y ↦ inner ℝ (mfderiv J I b y (X y)) (mfderiv J I b y (Y y))) q :=
      ContMDiffAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := b)
        (v := fun y ↦ mfderiv J I b y (X y)) (w := fun y ↦ mfderiv J I b y (Y y))
        (dbase_smooth hb (X.contMDiff q)) (dbase_smooth hb (Y.contMDiff q))
    exact hd.add (hs X Y q)

omit [IsManifold J ∞ N] in
private theorem IsConnectorAt.along {V : ∀ y, TangentSpace I (b y)}
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    (hb : CMDiff ∞ b)
    (hv : ContMDiff J I.tangent ∞ (fun y ↦ (⟨b y, V y⟩ : TangentBundle I M)))
    {c : ℝ → N} {ξ : TangentSpace J (c 0)}
    {K : TangentSpace J (c 0) →L[ℝ] TangentSpace I (b (c 0))} (ht : IsConnectorAt cov V (c 0) K)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) J c 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ))
    {W : ∀ x : M, TangentSpace I x} (hW : MDiffAt (T% W) (b (c 0))) :
    HasDerivAt (fun t ↦ inner ℝ (V (c t)) (W (b (c t))))
      (inner ℝ (K ξ) (W (b (c 0))) + inner ℝ (V (c 0))
        (cov W (b (c 0)) (mfderiv J I b (c 0) ξ))) 0 := by
  have hd := MDifferentiableAt.inner_bundle (E := TangentSpace I (M := M)) (F := E) (b := b)
    (v := V) (w := fun y ↦ W (b y)) ((hv (c 0)).mdifferentiableAt (by simp))
      (hW.comp _ ((hb _).mdifferentiableAt (by simp)))
  rw [← ht ξ W hW, hasDerivAt_iff_hasFDerivAt]
  refine (hd.hasMFDerivAt.comp 0 hc).hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  change mvfderiv J (fun y ↦ inner ℝ (V y) (W (b y))) (c 0) ((show ℝ from t) • ξ) = _
  rw [map_smul]
  rfl

end Sasaki

end General

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

variable {E_SM : Type*} [NormedAddCommGroup E_SM] [NormedSpace ℝ E_SM]
    [FiniteDimensional ℝ E_SM] [CompleteSpace E_SM]
  {H_SM : Type*} [TopologicalSpace H_SM] {I_SM : ModelWithCorners ℝ E_SM H_SM}
  [ChartedSpace H_SM ↥(Manifold.unitTangentBundle I M)]
  [IsManifold I_SM ∞ ↥(Manifold.unitTangentBundle I M)]

/-- Projection `π : SM → M` from the unit tangent bundle to its base manifold. -/
def smProj : ↥(Manifold.unitTangentBundle I M) → M :=
  fun p ↦ (p : TangentBundle I M).proj

/-- The unit vector at a point of `SM`: the fiber component `v` of `(x, v) ∈ SM`. -/
def smVec (p : ↥(Manifold.unitTangentBundle I M)) :
    TangentSpace I (smProj p) :=
  (p : TangentBundle I M).snd

/-- Inclusion of the unit tangent bundle `SM` into the tangent bundle `TM`. -/
def smIncl : ↥(Manifold.unitTangentBundle I M) → TangentBundle I M :=
  Subtype.val

/-- Differential `dπ : T SM → TM` of the projection `π : SM → M`. -/
def smDProj (p : ↥(Manifold.unitTangentBundle I M)) :
    TangentSpace I_SM p →L[ℝ] TangentSpace I (smProj p) :=
  mfderiv I_SM I smProj p

/-- **Canonical contact structure on the unit tangent bundle.** Let $(M,g)$ be a smooth
Riemannian manifold without boundary of dimension $n \ge 2$ (Hausdorff, the usual manifold
convention; Mathlib does not bundle Hausdorffness into `IsManifold`), with unit tangent bundle
$SM = \{(x,v) \in TM : |v|_g = 1\}$ (`Manifold.unitTangentBundle`), projection $\pi : SM \to M$
and Levi-Civita connection $\nabla$ (smooth, torsion-free and metric-compatible; existence and
uniqueness on smooth fields is `levi_civita_exists_unique`). Equip $SM$ with its canonical smooth
structure as an embedded submanifold of $TM$ (without boundary): the inclusion
$SM \hookrightarrow TM$ is a smooth immersion. Then for $(x,v) \in SM$, with
$d\pi_{(x,v)} : T_{(x,v)} SM \to T_x M$ the differential of $\pi$, there are a connection map
$\mathcal{K}_{(x,v)} : T_{(x,v)} SM \to \{w \in T_x M : g_x(w,v) = 0\}$, characterized by the weak
along-curve identity $\frac{d}{dt}|_{0}\, g(V(t), W(c(t))) = g(\mathcal{K}\xi, W) +
g(v, \nabla_{d\pi\xi} W)$ for every curve $t \mapsto (c(t), V(t))$ in $SM$ with velocity $\xi$
and every vector field $W$ differentiable at $c(0)$; the Sasaki metric
$G(\xi,\eta) = g(d\pi\xi, d\pi\eta) + g(K\xi, K\eta)$; and the Liouville form
$\alpha(\xi) = g(v, d\pi\xi)$.

Sources: G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999,
§1.3 (not read; unverified),
https://doi.org/10.1007/978-1-4612-1600-1; G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric
Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §3.6,
https://doi.org/10.1017/9781009039901. -/
@[no_expose] public def canonicalContactStructure
    [I.Boundaryless] [T2Space M] [I_SM.Boundaryless]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hι : ContMDiff I_SM I.tangent ∞ (smIncl (I := I) (M := M)))
    (hinj : ∀ p : ↥(Manifold.unitTangentBundle I M),
      Function.Injective (mfderiv I_SM I.tangent (smIncl (I := I) (M := M)) p))
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov) :
    {p : ((∀ p : ↥(Manifold.unitTangentBundle I M),
              TangentSpace I_SM p →L[ℝ] TangentSpace I (smProj p)) ×
            ContMDiffRiemannianMetric I_SM ∞ E_SM
              (fun p : ↥(Manifold.unitTangentBundle I M) ↦ TangentSpace I_SM p) ×
            Cₛ^∞⟮I_SM; E_SM →L[ℝ] ℝ,
              fun p : ↥(Manifold.unitTangentBundle I M) ↦
                TangentSpace I_SM p →L[ℝ] ℝ⟯) //
      let K := p.1
      let G := p.2.1
      let α := p.2.2
      (∀ (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace I_SM q),
        inner ℝ (K q ξ) (smVec q) = 0) ∧
      (∀ (c : ℝ → ↥(Manifold.unitTangentBundle I M))
        (ξ : TangentSpace I_SM (c 0))
        (W : ∀ x : M, TangentSpace I x),
        HasMFDerivAt 𝓘(ℝ, ℝ) I_SM c 0
          (ContinuousLinearMap.toSpanSingleton ℝ ξ) →
        MDiffAt (T% W) (smProj (c 0)) →
        HasDerivAt
          (fun t : ℝ ↦ inner ℝ (c t : TangentBundle I M).snd (W (smProj (c t))))
          (inner ℝ (K (c 0) ξ) (W (smProj (c 0))) +
            inner ℝ (smVec (c 0))
              (cov W (smProj (c 0)) (smDProj (c 0) ξ))) 0) ∧
      (∀ (q : ↥(Manifold.unitTangentBundle I M))
        (ξ η : TangentSpace I_SM q),
        G.inner q ξ η =
          inner ℝ (smDProj q ξ) (smDProj q η) +
            inner ℝ (K q ξ) (K q η)) ∧
      (∀ (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace I_SM q),
        α q ξ = inner ℝ (smVec q) (smDProj q ξ))} := by
  -- Retain the geometric hypotheses of the statement when specializing the general construction.
  have _ := hdim
  have _ := htor
  have _ := (inferInstance : I.Boundaryless)
  have _ := (inferInstance : I_SM.Boundaryless)
  apply Classical.choice
  -- The immersion forces finite dimension at every point, but the bundle can be empty.
  rcases isEmpty_or_nonempty ↥(Manifold.unitTangentBundle I M) with hempty | hp
  · let G : ContMDiffRiemannianMetric I_SM ∞ E_SM
        (fun q : ↥(Manifold.unitTangentBundle I M) ↦ TangentSpace I_SM q) :=
      { inner := 0
        symm := fun q ↦ isEmptyElim q
        pos := fun q ↦ isEmptyElim q
        isVonNBounded := fun q ↦ isEmptyElim q
        contMDiff := fun q ↦ isEmptyElim q }
    exact ⟨⟨(0, G, 0), fun q ↦ isEmptyElim q, fun c ↦ isEmptyElim (c 0),
      fun q ↦ isEmptyElim q, fun q ↦ isEmptyElim q⟩⟩
  let p := Classical.choice hp
  have : FiniteDimensional ℝ E_SM :=
    FiniteDimensional.of_injective (mfderiv I_SM I.tangent smIncl p).toLinearMap (hinj p)
  have hb : ContMDiff I_SM I ∞ (smProj (I := I) (M := M)) :=
    fun q ↦ (contMDiffAt_totalSpace_iff.mp (hι q)).1
  obtain ⟨K, ht, hk, hsep, hs⟩ := exists_connection (V := smVec) hb hι hinj
    (fun y ↦ y.property) hmet
  obtain ⟨G, hG⟩ := exists_metric hb K hsep hs
  obtain ⟨α, hα⟩ := exists_form (V := smVec) hb hι
  exact ⟨⟨(K, G, α), hk, fun c ξ W hc hW ↦ IsConnectorAt.along hb hι (ht (c 0)) hc hW, hG, hα⟩⟩

end

end MathlibExt.Geometry.CanonicalContactUnitTangentWanted
