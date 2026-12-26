/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Orientation

import MathlibExt.Geometry.Manifold.IsManifold.InteriorBoundaryManifold
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathlibExt.Geometry.Manifold.VectorBundle.FrameTrivialization
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The outward-first orientation field on the boundary

An ambient orientation induces a smooth orientation of the boundary by placing an outward
vector before an ordered tangent basis. The construction also records the sign of an
oriented boundary point when the ambient dimension is one.
-/

@[expose] public section

namespace MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted

open scoped Manifold ContDiff Topology

open IsManifold

/-- An orientation field is smooth when, in a smooth local frame near each point, it is
one fixed sign of the frame's orientation. The sign is retained also in dimension zero. -/
def IsSmoothOrientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (d : ℕ) (o : (p : M) → Orientation ℝ (TangentSpace I p) (Fin d)) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ s : Fin d → (q : M) → TangentSpace I q,
    ∃ hs : IsLocalFrameOn I E ∞ s U,
    ∃ positive : Bool, ∀ (q : M) (hq : q ∈ U),
      o q = if positive then (hs.toBasisAt hq).orientation
        else -(hs.toBasisAt hq).orientation

/-- The sign of an ordered basis relative to an orientation, including an empty basis. -/
noncomputable def basisSign
    {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (o : Orientation ℝ V (Fin d)) : ℤ := by
  classical
  exact if b.orientation = o then 1 else -1

/-- The differential of the inward coordinate `t ≥ 0` in a half-space chart.
Mathlib's constrained coordinate is the first coordinate. -/
noncomputable def inwardDifferential
    {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))) (p : M) :
    TangentSpace (𝓡∂ (k + 1)) p →L[ℝ] ℝ :=
  mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ)
    (fun q : M => (c q).val 0) p

/-- Outward transversality of a tangent vector `v` at a boundary point `p`: `dt(v) < 0`, where `t`
is the first, nonnegative coordinate of the preferred inward half-space chart at `p`. -/
noncomputable def IsOutward
    {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    (p : (𝓡∂ (k + 1)).boundary M) (v : TangentSpace (𝓡∂ (k + 1)) p.val) : Prop :=
  inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) p.val v < 0

open Bundle Filter Function Module Set
open scoped Bundle

private abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Charts

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
private theorem inward_eq_proj {p : M} {c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))}
    (hc : c ∈ maximalAtlas (𝓡∂ (k + 1)) 1 M) (hp : p ∈ c.source) :
    inwardDifferential c p = (EuclideanSpace.proj 0 : Coord (k + 1) →L[ℝ] ℝ).comp
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Coord (k + 1)) (c.extend (𝓡∂ (k + 1))) p) := by
  let prj : Coord (k + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (prj.hasFDerivAt.hasMFDerivAt.comp p
    (c.mdifferentiableAt_extend hc hp).hasMFDerivAt).mfderiv

private theorem outward_iff_coord (p : (𝓡∂ (k + 1)).boundary M)
    (v : TangentSpace (𝓡∂ (k + 1)) p.val) :
    IsOutward p v ↔ (EuclideanSpace.proj 0 : Coord (k + 1) →L[ℝ] ℝ) v < 0 := by
  rw [IsOutward, inward_eq_proj (chart_mem_maximalAtlas _) (mem_chart_source _ _)]
  have h := mfderiv_extChartAt_self (I := 𝓡∂ (k + 1)) (x := p.val)
  change mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Coord (k + 1))
    ((chartAt (EuclideanHalfSpace (k + 1)) p.val).extend (𝓡∂ (k + 1))) p.val = _ at h
  rw [h]
  rfl

/-- If `inwardDifferential c p.val v ≥ 0` for a chart `c` of the `C¹` maximal atlas whose
source contains `p.val`, then the same holds for the preferred chart at `p.val`. -/
private theorem pref_nonneg {p : (𝓡∂ (k + 1)).boundary M}
    {c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))}
    (hc : c ∈ maximalAtlas (𝓡∂ (k + 1)) 1 M) (hp : p.val ∈ c.source)
    (v : TangentSpace (𝓡∂ (k + 1)) p.val) (hv : 0 ≤ inwardDifferential c p.val v) :
    0 ≤ inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) p.val v := by
  let I := 𝓡∂ (k + 1)
  let e := c.extend I
  let x := e p.val
  let prj : Coord (k + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let t : M → ℝ := prj ∘ extChartAt I p.val
  have hsrc : p.val ∈ e.source := by simpa [e] using hp
  have hx : x ∈ e.target := e.map_source hsrc
  have hinv : e.symm x = p.val := e.left_inv hsrc
  let D : Coord (k + 1) →L[ℝ] Coord (k + 1) := mfderiv I 𝓘(ℝ, Coord (k + 1)) e p.val
  let C := mfderivWithin 𝓘(ℝ, Coord (k + 1)) I e.symm (range I) x
  have hCv : C (D v) = v :=
    DFunLike.congr_fun (mfderivWithin_extend_symm_comp_mfderiv_extend' hc hp) v
  have ht : MDifferentiableAt I 𝓘(ℝ) t (e.symm x) := by
    rw [hinv]
    exact prj.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp _
      (mdifferentiableAt_extChartAt (mem_chart_source _ _))
  have hd := (ht.hasMFDerivAt.comp_hasMFDerivWithinAt x
    (mdifferentiableWithinAt_extend_symm hc hx).hasMFDerivWithinAt).hasFDerivWithinAt
  have hmin : IsLocalMinOn (t ∘ e.symm) (range I) x := by
    apply Eventually.of_forall
    intro z
    change (extChartAt I p.val (e.symm x)) 0 ≤ (extChartAt I p.val (e.symm z)) 0
    rw [hinv, EuclideanHalfSpace.extChartAt_apply_zero_of_isBoundaryPoint
      (mem_chart_source _ _) p.property]
    exact (chartAt (EuclideanHalfSpace (k + 1)) p.val (e.symm z)).property
  have hcone : D v ∈ posTangentConeAt (range I) x := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with r hr
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ x 0 + r * D v 0
    exact add_nonneg (c p.val).property (mul_nonneg hr.le (by rwa [inward_eq_proj hc hp] at hv))
  have hn := hmin.hasFDerivWithinAt_nonneg hd hcone
  change (0 : ℝ) ≤ mfderiv I 𝓘(ℝ) t (e.symm x) (C (D v)) at hn
  rwa [hCv, hinv] at hn

end Charts

section LinearAlgebra

variable {k : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private theorem extend_basis [FiniteDimensional ℝ W] (hd : finrank ℝ W = k + 1)
    (F : V →ₗ[ℝ] W) (hF : Injective F) (L : W →ₗ[ℝ] ℝ) (hker : LinearMap.range F = L.ker)
    (w : Basis (Fin k) ℝ V) (v : W) (hv : L v < 0) :
    ∃ b : Basis (Fin (k + 1)) ℝ W, ⇑b = Fin.cons v (fun i => F (w i)) := by
  have hli : LinearIndependent ℝ (Fin.cons v fun i => F (w i)) := by
    apply linearIndependent_finCons.mpr
    refine ⟨w.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hF), fun h => hv.ne ?_⟩
    apply (show Submodule.span ℝ (range fun i => F (w i)) ≤ L.ker from ?_) h
    rw [← hker, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, rfl⟩
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge,
    Basis.coe_mk _ _⟩

private theorem extended_orientation_iff (F : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ)
    (hker : LinearMap.range F = L.ker) {w w' : Basis (Fin k) ℝ V} {v v' : W}
    (hv : L v < 0) (hv' : L v' < 0) {b b' : Basis (Fin (k + 1)) ℝ W}
    (hb : ⇑b = Fin.cons v (fun i => F (w i))) (hb' : ⇑b' = Fin.cons v' (fun i => F (w' i))) :
    b.orientation = b'.orientation ↔ w.orientation = w'.orientation := by
  classical
  have hz : b 0 = v := congrFun hb 0
  have hs (i : Fin k) : b i.succ = F (w i) := congrFun hb i.succ
  have hz' : b' 0 = v' := congrFun hb' 0
  have hs' (i : Fin k) : b' i.succ = F (w' i) := congrFun hb' i.succ
  have hLF (x : V) : L (F x) = 0 := (hker ▸ (LinearMap.mem_range_self F x) : F x ∈ L.ker)
  have hL : L = L v • b.coord 0 := by
    apply b.ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change L (b 0) = L v * b.repr (b 0) 0
      simp [← hz]
    · change L (b i.succ) = L v * b.repr (b i.succ) 0
      rw [Basis.repr_self_apply, ite_eq_right (Fin.succ_ne_zero i), mul_zero, hs, hLF]
  have hcoord (i : Fin k) : (b.coord i.succ).comp F = w.coord i := by
    apply w.ext
    intro j
    simp [Basis.coord_apply, ← hs, Finsupp.single_apply]
  let A := b.toMatrix b'
  have h00 : A 0 0 = L v' / L v := by
    apply (eq_div_iff hv.ne).mpr
    have h := DFunLike.congr_fun hL v'
    simpa [A, Basis.toMatrix_apply, Basis.coord_apply, hz', mul_comm] using h.symm
  have hrow (j : Fin k) : A 0 j.succ = 0 := by
    have h := DFunLike.congr_fun hL (F (w' j))
    change L (F (w' j)) = L v * _ at h
    rw [hLF] at h
    simpa [A, Basis.toMatrix_apply, hs'] using (mul_eq_zero.mp h.symm).resolve_left hv.ne
  have hminor : A.submatrix Fin.succ Fin.succ = w.toMatrix w' := by
    ext i j
    simpa [A, Basis.toMatrix_apply, hs', Basis.coord_apply] using
      DFunLike.congr_fun (hcoord i) (w' j)
  rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos]
  change 0 < A.det ↔ 0 < (w.toMatrix w').det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simpa [hrow, h00, hminor] using (mul_pos_iff_of_pos_left (div_pos_of_neg_of_neg hv' hv) :
    0 < (L v' / L v) * (w.toMatrix w').det ↔ _)

private theorem sign_injective (w : Basis (Fin k) ℝ V) : Injective (basisSign w) := by
  classical
  intro a b h
  rcases w.orientation_eq_or_eq_neg a with rfl | rfl <;>
    rcases w.orientation_eq_or_eq_neg b with rfl | rfl <;>
    simp_all [basisSign, Module.Ray.ne_neg_self]

end LinearAlgebra

open scoped Classical in
private theorem sign_transport {k : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (w w' : Basis (Fin k) ℝ V)
    (b b' : Basis (Fin (k + 1)) ℝ W) (o : Orientation ℝ W (Fin (k + 1)))
    (h : b.orientation = b'.orientation ↔ w.orientation = w'.orientation) :
    basisSign w' (if b.orientation = o then w.orientation else -w.orientation) =
      basisSign b' o := by
  classical
  have he : w'.orientation = w.orientation ↔ b'.orientation = b.orientation := by
    exact ⟨fun hw => (h.mpr hw.symm).symm, fun hb => (h.mp hb.symm).symm⟩
  by_cases hp : b.orientation = o
  · subst o
    simp [basisSign, he]
  · have hn := (b.orientation_ne_iff_eq_neg o).mp (Ne.symm hp)
    rw [ite_eq_right hp, hn]
    simp only [basisSign, ← w.orientation_ne_iff_eq_neg,
      ← b.orientation_ne_iff_eq_neg, not_congr he]

private abbrev Boundary (k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] : Type _ := (𝓡∂ (k + 1)).boundary M

section Fields

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
local notation "𝓗" => 𝓡∂ (k + 1)
local notation "J" => 𝓡 k
local notation "B" => Boundary k M
variable [ChartedSpace (EuclideanSpace ℝ (Fin k)) ((𝓡∂ (k + 1)).boundary M)]
  [IsManifold (𝓡 k) ∞ ((𝓡∂ (k + 1)).boundary M)]

private noncomputable abbrev inclusionD (p : B) := mfderiv J 𝓗 (Subtype.val : B → M) p

private def Agrees (o : (x : M) → Orientation ℝ (TangentSpace 𝓗 x) (Fin (k + 1)))
    (p : B) (a : Orientation ℝ (TangentSpace J p) (Fin k)) : Prop :=
  ∀ (w : Basis (Fin k) ℝ (TangentSpace J p)) (v : TangentSpace 𝓗 p.val), IsOutward p v →
    ∃ b : Basis (Fin (k + 1)) ℝ (TangentSpace 𝓗 p.val),
      ⇑b = Fin.cons v (fun i => inclusionD p (w i)) ∧ basisSign w a = basisSign b (o p.val)

omit [IsManifold (𝓡 k) ∞ ((𝓡∂ (k + 1)).boundary M)] in
private theorem point_orientation (o : (x : M) → Orientation ℝ (TangentSpace 𝓗 x) (Fin (k + 1)))
    (p : B) (hF : Injective (inclusionD p))
    (hK : LinearMap.range (inclusionD p).toLinearMap =
      LinearMap.ker (inwardDifferential (chartAt _ p.val) p.val).toLinearMap) :
    ∃! a, Agrees o p a := by
  classical
  let w : Basis (Fin k) ℝ (TangentSpace J p) := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let v : TangentSpace 𝓗 p.val := EuclideanSpace.single 0 (-1 : ℝ)
  have hv : IsOutward p v := (outward_iff_coord _ _).mpr (by simp [v])
  let F := (inclusionD p).toLinearMap
  let L := (inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) p.val).toLinearMap
  have hd : finrank ℝ (TangentSpace 𝓗 p.val) = k + 1 := finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := extend_basis hd F hF L hK w v hv
  let a := if b.orientation = o p.val then w.orientation else -w.orientation
  have ha : Agrees o p a := by
    intro w' v' hv'
    obtain ⟨b', hb'⟩ := extend_basis hd F hF L hK w' v' hv'
    exact ⟨b', hb', sign_transport w w' b b' _ (extended_orientation_iff F L hK hv hv' hb hb')⟩
  refine ⟨a, ha, fun a' ha' => sign_injective w ?_⟩
  obtain ⟨b₁, hb₁, h₁⟩ := ha' w v hv
  obtain ⟨b₂, hb₂, h₂⟩ := ha w v hv
  have he : b₁ = b₂ := DFunLike.ext' (hb₁.trans hb₂.symm)
  rw [h₁, h₂, he]

private theorem smooth_induced_orientation
    (o : (x : M) → Orientation ℝ (TangentSpace 𝓗 x) (Fin (k + 1)))
    (ho : IsSmoothOrientation 𝓗 M (k + 1) o)
    (hι : ContMDiff J 𝓗 ∞ (Subtype.val : B → M))
    (hc : ∀ (q p : B) (v : TangentSpace 𝓗 q.val),
      q.val ∈ (chartAt (EuclideanHalfSpace (k + 1)) p.val).source →
      (IsOutward q v ↔ inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) q.val v < 0))
    (ob : (q : B) → Orientation ℝ (TangentSpace J q) (Fin k))
    (ha : ∀ q, Agrees o q (ob q)) : IsSmoothOrientation J B k ob := by
  classical
  intro p
  obtain ⟨U, hU, hpU, s, hs, pos, hpos⟩ := ho p.val
  let b₀ := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
  let b₁ := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let e := trivializationAt (Coord (k + 1)) (TangentSpace 𝓗) p.val
  let d := trivializationAt (Coord k) (TangentSpace J) p
  let t := d.localFrame b₁
  have ht : IsLocalFrameOn J (Coord k) ∞ t d.baseSet := d.isLocalFrameOn_localFrame_baseSet J ∞ b₁
  let n : Coord (k + 1) := EuclideanSpace.single 0 (-1 : ℝ)
  let v (q : B) := e.symm q.val n
  have hv {q : B} (hq : q.val ∈ e.baseSet) : IsOutward q (v q) := by
    have hsrc : q.val ∈ (chartAt (EuclideanHalfSpace (k + 1)) p.val).source := hq
    apply (hc q p _ hsrc).mpr
    rw [inward_eq_proj (chart_mem_maximalAtlas _) hsrc]
    have htr := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ (k + 1)) hsrc
    change e.continuousLinearMapAt ℝ q.val = mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Coord (k + 1))
      ((chartAt (EuclideanHalfSpace (k + 1)) p.val).extend (𝓡∂ (k + 1))) q.val at htr
    rw [← htr]
    change (e.continuousLinearMapAt ℝ q.val (v q)) 0 < 0
    rw [e.continuousLinearMapAt_apply_of_mem ℝ hq]
    change (e ⟨q.val, e.symm q.val n⟩).2 0 < 0
    simp [hq, n]
  let a (q : B) : Fin (k + 1) → TangentSpace 𝓗 q.val :=
    Fin.cons (v q) (fun i => inclusionD q (t i q))
  let E := hs.trivialization hU b₀
  let D (q : B) := b₀.det (fun i => (E ⟨q.val, a q i⟩).2)
  have hpE : p.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hpd : p ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hcA (i : Fin (k + 1)) : ContinuousAt
      (fun q : B => (⟨q.val, a q i⟩ : TangentBundle 𝓗 M)) p := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := e.continuousOn_symm.continuousAt
          ((e.open_baseSet.prod isOpen_univ).mem_nhds (show (p.val, n) ∈ e.baseSet ×ˢ univ from
            ⟨hpE, trivial⟩))
      have hpair : ContinuousAt (fun q : B => (q.val, n)) p :=
        continuous_subtype_val.continuousAt.prodMk continuousAt_const
      exact h.comp_of_eq hpair rfl
    · exact (hι.continuous_tangentMap (by simp)).continuousAt.comp
        (ht.contMDiffAt d.open_baseSet hpd j).continuousAt
  have hcD : ContinuousAt D p := by
    apply (b₀.continuous_toMatrix.matrix_det).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    exact ((E.toOpenPartialHomeomorph.continuousAt (show (⟨p.val, a p i⟩ : TangentBundle 𝓗 M) ∈
      E.source from hpU)).comp_of_eq (hcA i) rfl).snd
  have hdet {q : B} (hUq : q.val ∈ U) {b : Basis (Fin (k + 1)) ℝ (TangentSpace 𝓗 q.val)}
      (hb : ⇑b = a q) : D q = (hs.toBasisAt hUq).det b := by
    apply congrArg Matrix.det
    ext i j
    change b₀.repr (∑ l, hs.coeff l q.val (a q j) • b₀ l) i = _
    rw [Basis.repr_sum_self, ← hb]
    simp [Basis.toMatrix_apply, IsLocalFrameOn.coeff, hUq]
  obtain ⟨bp, hbp, -⟩ := ha p (ht.toBasisAt hpd) (v p) (hv hpE)
  have hne : D p ≠ 0 := by
    rw [hdet hpU (b := bp) (by simpa [a] using hbp)]
    exact ((hs.toBasisAt hpU).isUnit_det bp).ne_zero
  have hsign : ∀ᶠ q in 𝓝 p, (0 < D q ↔ 0 < D p) := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · filter_upwards [hcD.eventually_lt continuousAt_const hh] with q hq
      simp [hq.not_gt, hh.not_gt]
    · filter_upwards [continuousAt_const.eventually_lt hcD hh] with q hq
      simp [hq, hh]
  have hgood : ∀ᶠ q : B in 𝓝 p, q ∈ d.baseSet ∧ q.val ∈ e.baseSet ∧ q.val ∈ U ∧
      (0 < D q ↔ 0 < D p) := by
    filter_upwards [d.open_baseSet.mem_nhds hpd,
      (e.open_baseSet.preimage continuous_subtype_val).mem_nhds hpE,
      (hU.preimage continuous_subtype_val).mem_nhds hpU, hsign] with q h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨V, hVgood, hV, hpV⟩ := mem_nhds_iff.mp hgood
  have ht' : IsLocalFrameOn J (Coord k) ∞ t V := ht.mono fun q hq => (hVgood hq).1
  let flag := decide ((0 < D p) ↔ pos = true)
  refine ⟨V, hV, hpV, t, ht', flag, fun q hq => ?_⟩
  obtain ⟨_, heq, hUq, hsq⟩ := hVgood hq
  let w := ht'.toBasisAt hq
  obtain ⟨b, hb, hsignq⟩ := ha q w (v q) (hv heq)
  have hDq := hdet hUq (b := b) (by simpa [w, a] using hb)
  have hcomp : b.orientation = (hs.toBasisAt hUq).orientation ↔ 0 < D p := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, ← hDq]
    exact hsq
  have hflag : b.orientation = o q ↔ flag = true := by
    rw [hpos q hUq]
    cases hp : pos <;> simp [flag, hp, ← (hs.toBasisAt hUq).orientation_ne_iff_eq_neg,
      ne_eq, hcomp]
  apply sign_injective w
  rw [hsignq]
  cases h : flag <;> simp [basisSign, hflag, h, Module.Ray.ne_neg_self, w]

end Fields

/-- **Outward-first orientation of a smooth boundary.** An oriented smooth real manifold of
positive dimension has a unique smooth boundary orientation: the sign of an ordered boundary
basis is the ambient sign after prepending any outward transverse vector. Outward means
`dt(v) < 0` in every inward half-space chart.

The dimension is written `k + 1`. When `k = 0`, the boundary basis is empty and `Fin.cons`
contains only the outward vector; `basisSign` still distinguishes the two signs of the point.
The manifold is Hausdorff and second countable. The smooth boundary structure is supplied
explicitly, with smooth inclusion whose differential identifies its tangent space with `ker dt`.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, §9.1 and Example 9.6;
L. Sadun, *Notes on Differential Forms*, chapter 2, §1, p. 13 (arXiv:1604.07862v1);
Tau Ceti differential-geometry roadmap, §5.1, outward-first convention. -/
@[nolint unusedArguments] -- `T2Space`, `SecondCountableTopology` keep the `Wanted` statement
theorem outward_first_boundary_orientation
    (k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) ((𝓡∂ (k + 1)).boundary M)]
    [IsManifold (𝓡 k) ∞ ((𝓡∂ (k + 1)).boundary M)]
    (o : (p : M) → Orientation ℝ (TangentSpace (𝓡∂ (k + 1)) p) (Fin (k + 1)))
    (h_orientation : IsSmoothOrientation (𝓡∂ (k + 1)) M (k + 1) o)
    (h_inclusion : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞
      (Subtype.val : ((𝓡∂ (k + 1)).boundary M) → M))
    (h_tangent : ∀ p : ((𝓡∂ (k + 1)).boundary M),
      Function.Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p) ∧
      ∀ c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1)),
        c ∈ maximalAtlas (𝓡∂ (k + 1)) ∞ M → p.val ∈ c.source →
        LinearMap.range (mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p).toLinearMap =
          LinearMap.ker (inwardDifferential c p.val).toLinearMap) :
    (∀ (p : ((𝓡∂ (k + 1)).boundary M))
        (v : TangentSpace (𝓡∂ (k + 1)) p.val)
        (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))),
      c ∈ maximalAtlas (𝓡∂ (k + 1)) ∞ M → p.val ∈ c.source →
      (IsOutward p v ↔ inwardDifferential c p.val v < 0)) ∧
    ∃! ob : (p : ((𝓡∂ (k + 1)).boundary M)) →
        Orientation ℝ (TangentSpace (𝓡 k) p) (Fin k),
      IsSmoothOrientation (𝓡 k) ((𝓡∂ (k + 1)).boundary M) k ob ∧
      ∀ (p : ((𝓡∂ (k + 1)).boundary M))
        (w : Module.Basis (Fin k) ℝ (TangentSpace (𝓡 k) p))
        (v : TangentSpace (𝓡∂ (k + 1)) p.val), IsOutward p v →
        ∃ b : Module.Basis (Fin (k + 1)) ℝ (TangentSpace (𝓡∂ (k + 1)) p.val),
          (fun i => b i) = Fin.cons v
            (fun i => mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p (w i)) ∧
          basisSign w (ob p) = basisSign b (o p.val) := by
  classical
  let I := 𝓡∂ (k + 1)
  have hchart (p : I.boundary M) (v : TangentSpace I p.val)
      (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1)))
      (hc : c ∈ maximalAtlas I ∞ M) (hpc : p.val ∈ c.source) :
      IsOutward p v ↔ inwardDifferential c p.val v < 0 := by
    let L := inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) p.val
    let K := inwardDifferential c p.val
    have hker : L.toLinearMap.ker = K.toLinearMap.ker :=
      ((h_tangent p).2 _ (chart_mem_maximalAtlas _) (mem_chart_source _ _)).symm.trans
        ((h_tangent p).2 _ hc hpc)
    have hnonneg (z : TangentSpace I p.val) : 0 ≤ K z → 0 ≤ L z :=
      pref_nonneg (maximalAtlas_subset_of_le (by simp) hc) hpc z
    change L v < 0 ↔ K v < 0
    constructor
    · exact fun hv => lt_of_not_ge fun hz => hv.not_ge (hnonneg v hz)
    · intro hv
      have hle : L v ≤ 0 := by simpa using hnonneg (-v) (by simpa using hv.le)
      refine lt_of_le_of_ne hle fun he => hv.ne ?_
      exact (hker ▸ (show v ∈ L.toLinearMap.ker from he) : v ∈ K.toLinearMap.ker)
  refine ⟨hchart, ?_⟩
  have hex (p : I.boundary M) := point_orientation o p (h_tangent p).1
    ((h_tangent p).2 _ (chart_mem_maximalAtlas _) (mem_chart_source _ _))
  let ob := fun p => (hex p).exists.choose
  have hag (p : I.boundary M) : Agrees o p (ob p) := (hex p).exists.choose_spec
  refine ⟨ob, ⟨smooth_induced_orientation o h_orientation h_inclusion
    (fun q p v => hchart q v _ (chart_mem_maximalAtlas p.val)) ob hag, hag⟩, ?_⟩
  intro ob' hob'
  exact funext fun p => (hex p).unique (hob'.2 p) (hag p)

end MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted
