/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.IdentifiedPoles
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import MathlibExt.Topology.Convenient.QuotientProduct
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.Retraction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Positivity

/-! # The marked fundamental group of the sphere with identified poles -/
noncomputable section
open Set Function Topology TopologicalSpace Metric FundamentalGroup
open scoped unitInterval
namespace IdentifiedPoles

private def origin : closedBall (0 : Fin 2 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
private def outer := ({square origin} : Set (Quotient poles))ᶜ
private def face := (range meridian)ᶜ
private lemma off_center (z : closedBall (0 : Fin 2 → ℝ) 1) : square z ∈ outer ↔ z.val ≠ 0 := by
  have iff : square z = square origin ↔ z.val = 0 := by
    refine ⟨fun h ↦ congrArg Subtype.val
      (square_interior (z := origin) (by simp [origin]) h.symm).symm,
      fun h ↦ congrArg square (Subtype.ext h : z = origin)⟩
  exact iff.not
private lemma edge_in (a : UnitAddCircle) : meridian a ∈ outer := by
  intro h
  have bad := (square_boundary origin).mp ⟨a, (show meridian a = square origin from h)⟩
  simp [origin] at bad
private lemma off_edge (z : closedBall (0 : Fin 2 → ℝ) 1) : square z ∈ face ↔ ‖z.val‖ < 1 :=
  (square_boundary z).not.trans ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2), LT.lt.ne⟩

private lemma directions_connected : PathConnectedSpace (sphere (0 : Fin 2 → ℝ) 1) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank]; norm_num) _ zero_le_one)
private def ray (s : sphere (0 : Fin 2 → ℝ) 1) (r : I) : closedBall (0 : Fin 2 → ℝ) 1 :=
  ⟨r.val • s.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r.2.1,mem_sphere_zero_iff_norm.mp s.2,mul_one]
    exact r.2.2)⟩
private lemma ray_norm (s r) : ‖(ray s r).val‖ = r.val := by
  change ‖_ • _‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r.2.1,mem_sphere_zero_iff_norm.mp s.2,mul_one]
private def unitOf (z : Fin 2 → ℝ) (hn : z ≠ 0) : sphere (0 : Fin 2 → ℝ) 1 :=
  ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])⟩
private lemma ray_surj (z : closedBall (0 : Fin 2 → ℝ) 1) (h : z.val ≠ 0) :
    ray (unitOf _ h) ⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.2⟩ = z := by
  apply Subtype.ext; change ‖z.val‖ • ‖z.val‖⁻¹ • z.val = _
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private lemma connected_region (T : Set ℝ) (hc : IsPathConnected T)
    (ht : T ⊆ Icc (0 : ℝ) 1) (hpos : ∀ t ∈ T, 0 < t) :
    IsPathConnected (square '' {z | ‖z.val‖ ∈ T}) := by
  let := directions_connected
  let := isPathConnected_iff_pathConnectedSpace.mp hc
  let f : sphere (0 : Fin 2 → ℝ) 1 × T → Quotient poles := fun p ↦
    square (ray p.1 ⟨p.2.val,ht p.2.2⟩)
  have hf : Continuous f := by unfold f ray; fun_prop
  have e : range f = square '' {z | ‖z.val‖ ∈ T} := by
    ext y; constructor
    · rintro ⟨⟨s,r⟩,rfl⟩; refine ⟨_,?_,rfl⟩; change ‖(ray s ⟨r.val,ht r.2⟩).val‖ ∈ T
      rw [ray_norm]; exact r.2
    · rintro ⟨z,hz,rfl⟩; have hn := norm_pos_iff.mp (hpos _ hz)
      exact ⟨(unitOf _ hn,⟨‖z.val‖,hz⟩),congrArg square (ray_surj z hn)⟩
  rw [← e]; exact isPathConnected_range hf
private lemma outer_conn : IsPathConnected outer := by
  have e : outer = square '' {z | ‖z.val‖ ∈ Ioc (0 : ℝ) 1} := by
    ext y; constructor
    · intro hy; obtain ⟨z,rfl⟩ := square_quotient.surjective y
      exact ⟨z,⟨norm_pos_iff.mpr ((off_center _).mp hy),mem_closedBall_zero_iff.mp z.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact (off_center _).mpr (norm_pos_iff.mp hz.1)
  rw [e]; exact connected_region _ ((convex_Ioc ..).isPathConnected ⟨1,by norm_num⟩)
    Ioc_subset_Icc_self (fun _ h ↦ h.1)
private lemma overlap_conn : IsPathConnected (outer ∩ face) := by
  have e : outer ∩ face = square '' {z | ‖z.val‖ ∈ Ioo (0 : ℝ) 1} := by
    ext y; constructor
    · rintro ⟨h,k⟩; obtain ⟨z,rfl⟩ := square_quotient.surjective y
      exact ⟨z,⟨norm_pos_iff.mpr ((off_center _).mp h),(off_edge _).mp k⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨(off_center _).mpr (norm_pos_iff.mp hz.1),(off_edge _).mpr hz.2⟩
  rw [e]; exact connected_region _ ((convex_Ioo ..).isPathConnected ⟨1/2,by norm_num⟩)
    Ioo_subset_Icc_self (fun _ h ↦ h.1)


private def punctProj : C(square ⁻¹' outer, outer) :=
  ⟨outer.restrictPreimage square, square.continuous.restrictPreimage⟩
private lemma punct_quot : IsQuotientMap punctProj :=
  square_quotient.restrictPreimage_isOpen isOpen_compl_singleton
private def alongRadius (t : I) (x : ↥(square ⁻¹' outer)) : closedBall (0 : Fin 2 → ℝ) 1 :=
  ray (unitOf x.val.val ((off_center _).mp x.2))
    ⟨(1-t.val)*‖x.val.val‖+t.val,
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (norm_nonneg _)) t.2.1,
      by
        have h := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.val.2)
          (sub_nonneg.mpr t.2.2)
        linarith⟩
private lemma along_cont : Continuous (fun p : I × ↥(square ⁻¹' outer) ↦ alongRadius p.1 p.2) := by
  have hn (p : I × ↥(square ⁻¹' outer)) : ‖p.2.val.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((off_center _).mp p.2.2)
  unfold alongRadius ray unitOf; fun_prop (disch := exact hn _)
private lemma along_zero (x) : alongRadius 0 x = x.val := by
  unfold alongRadius; convert ray_surj x.val ((off_center _).mp x.2) using 2
  apply Subtype.ext; simp
private lemma along_one (x) : ‖(alongRadius 1 x).val‖ = 1 := by
  unfold alongRadius; rw [ray_norm]; simp
private lemma along_fixed (t : I) (x : ↥(square ⁻¹' outer)) (h : ‖x.val.val‖ = 1) :
    alongRadius t x = x.val := by
  unfold alongRadius; convert ray_surj x.val ((off_center _).mp x.2) using 2
  apply Subtype.ext; change (1-t.val) * ‖x.val.val‖ + t.val = ‖x.val.val‖; rw [h]; ring
private def pushMap : C(I × ↥(square ⁻¹' outer), Quotient poles) :=
  square.comp ⟨fun p ↦ alongRadius p.1 p.2,along_cont⟩
private def prTime := (ContinuousMap.id I).prodMap punctProj
private lemma time_quot : IsQuotientMap prTime := punct_quot.prodMap_right
private lemma push_ok : FactorsThrough pushMap prTime := by
    rintro ⟨t,x⟩ ⟨u,y⟩ e
    obtain rfl : t = u := congrArg (fun p : I × outer ↦ p.1) e
    have eq : square x.val = square y.val := congrArg (fun p : I × outer ↦ p.2.val) e
    by_cases same : x = y; · rw [same]
    have front (x y : ↥(square ⁻¹' outer)) (h : square x.val = square y.val) (ne : x ≠ y) :
        ‖x.val.val‖ = 1 := by
      by_contra hn; exact ne (Subtype.ext (square_interior
        (lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.val.2) hn) h))
    change square (alongRadius t x) = square (alongRadius t y)
    rw [along_fixed t x (front x y eq same),along_fixed t y (front y x eq.symm (Ne.symm same)),eq]
private def family : C(I × outer, Quotient poles) := time_quot.lift pushMap push_ok
private lemma family_at (t : I) (x : ↥(square ⁻¹' outer)) :
    family (t,punctProj x) = square (alongRadius t x) := by
  exact DFunLike.congr_fun (time_quot.lift_comp pushMap push_ok) (t,x)
private def rim : C(outer, UnitAddCircle) :=
  height.comp (family.comp ⟨fun x ↦ (1,x), continuous_const.prodMk continuous_id⟩)
private def rim_homotopy : (ContinuousMap.subtypeVal outer).Homotopy (meridian.comp rim) where
  toContinuousMap := family
  map_zero_left x := by
    obtain ⟨u,rfl⟩ := punct_quot.surjective x
    exact (family_at 0 u).trans (congrArg square (along_zero u))
  map_one_left x := by
    obtain ⟨u,rfl⟩ := punct_quot.surjective x
    obtain ⟨a,ha⟩ := (square_boundary _).mpr (along_one u)
    change family (1,punctProj u) = meridian (height (family (1,punctProj u)))
    rw [family_at,← ha]; exact congrArg meridian (DFunLike.congr_fun height_meridian a).symm
private lemma rim_vertex (z : outer) (hz : z.val = vertex) (t : I) : family (t,z) = vertex := by
  obtain ⟨u,rfl⟩ := punct_quot.surjective z
  have eq : square u.val = vertex := hz
  have hf : ‖u.val.val‖ = 1 := (square_boundary _).mp ⟨0,meridian_zero.trans eq.symm⟩
  rw [family_at,along_fixed t u hf,eq]


private lemma onto_outer (b : outer) : Surjective (map (ContinuousMap.subtypeVal outer) b) := by
  classical
  have : ContractibleSpace (ball (0 : Fin 2 → ℝ) 1) := Metric.contractibleSpace_ball zero_lt_one
  have hfc : ContractibleSpace face := open_face.some.symm.contractibleSpace
  let W : Bool → Opens (Quotient poles) := fun i ↦ cond i
    ⟨face,(isCompact_range meridian.continuous).isClosed.isOpen_compl⟩
    ⟨outer,isOpen_compl_singleton⟩
  obtain ⟨x,hx⟩ := overlap_conn.nonempty
  have mem (i) : x ∈ W i := by cases i; exacts [hx.1,hx.2]
  have cover : IsOpenCover W := by
    apply IsOpenCover.mk; ext y
    simp only [Opens.coe_iSup, mem_iUnion, SetLike.mem_coe, Bool.exists_bool, Opens.coe_top,
      mem_univ, iff_true]
    change y ∈ outer ∨ y ∈ face
    by_cases h : y ∈ outer
    · exact Or.inl h
    · right; change y ∉ range meridian; rintro ⟨a,rfl⟩; exact h (edge_in a)
  have pc (i j) : IsPathConnected ((W i : Set (Quotient poles)) ∩ W j) := by
    cases i <;> cases j <;> dsimp [W] <;> try rw [inter_self]
    exacts [outer_conn, overlap_conn, inter_comm outer face ▸ overlap_conn,
      isPathConnected_iff_pathConnectedSpace.mpr (inferInstanceAs (PathConnectedSpace face))]
  let a : outer := ⟨x,hx.1⟩
  let l := map (ContinuousMap.subtypeVal outer) a
  let inc (i : Bool) : FundamentalGroup (W i) ⟨x,mem i⟩ →* FundamentalGroup _ x :=
    map (ContinuousMap.subtypeVal (W i : Set (Quotient poles))) (⟨x,mem i⟩ : W i)
  let factor : ∀ i, FundamentalGroup (W i) ⟨x,mem i⟩ →* FundamentalGroup outer a
    | false => MonoidHom.id _
    | true => 1
  have fac : l.comp (Monoid.CoprodI.lift factor) = Monoid.CoprodI.lift inc := by
    apply Monoid.CoprodI.ext_hom; intro i; ext1 q
    change l (Monoid.CoprodI.lift factor (.of q)) = Monoid.CoprodI.lift inc (.of q)
    rw [Monoid.CoprodI.lift_of,Monoid.CoprodI.lift_of]; cases i
    · rfl
    · have : Subsingleton (FundamentalGroup (W true) ⟨x,mem true⟩) :=
        inferInstanceAs (Subsingleton (FundamentalGroup face ⟨x,hx.2⟩))
      change l 1 = inc true q
      exact l.map_one.trans
        ((congrArg (inc true) (Subsingleton.elim q 1)).trans (inc true).map_one).symm
  have onto : Surjective l := fun p ↦ by
    obtain ⟨z,hz⟩ := vanKampen_surjective W mem cover (fun i j _ ↦ pc i j) p
    exact ⟨Monoid.CoprodI.lift factor z,(DFunLike.congr_fun fac z).trans hz⟩
  let := isPathConnected_iff_pathConnectedSpace.mp outer_conn
  let path := PathConnectedSpace.somePath a b
  let H := fundamentalGroupMulEquivOfPath (path.map continuous_subtype_val)
  intro g; obtain ⟨v,hv⟩ := onto (H.symm g)
  exact ⟨fundamentalGroupMulEquivOfPath path v,
    (map_fundamentalGroupMulEquivOfPath (ContinuousMap.subtypeVal outer) path v).trans
      ((congrArg H hv).trans (H.apply_symm_apply g))⟩

private lemma height_vertex : height vertex = 0 :=
  (congrArg height meridian_zero.symm).trans (DFunLike.congr_fun height_meridian 0)
private lemma meridian_onto : Surjective (mapOfEq meridian meridian_zero) := by
  let b : outer := ⟨vertex, meridian_zero ▸ edge_in 0⟩
  have rel : (ContinuousMap.subtypeVal outer).HomotopyRel (meridian.comp rim) {b} :=
    ⟨rim_homotopy, fun t z hz ↦ by obtain rfl : z = b := hz; exact rim_vertex b rfl t⟩
  have hb : rim b = 0 := (congrArg height (rim_vertex b rfl 1)).trans height_vertex
  have hm : (meridian.comp rim) b = vertex := (congrArg meridian hb).trans meridian_zero
  have eq := (mapOfEq_eq_of_homotopyRel (x := b) (y := vertex) rel (mem_singleton b) rfl hm).trans
    (mapOfEq_comp (x := b) (y := 0) (z := vertex) rim meridian hb meridian_zero hm)
  intro g; obtain ⟨p,rfl⟩ := onto_outer b g
  exact ⟨mapOfEq rim hb p,(DFunLike.congr_fun eq p).symm.trans
    (DFunLike.congr_fun (mapOfEq_rfl (ContinuousMap.subtypeVal outer) b) p)⟩
private lemma height_left :
    LeftInverse (mapOfEq height height_vertex) (mapOfEq meridian meridian_zero) := by
  let h : (height.comp meridian) (0 : UnitAddCircle) = 0 := DFunLike.congr_fun height_meridian 0
  have comp := mapOfEq_comp (x := (0 : UnitAddCircle)) meridian height meridian_zero height_vertex h
  intro g; exact DFunLike.congr_fun (comp.symm.trans ((mapOfEq_congr height_meridian h rfl).trans
    (mapOfEq_id _ rfl))) g
private lemma height_bij : Bijective (mapOfEq height height_vertex) := by
  have inv := height_left
  exact ⟨fun a b h ↦ by
    obtain ⟨v,rfl⟩ := meridian_onto a; obtain ⟨w,rfl⟩ := meridian_onto b
    exact congrArg _ ((inv v).symm.trans (h.trans (inv w))),inv.surjective⟩

/-- **The fundamental group of the sphere with its poles identified is infinite cyclic.**
At the pole class, circle-valued height induces an isomorphism onto the integers via
winding number. A south-to-north meridian is oriented in the positive height direction.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 7, p. 53. The height coordinate is derived here. -/
public def winding : FundamentalGroup (Quotient poles) vertex ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective _ height_bij).trans (AddCircle.windingNumberIso 0)
public theorem winding_meridian (g : FundamentalGroup UnitAddCircle 0) :
    winding (mapOfEq meridian meridian_zero g) = AddCircle.windingNumberIso 0 g := by
  exact congrArg (AddCircle.windingNumberIso 0) (height_left g)

/-- **A path on a meridian from south to north has winding number one in the quotient.**
For every longitude the projected meridian path is a based loop. Its winding coordinate
is $+1$, independently of the longitude.

Source: The marked generator is derived in solving the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.2, Exercise 7, p. 53. -/
public theorem winding_polePath (a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (winding (.of (.mk (polePath a)))).toAdd = 1 := by
  let γ := ((polePath a).map height.continuous).cast height_vertex.symm height_vertex.symm
  have h : (mapOfEq height height_vertex) (.of (.mk (polePath a))) = .of (.mk γ) := by
    rw [mapOfEq_apply]; rfl
  change (AddCircle.windingNumberIso 0 ((mapOfEq height height_vertex) _)).toAdd = 1
  rw [h]; change AddCircle.windingNumber (.of (.mk γ)) = 1
  have v := AddCircle.windingNumber_eq_div γ (ContinuousMap.subtypeVal I) (funext (fun t ↦
    (height_polePath a t).symm))
  exact_mod_cast (by simpa using v : (AddCircle.windingNumber (.of (.mk γ)) : ℝ) = 1)

public theorem projected_loop (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (g : FundamentalGroup _ x) : map collapse x g = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  exact (congrArg (map collapse x) (Subsingleton.elim g 1)).trans (map collapse x).map_one

end IdentifiedPoles
end
