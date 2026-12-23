/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import MathlibExt.Topology.Homotopy.RelativeCubeDisk
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Analysis.Convex.GaugeRescale
import MathlibExt.Geometry.Convex.CenteredSimplex
import MathlibExt.Topology.Convenient.StdSimplexMinimalFace

/-!
# Lifting along geometric realizations of simplicial monomorphisms

A weak homotopy equivalence lifts disk extensions up to homotopy relative to the sphere:
in the relative cube presentation this is a path lifting problem between spaces of based
loops. The mapping path projection then lifts disk extensions strictly. Singular adjunction
and the boundary generators give a strong deformation retraction for the realization of a
weak equivalence that is a simplicial monomorphism. The retraction and its homotopy descend
to every pushout.
-/

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits Topology HomotopyGroup Metric
open scoped unitInterval Topology.Homotopy Simplicial

universe v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev CubeLoop (n : ℕ) {X : TopCat.{v}} (x : X) := ↥(GenLoop (Fin n) X x)

variable {X Y : TopCat.{v}} {n : ℕ} {f : X ⟶ Y} {x : X}

private def loopMap (f : X ⟶ Y) (x : X) (n : ℕ) : C(CubeLoop n x, CubeLoop n (f x)) :=
  ⟨GenLoop.mapOfEq f.hom rfl, (f.hom.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩

private def asCube (p : _root_.Path (GenLoop.const : CubeLoop n x) GenLoop.const) :
    CubeLoop (n + 1) x := by
  let g (v : Fin (n + 1) → I) := p (v 0) (v ∘ Fin.succ)
  have hg : Continuous g := continuous_eval.comp ((p.continuous.comp (continuous_apply 0)).prodMk
    (continuous_pi fun j ↦ continuous_apply j.succ))
  refine ⟨⟨g, hg⟩, fun v ⟨j, hj⟩ ↦ ?_⟩
  cases j using Fin.cases with
  | zero => rcases hj with h | h <;> simp [g, h]
  | succ j => exact (p (v 0)).2 _ ⟨j, hj⟩

private theorem loop_surj (hf : IsWeakHomotopyEquivalence f)
    (p : _root_.Path (GenLoop.const : CubeLoop n (f x)) GenLoop.const) :
    ∃ q : _root_.Path (GenLoop.const : CubeLoop n x) GenLoop.const,
      (q.map (loopMap f x n).continuous).Homotopic p := by
  obtain ⟨a, ha⟩ := (hf.2.2 (n + 1) (Nat.succ_pos _) x).1 (asCube p)
  obtain ⟨H⟩ := (Quotient.exact ha : GenLoop.Homotopic (mapLoop f _ x a) (asCube p))
  let ins : C(I × (Fin n → I), Fin (n + 1) → I) :=
    ⟨fun z ↦ Fin.cons z.1 z.2, continuous_fst.finCons (A := fun _ : Fin (n + 1) ↦ I) continuous_snd⟩
  have side (t : I) (u : Fin n → I) (hu : u ∈ Cube.boundary _) : ins (t, u) ∈ Cube.boundary _ := by
    obtain ⟨j, hj⟩ := hu
    exact ⟨j.succ, by simpa [ins] using hj⟩
  let q : _root_.Path (GenLoop.const : CubeLoop n x) GenLoop.const := {
    toFun t := ⟨(a.val.comp ins).curry t, fun u hu ↦ a.2 _ (side t u hu)⟩
    continuous_toFun := (a.val.comp ins).curry.continuous.subtype_mk _
    source' := GenLoop.ext _ _ fun _ ↦ a.2 _ ⟨0, .inl (by simp [ins])⟩
    target' := GenLoop.ext _ _ fun _ ↦ a.2 _ ⟨0, .inr (by simp [ins])⟩ }
  let F : C((I × I) × (Fin n → I), Y) := H.toHomotopy.toContinuousMap.comp
    ⟨fun z ↦ (z.1.1, ins (z.1.2, z.2)), by fun_prop⟩
  have fixed (s t : I) (u : Fin n → I) (hu : ins (t, u) ∈ Cube.boundary _) :
      F ((s,t),u) = f x := (H.eq_fst s hu).trans (congrArg f (a.2 _ hu))
  refine ⟨q, ⟨{
    toFun z := ⟨F.curry z, fun u hu ↦ fixed z.1 z.2 u (side _ _ hu)⟩
    continuous_toFun := F.curry.continuous.subtype_mk _
    map_zero_left := fun t ↦ GenLoop.ext _ _ fun u ↦ H.apply_zero _
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro t; apply GenLoop.ext; intro u
    refine (H.apply_one (ins (t, u))).trans ?_
    change p (ins (t, u) 0) (ins (t, u) ∘ Fin.succ) = p t u
    simp [ins, Function.comp_def]
  · intro s t ht
    apply GenLoop.ext; intro u
    have hb : ins (t, u) ∈ Cube.boundary _ := by
      exact ⟨0, by simpa [ins] using (show t = 0 ∨ t = 1 from ht)⟩
    exact (fixed s t u hb).trans (congrArg f (a.2 _ hb)).symm

private theorem lift_path (hf : IsWeakHomotopyEquivalence f)
    (a : CubeLoop n x) (p : _root_.Path (loopMap f x n a) GenLoop.const) :
    ∃ q : _root_.Path a GenLoop.const, (q.map (loopMap f x n).continuous).Homotopic p := by
  have : Nonempty X := ⟨x⟩
  have inj := ((isWeakHomotopyEquivalence_iff_forall_pi f).mp hf x n).injective
  have h : GenLoop.Homotopic (loopMap f x n a) GenLoop.const := by
    exact ⟨{ toFun := fun z ↦ p z.1 z.2
             continuous_toFun := continuous_eval.comp ((p.continuous.comp continuous_fst).prodMk
               continuous_snd)
             map_zero_left := fun u ↦ by simp
             map_one_left := fun u ↦ by simp
             prop' := fun t u hu ↦ ((p t).2 u hu).trans
               ((loopMap f x n a).2 u hu).symm }⟩
  have h' : GenLoop.Homotopic a GenLoop.const := Quotient.exact (inj
    (a₁ := loopClass n x a) (a₂ := loopClass n x GenLoop.const) (Quotient.sound h))
  obtain ⟨H⟩ := h'
  let q : _root_.Path a GenLoop.const := {
    toFun t := ⟨H.toHomotopy.toContinuousMap.curry t, fun u hu ↦
      (H.eq_fst t hu).trans (a.2 u hu)⟩
    continuous_toFun := H.toHomotopy.toContinuousMap.curry.continuous.subtype_mk _
    source' := GenLoop.ext _ _ fun _ ↦ H.apply_zero _
    target' := GenLoop.ext _ _ fun _ ↦ H.apply_one _ }
  let r := q.map (loopMap f x n).continuous
  obtain ⟨d, hd⟩ := loop_surj (x := x) hf (r.symm.trans p)
  refine ⟨q.trans d, ?_⟩
  rw [Path.map_trans]
  exact ((Path.Homotopic.refl r).hcomp hd).trans ((Path.Homotopic.trans_assoc r r.symm p).symm.trans
    (((Path.Homotopic.trans_symm r).hcomp (.refl p)).trans (Path.Homotopic.refl_trans p)))

private abbrev Ball (n : ℕ) := ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
private def rim (n : ℕ) : Set (Ball n) := {z | ‖z.val‖ = 1}

private theorem lift_disk_pos (hf : IsWeakHomotopyEquivalence f)
    (a : C(rim (n + 1), X)) (g : C(Ball (n + 1), Y)) (ha : ∀ z : rim (n + 1), f (a z) = g z) :
    ∃ b : C(Ball (n + 1), X), (∀ z : rim (n + 1), b z = a z) ∧
      (f.hom.comp b).HomotopicRel g (rim (n + 1)) := by
  let s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let s' : rim (n + 1) := ⟨⟨s, sphere_subset_closedBall s.2⟩, mem_sphere_zero_iff_norm.mp s.2⟩
  obtain ⟨q, hq, hs, hqeq, hb⟩ := Cube.exists_relativeDiskQuotient n s
  have eqs (z) (hz : z.1 ∈ Cube.boundary _ ∨ z.2 = (1 : I)) : q z = s'.val :=
    Subtype.ext ((hs z).mpr hz)
  have rimq (z) : q z ∈ rim (n + 1) ↔ z.1 ∈ Cube.boundary _ ∨ z.2 = 1 ∨ z.2 = 0 := by
    rw [← hb]; exact mem_sphere_zero_iff_norm.symm
  let face : C((Fin n → I), rim (n + 1)) := ⟨fun u ↦ ⟨q (u, 0), (rimq _).mpr (.inr (.inr rfl))⟩,
    (q.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let a₀ : CubeLoop n (a s') := ⟨a.comp face,
    fun u hu ↦ congrArg a (Subtype.ext (eqs (u,0) (.inl hu)))⟩
  let G : C(I × (Fin n → I), Y) := g.comp (q.comp ⟨Prod.swap, continuous_swap⟩)
  have Gs (t u) (hu : u ∈ Cube.boundary _ ∨ t = (1 : I)) : G (t,u) = f (a s') :=
    (congrArg g (eqs (u,t) hu)).trans (ha s').symm
  let p : _root_.Path (loopMap f (a s') n a₀) GenLoop.const := {
    toFun t := ⟨G.curry t, fun u hu ↦ Gs t u (.inl hu)⟩
    continuous_toFun := G.curry.continuous.subtype_mk _
    source' := GenLoop.ext _ _ fun u ↦ (ha (face u)).symm
    target' := GenLoop.ext _ _ fun u ↦ Gs 1 u (.inr rfl) }
  obtain ⟨d, ⟨H⟩⟩ := lift_path hf a₀ p
  let D : C((Fin n → I) × I, X) := ⟨fun z ↦ d z.2 z.1,
    continuous_eval.comp ((d.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  have Ds (z : (Fin n → I) × I) (hz : z.1 ∈ Cube.boundary _ ∨ z.2 = 1) : D z = a s' := by
    change d z.2 z.1 = _
    rcases hz with h | h
    · exact (d z.2).2 _ h
    · rw [h, d.target]; rfl
  have hd : Function.FactorsThrough D q := by
    intro z w h
    rcases (hqeq z w).mp h with e | ⟨hz, hw⟩
    · exact congrArg D e
    · exact (Ds z hz).trans (Ds w hw).symm
  let b := hq.lift D hd
  have bq (z) : b (q z) = D z := DFunLike.congr_fun (hq.lift_comp D hd) z
  let L : C(((Fin n → I) × I) × I, Y) := ⟨fun z ↦ H (z.2, z.1.2) z.1.1,
    continuous_eval.comp ((H.continuous.comp (continuous_snd.prodMk continuous_fst.snd)).prodMk
      continuous_fst.fst)⟩
  have Ls (z : (Fin n → I) × I) (hz : z.1 ∈ Cube.boundary _ ∨ z.2 = 1) (t : I) :
      L (z,t) = f (a s') := by
    change H (t,z.2) z.1 = _
    rcases hz with h | h
    · exact (H (t,z.2)).2 _ h
    · rw [h, H.target]; rfl
  have hL : Function.FactorsThrough L.curry q := by
    intro z w h
    rcases (hqeq z w).mp h with e | ⟨hz, hw⟩
    · exact congrArg L.curry e
    · exact ContinuousMap.ext fun t ↦ (Ls z hz t).trans (Ls w hw t).symm
  let K := hq.lift L.curry hL
  have Kq (z t) : K (q z) t = H (t,z.2) z.1 :=
    DFunLike.congr_fun (DFunLike.congr_fun (hq.lift_comp L.curry hL) z) t
  refine ⟨b, ?_, ⟨{
    toFun := fun z ↦ K z.2 z.1
    continuous_toFun := continuous_eval.comp
      ((K.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w, rfl⟩ := hq.surjective z
    change b (q w) = a _
    rw [bq]
    rcases or_assoc.symm.mp ((rimq w).mp hz) with hw | hw
    · exact (Ds w hw).trans (congrArg a (Subtype.ext (eqs w hw).symm))
    · obtain ⟨u,t⟩ := w; change t = 0 at hw; subst t
      exact DFunLike.congr_fun d.source u
  · intro z; obtain ⟨w, rfl⟩ := hq.surjective z
    change K (q w) 0 = f (b (q w))
    rw [Kq, H.apply_zero, bq]; rfl
  · intro z; obtain ⟨w, rfl⟩ := hq.surjective z
    change K (q w) 1 = g (q w)
    rw [Kq, H.apply_one]; rfl
  · intro t z hz; obtain ⟨w, rfl⟩ := hq.surjective z
    change K (q w) t = f (b (q w))
    rw [bq]
    rcases or_assoc.symm.mp ((rimq w).mp hz) with hw | hw
    · rw [Ds _ hw, Kq]; exact Ls _ hw t
    · rw [Kq, hw, H.source]
      change f (a₀ w.1) = f (d w.2 w.1)
      rw [hw, d.source]

private theorem lift_disk (hf : IsWeakHomotopyEquivalence f)
    (a : C(rim n, X)) (g : C(Ball n, Y)) (ha : ∀ z : rim n, f (a z) = g z) :
    ∃ b : C(Ball n, X), (∀ z : rim n, b z = a z) ∧
      (f.hom.comp b).HomotopicRel g (rim n) := by
  cases n with
  | succ n => exact lift_disk_pos hf a g ha
  | zero =>
    let z : Ball 0 := ⟨0, mem_closedBall_self zero_le_one⟩
    have emp (w : Ball 0) (hw : w ∈ rim 0) : False := by
      change ‖w.val‖ = 1 at hw
      rw [Subsingleton.elim w.val 0, norm_zero] at hw
      exact zero_ne_one hw
    obtain ⟨x, ⟨p⟩⟩ := hf.1 (g z)
    exact ⟨.const _ x, fun w ↦ (emp w w.2).elim, ⟨{
      toFun := fun w ↦ p w.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun w ↦ p.target.trans (congrArg g (Subsingleton.elim z w))
      prop' := fun _ w hw ↦ (emp w hw).elim }⟩⟩

-- Prepend a homotopy relative to the rim without changing the clock on the rim.
private theorem prepend_rel {u w g : C(Ball n, Y)} (L : u.HomotopyRel w (rim n))
    (H : w.Homotopy g) : ∃ K : u.Homotopy g, ∀ z ∈ rim n, ∀ t, K (t, z) = H (t, z) := by
  let d (z : Ball n) := (1 - ‖z.val‖) / 2
  have hd (z : Ball n) : 0 ≤ d z ∧ d z < 1 := by
    dsimp [d]; constructor <;> linarith [norm_nonneg z.val, mem_closedBall_zero_iff.mp z.2]
  let l : C(I × Ball n, I × Ball n) := {
    toFun z := (⟨d z.2 * z.1, mul_nonneg (hd _).1 z.1.2.1,
      (mul_le_of_le_one_right (hd _).1 z.1.2.2).trans (hd _).2.le⟩, z.2)
    continuous_toFun := by unfold d; fun_prop }
  let r : C(I × Ball n, I × Ball n) := {
    toFun z := (⟨d z.2 + (1 - d z.2) * z.1, add_nonneg (hd _).1
      (mul_nonneg (sub_nonneg.mpr (hd _).2.le) z.1.2.1), by
        linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hd z.2).2.le) z.1.2.2]⟩, z.2)
    continuous_toFun := by unfold d; fun_prop }
  let q : C((I × Ball n) ⊕ (I × Ball n), I × Ball n) :=
    ⟨Sum.elim l r, continuous_sum_dom.mpr ⟨l.continuous, r.continuous⟩⟩
  have hq : IsQuotientMap q := by
    refine .of_surjective_continuous ?_ q.continuous
    rintro ⟨t,z⟩
    by_cases h : (t : ℝ) < d z
    · have hp := lt_of_le_of_lt t.2.1 h
      refine ⟨.inl (⟨(t : ℝ) / d z, div_nonneg t.2.1 hp.le,
        (div_le_one hp).mpr h.le⟩, z), Prod.ext (Subtype.ext ?_) rfl⟩
      exact mul_div_cancel₀ _ hp.ne'
    · have hp := sub_pos.mpr (hd z).2
      refine ⟨.inr (⟨((t : ℝ) - d z) / (1 - d z), div_nonneg (sub_nonneg.mpr (le_of_not_gt h))
        hp.le, (div_le_one hp).mpr (sub_le_sub_right t.2.2 _)⟩, z), Prod.ext (Subtype.ext ?_) rfl⟩
      change d z + (1 - d z) * (((t : ℝ) - d z) / (1 - d z)) = t
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  let F : C((I × Ball n) ⊕ (I × Ball n), Y) :=
    ⟨Sum.elim L H, continuous_sum_dom.mpr ⟨L.continuous, H.continuous⟩⟩
  have left (s t : I) (z : Ball n) (h : d z * s = d z * t) : L (s,z) = L (t,z) := by
    rcases mul_eq_mul_left_iff.mp h with he | he
    · rw [Subtype.ext he]
    · have hz : z ∈ rim n := by change ‖z.val‖ = 1; dsimp [d] at he; linarith
      rw [L.eq_fst s hz, L.eq_fst t hz]
  have cross (s t : I) (z : Ball n) (h : d z * s = d z + (1 - d z) * t) :
      L (s,z) = H (t,z) := by
    have he : t = 0 := by
      apply Subtype.ext; change (t : ℝ) = 0
      have : (1 - d z) * (t : ℝ) ≤ 0 := by
        linarith [mul_le_of_le_one_right (hd z).1 s.2.2]
      exact le_antisymm (nonpos_of_mul_nonpos_right this (sub_pos.mpr (hd z).2)) t.2.1
    subst t
    rw [left s 1 z (by simpa using h), L.apply_one, H.apply_zero]
  have hF : Function.FactorsThrough F q := by
    rintro (⟨s,z⟩ | ⟨s,z⟩) (⟨t,y⟩ | ⟨t,y⟩) h <;>
      obtain rfl : z = y := congrArg Prod.snd h <;>
      have e := congrArg (fun w : I × Ball n ↦ (w.1 : ℝ)) h
    · exact left s t z e
    · exact cross s t z e
    · exact (cross t s z e.symm).symm
    · change d z + (1 - d z) * s = d z + (1 - d z) * t at e
      have he : s = t := Subtype.ext (mul_left_cancel₀ (sub_pos.mpr (hd z).2).ne'
        (add_left_cancel e))
      subst t; rfl
  let K := hq.lift F hF
  have kl (t z) : K (l (t,z)) = L (t,z) := DFunLike.congr_fun (hq.lift_comp F hF) (.inl (t,z))
  have kr (t z) : K (r (t,z)) = H (t,z) := DFunLike.congr_fun (hq.lift_comp F hF) (.inr (t,z))
  refine ⟨⟨K, fun z ↦ ?_, fun z ↦ ?_⟩, fun z hz t ↦ ?_⟩
  · simpa [l] using kl 0 z
  · simpa [r] using kr 1 z
  · have he : d z = 0 := by change ‖z.val‖ = 1 at hz; simp [d,hz]
    have er : r (t,z) = (t,z) := Prod.ext (Subtype.ext (by simp [r,he])) rfl
    exact (congrArg K er.symm).trans (kr t z)

private abbrev PathTotal (f : X ⟶ Y) : TopCat.{v} :=
  TopCat.of {z : X × C(I, Y) // z.2 0 = f z.1}

private def endpoint (f : X ⟶ Y) : PathTotal f ⟶ Y := TopCat.ofHom
  ⟨fun z ↦ z.val.2 1, (continuous_snd.comp continuous_subtype_val).eval_const 1⟩

private theorem lift_disk_strict (hf : IsWeakHomotopyEquivalence f)
    (a : C(rim n, PathTotal f)) (g : C(Ball n, Y)) (ha : ∀ z : rim n, endpoint f (a z) = g z) :
    ∃ b : C(Ball n, PathTotal f), (∀ z : rim n, b z = a z) ∧ ∀ z, endpoint f (b z) = g z := by
  let paths : C(rim n, C(I, Y)) := ⟨fun z ↦ (a z).val.2, a.continuous.subtype_val.snd⟩
  let L : C(I × rim n, Y) := ⟨fun z ↦ paths z.2 (unitInterval.symm z.1),
    continuous_eval.comp ((paths.continuous.comp continuous_snd).prodMk
      (unitInterval.continuous_symm.comp continuous_fst))⟩
  have hL (z : rim n) : L (0,z) = g z := by
    change paths z (unitInterval.symm 0) = g z
    rw [unitInterval.symm_zero]; exact ha z
  obtain ⟨R,hR₀,hR⟩ := UnitBallCylinder.sphere_hasHomotopyExtensionProperty
    (EuclideanSpace ℝ (Fin n)) Y g L hL
  let w : C(Ball n, Y) :=
    ⟨fun z ↦ R (1, z), R.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : w.Homotopy g := (show g.Homotopy w from ⟨R, hR₀, fun _ ↦ rfl⟩).symm
  have hr (z : rim n) (t : I) : H (t,z.val) = paths z t := by
    change R (unitInterval.symm t, z.val) = _
    rw [hR _ z]
    change paths z (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  let a₀ : C(rim n, X) := ⟨fun z ↦ (a z).val.1, a.continuous.subtype_val.fst⟩
  have hw (z : rim n) : f (a₀ z) = w z :=
    (a z).property.symm.trans ((hr z 0).symm.trans (H.apply_zero _))
  obtain ⟨b, hb, ⟨G⟩⟩ := lift_disk hf a₀ w hw
  obtain ⟨K, hK⟩ := prepend_rel G H
  let P := (K.toContinuousMap.comp ContinuousMap.prodSwap).curry
  refine ⟨⟨fun z ↦ ⟨(b z, P z), K.apply_zero z⟩,
    (b.continuous.prodMk P.continuous).subtype_mk _⟩, ?_, fun z ↦ K.apply_one z⟩
  exact fun z ↦ Subtype.ext (Prod.ext (hb z) (ContinuousMap.ext fun t ↦
    (hK _ z.2 t).trans (hr z t)))

open MathlibExt.Geometry.CenteredSimplex Convexity

private abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private def edges (n : ℕ) : Set (Simplex n) := {p | ∃ i, p.weights i = 0}

private def centered (p : Simplex n) : Fin n → ℝ := dilation n (fun i ↦ p.weights i.succ)

private theorem centered_sum (p : Simplex n) :
    ∑ i, centered p i = 1 - ((n:ℝ) + 1) * p.weights 0 := by
  have h := p.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  simp only [centered, dilation_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show ∑ i : Fin n, p.weights i.succ = 1 - p.weights 0 by linarith]; ring

private theorem center_mem (p : Simplex n) : centered p ∈ centeredSimplex n := by
  refine ⟨fun i ↦ p.weights i.succ, ⟨fun i ↦ p.weights_nonneg _, ?_⟩, rfl⟩
  have h := p.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  change ∑ i : Fin n, p.weights i.succ ≤ 1
  linarith [p.weights_nonneg 0]

private def centerHomeo (n : ℕ) : Simplex n ≃ₜ centeredSimplex n := by
  let e := fun p : Simplex n ↦ (⟨centered p, center_mem p⟩ : centeredSimplex n)
  have cont : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    simp only [centered, dilation_apply]
    exact (continuous_const.mul
      (StdSimplex.continuous_weights_apply (R := ℝ) i.succ)).sub continuous_const
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e ⟨?_, ?_⟩) cont
  · intro p q he
    have h := (dilation n).injective (congrArg Subtype.val he)
    change (fun i : Fin n ↦ p.weights i.succ) = (fun i : Fin n ↦ q.weights i.succ) at h
    apply StdSimplex.ext; ext i
    cases i using Fin.cases with
    | zero =>
      have hp := p.total_of_fintype
      have hq := q.total_of_fintype
      rw [Fin.sum_univ_succ, h] at hp
      rw [Fin.sum_univ_succ] at hq
      exact add_right_cancel (hp.trans hq.symm)
    | succ j => exact congrFun h j
  · rintro ⟨_,z,hz,rfl⟩
    let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, z i) z
    have hw : ∀ i, 0 ≤ w i := by
      intro i; cases i using Fin.cases with
      | zero => simpa [w] using sub_nonneg.mpr hz.2
      | succ j => simpa [w] using (show 0 ≤ z j from hz.1 j)
    have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    let p : Simplex n := {
      weights := Finsupp.equivFunOnFinite.symm w
      nonneg i := by simpa using hw i
      total := by simpa [Finsupp.sum_fintype] using hsum }
    refine ⟨p, Subtype.ext (congrArg (dilation n) ?_)⟩
    funext j; simp [p,w]

private theorem centered_rim (p : Simplex n) :
    centered p ∈ frontier (centeredSimplex n) ↔ p ∈ edges n := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [frontier, Set.mem_sdiff, (isCompact_centeredSimplex n).isClosed.closure_eq,
    and_iff_right (center_mem p)]
  constructor
  · intro h
    by_contra hn
    have hpos : ∀ j, 0 < p.weights j := fun j ↦ (p.weights_nonneg j).lt_of_ne
      (fun e ↦ hn ⟨j, e.symm⟩)
    apply h
    apply mem_interior_centeredSimplex_of_lt
    · intro i; rw [centered, dilation_apply]; linarith [mul_pos hp (hpos i.succ)]
    · rw [centered_sum]; linarith [mul_pos hp (hpos 0)]
  · rintro ⟨i,hi⟩ h
    have ht : Filter.Tendsto (fun t : ℝ ↦ t • centered p) (𝓝 1) (𝓝 (centered p)) := by
      simpa using (show Continuous (fun t : ℝ ↦ t • centered p) by fun_prop).tendsto 1
    obtain ⟨t,ht,hmem⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp h)).exists_gt
    obtain ⟨hco,hs⟩ := mem_centeredSimplex_iff.mp hmem
    cases i using Fin.cases with
    | zero =>
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, centered_sum, hi, mul_zero,
        sub_zero, mul_one] at hs
      exact (not_lt_of_ge hs) ht
    | succ j =>
      specialize hco j
      simp only [Pi.smul_apply, smul_eq_mul, centered, dilation_apply, hi] at hco
      linarith

private theorem simplex_pair (n : ℕ) : ∃ e : Simplex n ≃ₜ Ball n,
    ∀ p, p ∈ edges n ↔ e p ∈ rim n := by
  let L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let S := L.toHomeomorph '' centeredSimplex n
  have hs : Convex ℝ S := (convex_centeredSimplex n).linear_image L.toLinearMap
  have hc : IsCompact S := (isCompact_centeredSimplex n).image L.continuous
  have hi : (interior S).Nonempty := by
    rw [show S = _ from rfl, ← L.toHomeomorph.image_interior]
    exact (interior_centeredSimplex_nonempty n).image _
  obtain ⟨h,_,hb,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hi
    hc.isBounded
  rw [hc.isClosed.closure_eq] at hb
  let H := L.toHomeomorph.trans h
  have hB : H '' centeredSimplex n = closedBall 0 1 := by
    change (h ∘ L.toHomeomorph) '' _ = _
    rw [Set.image_comp]; exact hb
  have hF : H '' frontier (centeredSimplex n) = sphere 0 1 := by
    change (h ∘ L.toHomeomorph) '' _ = _
    rw [Set.image_comp, L.toHomeomorph.image_frontier]; exact hf
  refine ⟨(centerHomeo n).trans ((H.image _).trans (.setCongr hB)), fun p ↦ ?_⟩
  change p ∈ edges n ↔ ‖H (centered p)‖ = 1
  rw [← centered_rim, ← mem_sphere_zero_iff_norm, ← hF, H.injective.mem_set_image]

private theorem lift_simplex (hf : IsWeakHomotopyEquivalence f)
    (a : C(edges n, PathTotal f)) (g : C(Simplex n, Y))
    (ha : ∀ z : edges n, endpoint f (a z) = g z) :
    ∃ b : C(Simplex n, PathTotal f), (∀ z : edges n, b z = a z) ∧ ∀ z, endpoint f (b z) = g z := by
  obtain ⟨e, he⟩ := simplex_pair n
  let e' : edges n ≃ₜ rim n := e.subtype he
  have h (z : rim n) : endpoint f (a (e'.symm z)) = g (e.symm z.val) := ha (e'.symm z)
  obtain ⟨b, hb, h'⟩ := lift_disk_strict hf (a.comp (.ofClass e'.symm))
    (g.comp (.ofClass e.symm)) h
  refine ⟨b.comp (.ofClass e), fun z ↦ (hb (e' z)).trans ?_, fun z ↦ (h' (e z)).trans ?_⟩
  · exact congrArg a (e'.symm_apply_apply z)
  · exact congrArg g (e.symm_apply_apply z)

open Opposite

private def readSimplex (g : Δ[n] ⟶ TopCat.toSSet.obj X) : C(Simplex n, X) :=
  X.toSSetObjEquiv _ (SSet.yonedaEquiv g)

private theorem read_comp {m : ℕ} (g : Δ[n] ⟶ TopCat.toSSet.obj X)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (p : Simplex m) :
    readSimplex (SSet.stdSimplex.map φ ≫ g) p = readSimplex g (StdSimplex.map φ p) := by
  unfold readSimplex
  rw [← SSet.yonedaEquiv_naturality]
  rfl

private theorem read_injective : Function.Injective (readSimplex (n := n) (X := X)) :=
  (X.toSSetObjEquiv _).injective.comp SSet.yonedaEquiv.injective

private def facePoint (i : Fin (n + 2)) (p : Simplex n) : edges (n + 1) :=
  ⟨StdSimplex.map i.succAbove p, i, (StdSimplex.mem_range_map_iff i.succAbove _).mp
    ⟨p,rfl⟩ i (by simp [Fin.range_succAbove])⟩

private theorem face_read_eq (a : (∂Δ[n + 1] : SSet) ⟶ TopCat.toSSet.obj X)
    (i j : Fin (n + 2)) (p q : Simplex n) (he : facePoint i p = facePoint j q) :
    readSimplex (SSet.boundary.ι i ≫ a) p = readSimplex (SSet.boundary.ι j ≫ a) q := by
  obtain ⟨m, φ, _, w, hpos, hw⟩ := StdSimplex.exists_support_face_mono (facePoint i p).val
  have factor (k : Fin (n + 2)) (u : Simplex n) (h : facePoint i p = facePoint k u) :
      ∃ ψ : ⦋m⦌ ⟶ ⦋n⦌, ψ ≫ SimplexCategory.δ k = φ ∧ StdSimplex.map ψ w = u := by
    have hk : k ∉ Set.range ⇑φ.toOrderHom := by
      rw [StdSimplex.range_eq_support_of_map_strictly_positive hpos, hw, h]
      exact fun hne ↦ hne ((StdSimplex.mem_range_map_iff k.succAbove _).mp ⟨u, rfl⟩ k
        (by simp [Fin.range_succAbove]))
    let ψ := SimplexCategory.factor_δ φ k
    have hψ : ψ ≫ SimplexCategory.δ k = φ :=
      SimplexCategory.factor_δ_spec φ k (fun l hl ↦ hk ⟨l,hl⟩)
    refine ⟨ψ,hψ,StdSimplex.map_injective (Fin.succAbove_right_injective (p := k)) ?_⟩
    rw [← StdSimplex.map_comp]
    change StdSimplex.map ⇑(ψ ≫ SimplexCategory.δ k).toOrderHom w = (facePoint k u).val
    rw [hψ,hw,h]
  obtain ⟨ψ₁,hψ₁,rfl⟩ := factor i p rfl
  obtain ⟨τ,hτ,rfl⟩ := factor j q he
  have eq : SSet.stdSimplex.map ψ₁ ≫ SSet.boundary.ι.{v} i =
      SSet.stdSimplex.map τ ≫ SSet.boundary.ι j := by
    rw [← cancel_mono ∂Δ[n + 1].ι, Category.assoc, Category.assoc,
      SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    exact (SSet.stdSimplex.map_comp ψ₁ (SimplexCategory.δ i)).symm.trans
      ((congrArg SSet.stdSimplex.map (hψ₁.trans hτ.symm)).trans (SSet.stdSimplex.map_comp ..))
  rw [← read_comp, ← read_comp, ← Category.assoc, ← Category.assoc, eq]

private theorem face_onto (z : edges (n + 1)) : ∃ i p, facePoint i p = z := by
  obtain ⟨p,i,hi⟩ := z
  have h : p ∈ Set.range (StdSimplex.map i.succAbove) := by
    rw [StdSimplex.mem_range_map_iff, Fin.range_succAbove]
    simpa using hi
  obtain ⟨w,rfl⟩ := h
  exact ⟨i,w,rfl⟩

private theorem read_boundary (a : (∂Δ[n + 1] : SSet) ⟶ TopCat.toSSet.obj X) :
    ∃ A : C(edges (n + 1), X), ∀ i p,
      A (facePoint i p) = readSimplex (SSet.boundary.ι i ≫ a) p := by
  let q : C(Fin (n + 2) × Simplex n, edges (n + 1)) := ⟨fun z ↦ facePoint z.1 z.2, by
    apply continuous_prod_of_discrete_left.mpr; intro i
    exact (StdSimplex.continuous_map ℝ i.succAbove).subtype_mk _⟩
  have : T2Space (Simplex (n + 1)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).t2Space
  have hq : IsQuotientMap q := by
    refine .of_surjective_continuous ?_ q.continuous
    intro z
    obtain ⟨i,w,h⟩ := face_onto z
    exact ⟨(i,w), h⟩
  let F : C(Fin (n + 2) × Simplex n, X) :=
    ⟨fun z ↦ readSimplex (SSet.boundary.ι z.1 ≫ a) z.2,
      continuous_prod_of_discrete_left.mpr fun i ↦ (readSimplex (SSet.boundary.ι i ≫ a)).continuous⟩
  have hF : Function.FactorsThrough F q := by
    rintro ⟨i,p⟩ ⟨j,w⟩ h
    exact face_read_eq a i j p w h
  exact ⟨hq.lift F hF, fun i p ↦ DFunLike.congr_fun (hq.lift_comp F hF) (i,p)⟩

private theorem read_post (u : Δ[n] ⟶ TopCat.toSSet.obj X) (p : X ⟶ Y) (z : Simplex n) :
    readSimplex (u ≫ TopCat.toSSet.map p) z = p (readSimplex u z) := by
  unfold readSimplex
  rw [SSet.yonedaEquiv_comp]; rfl

private theorem lift_boundary (hf : IsWeakHomotopyEquivalence f) (n : ℕ) :
    HasLiftingProperty (SSet.boundary n).ι (TopCat.toSSet.map (endpoint f)) := by
  constructor
  intro a g sq
  have h : ∃ A : C(edges n, PathTotal f), (∀ z : edges n, endpoint f (A z) = readSimplex g z) ∧
      ∀ b : Δ[n] ⟶ TopCat.toSSet.obj (PathTotal f), (∀ z : edges n, readSimplex b z = A z) →
        (SSet.boundary n).ι ≫ b = a := by
    cases n with
    | zero =>
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have : IsEmpty (edges 0) := ⟨by
        rintro ⟨p,i,hi⟩; exact one_ne_zero ((StdSimplex.weights_apply_eq_one p i).symm.trans hi)⟩
      exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun z ↦ isEmptyElim z,
        fun _ _ ↦ SSet.boundary.hom_ext₀⟩
    | succ m =>
      obtain ⟨A,hA⟩ := read_boundary a
      refine ⟨A, ?_, ?_⟩
      · intro z; obtain ⟨i,p,rfl⟩ := face_onto z
        rw [hA, ← read_post, Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι]
        exact read_comp g (SimplexCategory.δ i) p
      · intro b hb
        apply SSet.boundary.hom_ext
        intro i
        rw [← Category.assoc, SSet.boundary.ι_ι]
        apply read_injective
        exact ContinuousMap.ext fun p ↦ (read_comp b (SimplexCategory.δ i) p).trans
          ((hb (facePoint i p)).trans (hA i p))
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨B,hB,hg⟩ := lift_simplex hf A (readSimplex g) ha
  let b : Δ[n] ⟶ TopCat.toSSet.obj (PathTotal f) :=
    SSet.yonedaEquiv.symm (((PathTotal f).toSSetObjEquiv _).symm B)
  have h : readSimplex b = B := by simp [readSimplex,b]
  refine CommSq.HasLift.mk' ⟨b, he b (by rw [h]; exact hB), read_injective ?_⟩
  apply ContinuousMap.ext; intro z
  rw [read_post,h,hg]

private theorem lift_realized {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    (hf : IsWeakHomotopyEquivalence f) : HasLiftingProperty (SSet.toTop.map i) (endpoint f) := by
  rw [sSetTopAdj.hasLiftingProperty_iff]
  have h : (MorphismProperty.monomorphisms _).rlp (TopCat.toSSet.map (endpoint f)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact lift_boundary hf n
  exact h i inferInstance

private theorem pushout_he {A B C P : TopCat.{v}} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (sq : IsPushout i j l r) [HasLiftingProperty i (endpoint i)] :
    ∃ e : ContinuousMap.HomotopyEquiv C P, e.toFun = r.hom := by
  let a : A ⟶ PathTotal i := TopCat.ofHom ⟨fun x ↦ ⟨(x,ContinuousMap.const _ (i x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.const'.continuous.comp i.hom.continuous)).subtype_mk _⟩
  have d : CommSq a i (endpoint i) (𝟙 B) := ⟨rfl⟩
  let b : B ⟶ A := TopCat.ofHom ⟨fun y ↦ (d.lift y).val.1, d.lift.hom.continuous.subtype_val.fst⟩
  have ib : i ≫ b = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun p : PathTotal i ↦ p.val.1) (ConcreteCategory.congr_hom d.fac_left x)
  let v := sq.desc (b ≫ j) (𝟙 _) (by rw [← Category.assoc,ib,Category.id_comp,Category.comp_id])
  have rv : r ≫ v = 𝟙 _ := sq.inr_desc _ _ _
  have lv : l ≫ v = b ≫ j := sq.inl_desc _ _ _
  let H : B ⟶ TopCat.of C(I,P) := TopCat.ofHom ⟨fun y ↦ l.hom.comp (d.lift y).val.2,
    l.hom.continuous_postcomp.comp d.lift.hom.continuous.subtype_val.snd⟩
  let R : C ⟶ TopCat.of C(I,P) := r ≫ TopCat.ofHom ContinuousMap.const'
  have h : i ≫ H = j ≫ R := by
    apply ConcreteCategory.hom_ext; intro x; apply ContinuousMap.ext; intro t
    change l ((d.lift (i x)).val.2 t) = r (j x)
    rw [show d.lift (i x) = a x from ConcreteCategory.congr_hom d.fac_left x]
    exact ConcreteCategory.congr_hom sq.w x
  let K := sq.desc H R h
  let ev (t : I) : TopCat.of C(I,P) ⟶ P := TopCat.ofHom ⟨fun p ↦ p t, continuous_eval_const _⟩
  have k0 : K ≫ ev 0 = v ≫ r := by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.inl_desc, ← Category.assoc, lv, Category.assoc, ← sq.w]
      exact ConcreteCategory.hom_ext _ _ fun y ↦ congrArg l (d.lift y).property
    · rw [← Category.assoc, sq.inr_desc, ← Category.assoc, rv, Category.id_comp]; rfl
  have k1 : K ≫ ev 1 = 𝟙 P := by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.inl_desc, Category.comp_id]
      exact ConcreteCategory.hom_ext _ _ fun y ↦
        congrArg l (ConcreteCategory.congr_hom d.fac_right y)
    · rw [← Category.assoc, sq.inr_desc, Category.comp_id]; rfl
  refine ⟨⟨r.hom, v.hom, ?_, ⟨{
    toFun z := K z.2 z.1
    continuous_toFun := continuous_eval.comp ((K.hom.continuous.comp continuous_snd).prodMk
      continuous_fst)
    map_zero_left := fun z ↦ ConcreteCategory.congr_hom k0 z
    map_one_left := fun z ↦ ConcreteCategory.congr_hom k1 z }⟩⟩,rfl⟩
  rw [show v.hom.comp r.hom = ContinuousMap.id C from
    ContinuousMap.ext (fun z ↦ ConcreteCategory.congr_hom rv z)]

public theorem realizesEquiv_of_pushout {A B C P : SSet.{v}} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (sq : IsPushout i j l r) [Mono i] (hi : WeakEquivalence i) :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj C) (SSet.toTop.obj P),
      e.toFun = (SSet.toTop.map r).hom := by
  have : PreservesColimits SSet.toTop.{v} := sSetTopAdj.leftAdjoint_preservesColimits
  have := lift_realized i hi
  exact pushout_he (sq.map SSet.toTop)

end

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
