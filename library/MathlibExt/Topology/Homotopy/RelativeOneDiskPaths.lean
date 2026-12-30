/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import MathlibExt.Topology.Homotopy.RelativeCubeDisk
import Mathlib.Topology.Subpath

/-!
# Moving the initial endpoint of a relative one-disk

Use the interval from its moving end to its marked end. A relative homotopy is a square;
its initial edge is in the subspace and its last edge is constant.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.1, p. 343 and Exercise 5, printed p. 358.
-/

public noncomputable section

open Set Metric ContinuousMap Topology
open scoped unitInterval
namespace RelativeHomotopy.OneDisk

variable {X : Type*} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)

private theorem axis_exists : ∃ e : I ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
    e 1 = s.val ∧ ∀ t, ‖(e t).val‖ = 1 ↔ t = 0 ∨ t = 1 := by
  obtain ⟨q, hq, hs, hf, hb⟩ := Cube.exists_relativeDiskQuotient 0
    (⟨s.val.val, mem_sphere_zero_iff_norm.mpr s.2⟩)
  let f (t : I) := q (fun _ => 0, t)
  have no (u : Fin 0 → I) : u ∉ Cube.boundary _ := fun ⟨i, _⟩ => Fin.elim0 i
  have he : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.mpr ⟨
    q.continuous.comp (continuous_const.prodMk continuous_id), fun a b h => by
      rcases (hf _ _).mp h with e | ⟨e,k⟩
      · exact congrArg Prod.snd e
      · exact (e.resolve_left (no _)).trans (k.resolve_left (no _)).symm,
    fun y => by
      obtain ⟨⟨u,t⟩,rfl⟩ := hq.surjective y
      exact ⟨t, congrArg (fun v => q (v,t)) (Subsingleton.elim _ _)⟩⟩
  refine ⟨he.homeomorph, Subtype.ext ((hs _).mpr (Or.inr rfl)), fun t => ?_⟩
  change ‖(f t).val‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, hb]
  simp only [no, false_or, or_comm]

private def axis := (axis_exists s).choose
private lemma axis_one : axis s 1 = s.val := (axis_exists s).choose_spec.1
private lemma axis_edge (t : I) : ‖(axis s t).val‖ = 1 ↔ t = 0 ∨ t = 1 :=
  (axis_exists s).choose_spec.2 t

private def disk {a : A} (p : Path a.val x.val) : DiskMap s x :=
  ⟨p.toContinuousMap.comp (.ofClass (axis s).symm), by
    constructor
    · intro z hz
      have m : ‖(axis s ((axis s).symm z)).val‖ = 1 := by rw [Homeomorph.apply_symm_apply]; exact hz
      change p ((axis s).symm z) ∈ A
      rcases (axis_edge s _).mp m with h | h
      · rw [h,p.source]; exact a.2
      · rw [h,p.target]; exact x.2
    · change p ((axis s).symm s.val) = _; rw [← axis_one s, Homeomorph.symm_apply_apply, p.target]⟩

/-- **A path from the subspace to the basepoint determines a relative one-disk class.**
Parameterize the unit one-disk by the interval with time one at its marked boundary point.
A path starting at any point of the subspace and ending at its basepoint then gives a
relative disk map: both boundary values lie in the subspace, but only the last is fixed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, p. 343, for the path description of the relative pointed set. -/
def ofPath {a : A} (p : Path a.val x.val) : DiskClass s x := (disk s x p).toClass

lemma exists_path (c : DiskClass s x) : ∃ (a : A) (p : Path a.val x.val), ofPath s x p = c := by
  obtain ⟨f,rfl⟩ := Quotient.mk_surjective c
  let a : A := ⟨f.val (axis s 0), f.2.1 ((axis_edge s 0).mpr (Or.inl rfl))⟩
  let p : Path a.val x.val := ⟨f.val.comp (.ofClass (axis s)), rfl, by
    change f.val (axis s 1) = _; rw [axis_one]; exact f.2.2⟩
  refine ⟨a,p,congrArg DiskMap.toClass ?_⟩
  apply Subtype.ext; ext z; exact congrArg f.val ((axis s).apply_symm_apply z)

private abbrev square {a b : A} (p : Path a.val x.val) (q : Path b.val x.val) :=
  p.toContinuousMap.HomotopicWith q.toContinuousMap (fun u => u 0 ∈ A ∧ u 1 = x.val)

private lemma disk_eq {a b : A} (p : Path a.val x.val) (q : Path b.val x.val) :
    ofPath s x p = ofPath s x q ↔ square x p q := by
  constructor
  · intro eq; obtain ⟨H⟩ := Quotient.exact eq
    refine ⟨{ toFun := fun z => H (z.1, axis s z.2)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk
                ((axis s).continuous.comp continuous_snd))
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro t; rw [H.apply_zero]; exact congrArg p ((axis s).symm_apply_apply t)
    · intro t; rw [H.apply_one]; exact congrArg q ((axis s).symm_apply_apply t)
    · intro t; refine ⟨(H.prop t).1 ((axis_edge s 0).mpr (Or.inl rfl)), ?_⟩
      change H (t,axis s 1) = _; rw [axis_one]; exact (H.prop t).2
  · rintro ⟨H⟩; apply Quotient.sound
    refine ⟨{ toFun := fun z => H (z.1,(axis s).symm z.2)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk
                ((axis s).symm.continuous.comp continuous_snd))
              map_zero_left := fun z => H.apply_zero _
              map_one_left := fun z => H.apply_one _
              prop' := ?_ }⟩
    intro t; constructor
    · intro z hz
      have m : ‖(axis s ((axis s).symm z)).val‖ = 1 := by rw [Homeomorph.apply_symm_apply]; exact hz
      change H (t,(axis s).symm z) ∈ A
      rcases (axis_edge s _).mp m with h | h
      · rw [h]; exact (H.prop t).1
      · rw [h, show H (t,1) = x.val from (H.prop t).2]; exact x.property
    · change H (t,(axis s).symm s.val) = _
      rw [← axis_one s, Homeomorph.symm_apply_apply]; exact (H.prop t).2

private lemma fixed {a : A} {p q : Path a.val x.val} (h : p.Homotopic q) : square x p q := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy, fun t => ⟨?_, H.target t⟩⟩⟩
  change H (t,0) ∈ A; rw [H.source]; exact a.property

lemma ofPath_congr {a : A} {p q : Path a.val x.val} (h : p.Homotopic q) :
    ofPath s x p = ofPath s x q := (disk_eq s x p q).2 (fixed x h)

@[simp] lemma ofPath_refl : ofPath s x (Path.refl x.val) = 0 := by
  apply congrArg DiskMap.toClass; apply Subtype.ext; exact ContinuousMap.ext fun _ => rfl

private lemma slide {a b : A} (u : Path a b) (q : Path b.val x.val) :
    square x ((u.map continuous_subtype_val).trans q) q := by
  let tail (t : I) : Path (u t).val b.val :=
    ((u.subpath t 1).map continuous_subtype_val).cast rfl (congrArg Subtype.val u.target.symm)
  have ht : Continuous (fun z : I × I => tail z.1 z.2) :=
    continuous_subtype_val.comp (u.subpath_continuous_family.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  apply HomotopicWith.trans (g := ((Path.refl b.val).trans q).toContinuousMap) _
    (fixed x (Path.Homotopic.refl_trans q))
  refine ⟨{ toFun := fun z => ((tail z.1).trans q) z.2
            continuous_toFun := Path.trans_continuous_family tail ht (fun _ => q)
              (q.continuous.comp continuous_snd)
            map_zero_left := ?_, map_one_left := ?_,
            prop' := fun t =>
              ⟨((tail t).trans q).source ▸ (u t).property, ((tail t).trans q).target⟩ }⟩
  · intro t; change ((tail 0).trans q) t = ((u.map continuous_subtype_val).trans q) t
    simp only [Path.trans_apply]; split_ifs <;> first | rfl | simp [tail, Path.subpath]
  · intro t; change ((tail 1).trans q) t = ((Path.refl b.val).trans q) t
    simp only [Path.trans_apply]; split_ifs <;> first | rfl | simp [tail, Path.subpath]

/-- **Two relative one-disk paths agree exactly up to an initial path in the subspace.**
Let $p:a\to x$ and $q:b\to x$ be paths in the ambient space, with $a,b,x$ in the subspace.
They have the same relative one-disk class precisely if there is a path $u:a\to b$ in the
subspace for which $p$ is homotopic with both ends fixed to first traversing $u$ and then $q$.
The subspace and ambient space need not be path connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.1, Exercise 5, printed p. 358, for the connected coset classification. This
representative criterion for arbitrary pairs is derived here. -/
theorem ofPath_eq_iff {a b : A} (p : Path a.val x.val) (q : Path b.val x.val) :
    ofPath s x p = ofPath s x q ↔ ∃ u : Path a b,
      p.Homotopic ((u.map continuous_subtype_val).trans q) := by
  rw [disk_eq]; constructor
  · rintro ⟨H⟩
    let u : Path a b := ⟨⟨fun t => ⟨H (t,0), (H.prop t).1⟩,
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext ((H.apply_zero 0).trans p.source), Subtype.ext ((H.apply_one 0).trans q.source)⟩
    let r := (H.toHomotopy.evalAt 1).cast p.target.symm q.target.symm
    have er : r = Path.refl x.val := by ext t; exact (H.prop t).2
    have side : (p.trans r).Homotopic ((u.map continuous_subtype_val).trans q) :=
      (Path.Homotopic.map_trans_evalAt H.toHomotopy Path.id).pathCast p.source.symm q.target.symm
    rw [er] at side; exact ⟨u,(Path.Homotopic.trans_refl p).symm.trans side⟩
  · rintro ⟨u,h⟩; exact (fixed x h).trans (slide x u q)

-- Representative form of postcomposition; no second induced-map API for disk classes.
lemma post_ofPath {Y : Type*} [TopologicalSpace Y] {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B)
    {a : A} (p : Path a.val x.val) (v : DiskMap s x) (hv : ofPath s x p = v.toClass) :
    ofPath s (⟨f x,hf x.property⟩ : B) (a := ⟨f a,hf a.property⟩) (p.map f.continuous) =
      DiskMap.toClass (s := s) (x := (⟨f x,hf x.property⟩ : B))
        ⟨f.comp v.val, hf.comp v.2.1, congrArg f v.2.2⟩ := by
  obtain ⟨H⟩ := Quotient.exact hv
  apply Quotient.sound
  exact ⟨⟨(Homotopy.refl f).comp H.toHomotopy, fun t =>
    ⟨hf.comp (H.prop t).1, congrArg f (H.prop t).2⟩⟩⟩

end RelativeHomotopy.OneDisk
