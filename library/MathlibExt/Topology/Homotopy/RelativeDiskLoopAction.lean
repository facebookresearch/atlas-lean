/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Tactic
import MathlibExt.Topology.Homotopy.RelativeCubeDisk
import Mathlib.Topology.Subpath

/-! # The ambient loop action on relative one-disks

The private interval model and its moving-endpoint equality criterion are adapted from
ATLAS #46908, `Topology/Homotopy/RelativeOneDiskPaths.lean`. The disk classes themselves
are the existing ones, not a new quotient.
-/
noncomputable section
open Set Metric Function CategoryTheory ContinuousMap Topology
open scoped unitInterval
namespace RelativeHomotopy.Endpoint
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
      rcases (hf _ _).mp h with e | ⟨e, k⟩
      · exact congrArg Prod.snd e
      · exact (e.resolve_left (no _)).trans (k.resolve_left (no _)).symm,
    fun y => by
      obtain ⟨⟨u, t⟩, rfl⟩ := hq.surjective y
      exact ⟨t, congrArg (fun v => q (v, t)) (Subsingleton.elim _ _)⟩⟩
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
      · rw [h, p.source]; exact a.2
      · rw [h, p.target]; exact x.2
    · change p ((axis s).symm s.val) = _; rw [← axis_one s, Homeomorph.symm_apply_apply, p.target]⟩

private def ofPath {a : A} (p : Path a.val x.val) : DiskClass s x := (disk s x p).toClass

private lemma exists_path (c : DiskClass s x) : ∃ (a : A)
    (p : Path a.val x.val), ofPath s x p = c := by
  obtain ⟨f, rfl⟩ := Quotient.mk_surjective c
  let a : A := ⟨f.val (axis s 0), f.2.1 ((axis_edge s 0).mpr (Or.inl rfl))⟩
  let p : Path a.val x.val := ⟨f.val.comp (.ofClass (axis s)), rfl, by
    change f.val (axis s 1) = _; rw [axis_one]; exact f.2.2⟩
  refine ⟨a, p, congrArg DiskMap.toClass ?_⟩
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
      change H (t, axis s 1) = _; rw [axis_one]; exact (H.prop t).2
  · rintro ⟨H⟩; apply Quotient.sound
    refine ⟨{ toFun := fun z => H (z.1, (axis s).symm z.2)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk
                ((axis s).symm.continuous.comp continuous_snd))
              map_zero_left := fun z => H.apply_zero _
              map_one_left := fun z => H.apply_one _
              prop' := ?_ }⟩
    intro t; constructor
    · intro z hz
      have m : ‖(axis s ((axis s).symm z)).val‖ = 1 := by rw [Homeomorph.apply_symm_apply]; exact hz
      change H (t, (axis s).symm z) ∈ A
      rcases (axis_edge s _).mp m with h | h
      · rw [h]; exact (H.prop t).1
      · rw [h, show H (t, 1) = x.val from (H.prop t).2]; exact x.property
    · change H (t, (axis s).symm s.val) = _
      rw [← axis_one s, Homeomorph.symm_apply_apply]; exact (H.prop t).2

private lemma fixed {a : A} {p q : Path a.val x.val} (h : p.Homotopic q) : square x p q := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy, fun t => ⟨?_, H.target t⟩⟩⟩
  change H (t, 0) ∈ A; rw [H.source]; exact a.property

private lemma ofPath_congr {a : A} {p q : Path a.val x.val} (h : p.Homotopic q) :
    ofPath s x p = ofPath s x q := (disk_eq s x p q).2 (fixed x h)

private lemma ofPath_refl : ofPath s x (Path.refl x.val) = 0 := by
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

private theorem ofPath_eq_iff {a b : A} (p : Path a.val x.val) (q : Path b.val x.val) :
    ofPath s x p = ofPath s x q ↔ ∃ u : Path a b,
      p.Homotopic ((u.map continuous_subtype_val).trans q) := by
  rw [disk_eq]; constructor
  · rintro ⟨H⟩
    let u : Path a b := ⟨⟨fun t => ⟨H (t, 0), (H.prop t).1⟩,
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext ((H.apply_zero 0).trans p.source), Subtype.ext ((H.apply_one 0).trans q.source)⟩
    let r := (H.toHomotopy.evalAt 1).cast p.target.symm q.target.symm
    have er : r = Path.refl x.val := by ext t; exact (H.prop t).2
    have side : (p.trans r).Homotopic ((u.map continuous_subtype_val).trans q) :=
      (Path.Homotopic.map_trans_evalAt H.toHomotopy Path.id).pathCast p.source.symm q.target.symm
    rw [er] at side; exact ⟨u, (Path.Homotopic.trans_refl p).symm.trans side⟩
  · rintro ⟨u, h⟩; exact (fixed x h).trans (slide x u q)

/-- **An ambient path class ending at the mark determines a relative one-disk.**
Run the path from a point of the subspace to the marked point, with time one at the
marked disk endpoint. Homotopies fixing both path endpoints induce the same disk class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022, §4.1, pp.
343–344 (relative one-disks and their boundary). -/
public def fromPath {a : A} (p : Path.Homotopic.Quotient a.val x.val) : DiskClass s x :=
  Quotient.liftOn p (ofPath s x) (fun _ _ h ↦ ofPath_congr s x h)

public theorem represents (c : DiskClass s x) :
    ∃ (a : A) (p : Path.Homotopic.Quotient a.val x.val), fromPath s x p = c := by
  obtain ⟨a, p, h⟩ := exists_path s x c
  exact ⟨a,.mk p, h⟩

private theorem path_eq {a b : A} (p : Path.Homotopic.Quotient a.val x.val)
    (q : Path.Homotopic.Quotient b.val x.val) : fromPath s x p = fromPath s x q ↔
      ∃ u : Path.Homotopic.Quotient a b, p = (u.map (ContinuousMap.subtypeVal A)).trans q := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨t, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  change ofPath s x r = ofPath s x t ↔ _
  rw [ofPath_eq_iff]; constructor
  · rintro ⟨u, hr⟩; exact ⟨.mk u, Quotient.sound hr⟩
  · rintro ⟨u, hr⟩; obtain ⟨v, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    exact ⟨v, Quotient.exact hr⟩

public theorem from_refl : fromPath s x (.refl x.val) = 0 := ofPath_refl s x

private def pick (c : DiskClass s x) := (represents s x c).choose
private def rep (c : DiskClass s x) := (represents s x c).choose_spec.choose
private theorem rep_eq (c : DiskClass s x) : fromPath s x (a := pick s x c) (rep s x c) = c :=
  (represents s x c).choose_spec.choose_spec
private def append (g : FundamentalGroup X x.val) (c : DiskClass s x) :=
  fromPath s x ((rep s x c).trans g.toPath)
private lemma append_path (g : FundamentalGroup X x.val) {a : A}
    (p : Path.Homotopic.Quotient a.val x.val) :
    append s x g (fromPath s x p) = fromPath s x (p.trans g.toPath) := by
  let c := fromPath s x p
  obtain ⟨u, hu⟩ := (path_eq s x (rep s x c) p).mp (rep_eq s x c)
  apply (path_eq s x ..).mpr; refine ⟨u,?_⟩
  rw [hu]; exact Path.Homotopic.Quotient.trans_assoc ..

/-- **Ambient loops act on relative one-disks by appending at the fixed end.**
An ambient loop based at the mark acts by traversing the relative path first and then
the loop. This is a left action with right-factor-first multiplication in the native
fundamental group. It does not require either space to be path-connected.

Source: Derived here using the path model on pp. 343–344 of A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, for the exactness posed as an exercise there
in §4.1, Exercise 8, p. 358. -/
public def loopAction : FundamentalGroup X x.val →* Function.End (DiskClass s x) where
  toFun := append s x
  map_one' := by
    funext c; obtain ⟨a, p, rfl⟩ := represents s x c
    rw [append_path]; exact congrArg (fromPath s x (a := a)) (Path.Homotopic.Quotient.trans_refl p)
  map_mul' g h := by
    funext c; obtain ⟨a, p, rfl⟩ := represents s x c
    change append s x (g * h) _ = append s x g (append s x h _)
    rw [append_path, append_path, append_path]
    exact congrArg (fromPath s x (a := a))
      (Path.Homotopic.Quotient.trans_assoc p h.toPath g.toPath).symm

public instance instMulAction : MulAction (FundamentalGroup X x.val) (DiskClass s x) :=
  MulAction.ofEndHom (loopAction s x)

public theorem smul_path (g : FundamentalGroup X x.val) {a : A}
    (p : Path.Homotopic.Quotient a.val x.val) :
    g • fromPath s x p = fromPath s x (p.trans g.toPath) := append_path s x g p

/-- **The moving endpoint component of a relative one-disk.**
The boundary in degree one is the path component in the subspace of the endpoint
opposite the fixed mark, not its path component in the ambient space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022, §4.1, pp.
343–344 (the boundary of a relative disk). -/
public def boundary (c : DiskClass s x) : ZerothHomotopy A := .mk (pick s x c)

public theorem boundary_path {a : A} (p : Path.Homotopic.Quotient a.val x.val) :
    boundary s x (fromPath s x p) = ZerothHomotopy.mk a := by
  obtain ⟨u, _⟩ := (path_eq s x _ p).mp (rep_eq s x _)
  obtain ⟨v, _⟩ := Path.Homotopic.Quotient.mk_surjective u; exact ZerothHomotopy.sound v

public theorem boundary_zero : boundary s x 0 = ZerothHomotopy.mk x :=
  from_refl s x ▸ boundary_path s x (.refl x.val)

/-- **On a disk representative the boundary reads the antipode of the marked endpoint.**
For a map of triples on a one-dimensional Euclidean disk, evaluate it at the negative
of the marked rim point. Its path component in the subspace is the boundary class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022, §4.1, pp.
343–344. -/
public theorem boundary_disk (d : DiskMap s x) : boundary s x d.toClass =
    ZerothHomotopy.mk (⟨d.val ⟨-s.val.val, mem_closedBall_zero_iff.mpr (by rw [norm_neg, s.2])⟩,
      d.2.1 (by change ‖-s.val.val‖ = 1; rw [norm_neg, s.2])⟩ : A) := by
  let z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-s.val.val, mem_closedBall_zero_iff.mpr (by rw [norm_neg, s.2])⟩
  have hz : z ≠ s.val := by
    intro h; have he : -s.val.val = s.val.val := congrArg Subtype.val h
    have h0 : s.val.val = 0 := by
      ext i; have k := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y i) he
      change - (s.val.val i) = s.val.val i at k; change s.val.val i = 0; linarith
    have hn := s.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have rz := (axis s).apply_symm_apply z
  have side := (axis_edge s ((axis s).symm z)).mp (by rw [rz]; exact (norm_neg _).trans s.2)
  have left : axis s 0 = z := by
    rcases side with h | h
    · simpa only [h] using rz
    · exact (hz (rz.symm.trans ((congrArg (axis s) h).trans (axis_one s)))).elim
  let a : A := ⟨d.val (axis s 0), d.2.1 ((axis_edge s 0).mpr (Or.inl rfl))⟩
  let p : Path a.val x.val :=
    ⟨d.val.comp (.ofClass (axis s)), rfl, by
      change d.val (axis s 1) = _
      rw [axis_one]; exact d.2.2⟩
  have read : fromPath s x (.mk p) = d.toClass := by
    apply congrArg DiskMap.toClass; apply Subtype.ext; ext y
    exact congrArg d.val ((axis s).apply_symm_apply y)
  rw [← read, boundary_path]; apply congrArg ZerothHomotopy.mk
  exact Subtype.ext (congrArg d.val left)

local notation "G" => FundamentalGroup X x.val
private lemma cancel_path {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient a c) : p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]
private lemma cancel_back {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- **Ambient loop orbits are exactly the fibers of the moving endpoint component.**
Two relative one-disks lie in the same orbit precisely when their moving endpoints lie
in the same path component of the subspace. No connectedness of the subspace or ambient
space is required; this also describes fibers away from the distinguished component.

Source: Derived here using the path description on pp. 343–344 of A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, for the exactness posed as an exercise there
in §4.1, Exercise 8, p. 358. -/
public theorem orbit_eq (c : DiskClass s x) : MulAction.orbit G c =
    (boundary s x) ⁻¹' {boundary s x c} := by
  obtain ⟨a, p, rfl⟩ := represents s x c
  ext d; obtain ⟨b, q, rfl⟩ := represents s x d
  change (∃ g : G, g • fromPath s x p = fromPath s x q) ↔ boundary s x _ = boundary s x _
  rw [boundary_path, boundary_path]; constructor
  · rintro ⟨g, h⟩; rw [smul_path] at h; obtain ⟨u, _⟩ := (path_eq s x ..).mp h
    obtain ⟨r, _⟩ := Path.Homotopic.Quotient.mk_surjective u; exact (ZerothHomotopy.sound r).symm
  · intro same; obtain ⟨u⟩ := (Quotient.exact same.symm : Joined a b)
    let v := (Path.Homotopic.Quotient.mk u).map (ContinuousMap.subtypeVal A)
    let g : G := .fromPath (p.symm.trans (v.trans q))
    refine ⟨g,?_⟩; rw [smul_path, path_eq]; refine ⟨.mk u,?_⟩
    change p.trans (p.symm.trans (v.trans q)) = v.trans q
    exact cancel_path p (v.trans q)


variable {a : A} (p : Path a.val x.val)
private lemma transport_read (k : FundamentalGroup A a) :
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p)
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) a k)).toPath =
    (.mk p : Path.Homotopic.Quotient a.val x.val).symm.trans
      ((k.toPath.map (ContinuousMap.subtypeVal A)).trans (.mk p)) := rfl

/-- **A disk's stabilizer is the subspace loop image transported along that disk.**
Represent a relative disk by an ambient path from $a$ in the subspace to the mark $x$.
Its stabilizer under the ambient loop action at $x$ is the image of the subspace loops
at $a$, after inclusion and change of basepoint along that very path. This applies to
any reachable subspace component, not just the marked one.

Source: Derived here using the path description on pp. 343–344 of A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, for the exactness posed as an exercise there
in §4.1, Exercise 8, p. 358. -/
public theorem stabilizer_path : MulAction.stabilizer G (fromPath s x (.mk p)) =
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) a)).range := by
  ext g; change g • fromPath s x (.mk p) = fromPath s x (.mk p) ↔ ∃ k : FundamentalGroup A a, _ = g
  rw [smul_path, path_eq]
  let r := Path.Homotopic.Quotient.mk p
  constructor
  · rintro ⟨u, hu⟩; refine ⟨FundamentalGroup.fromPath u, CategoryTheory.End.ext ?_⟩
    change ((FundamentalGroup.fundamentalGroupMulEquivOfPath p)
      (FundamentalGroup.map (.subtypeVal A) a (.fromPath u))).toPath = g.toPath
    rw [transport_read]; change r.symm.trans ((u.map (ContinuousMap.subtypeVal A)).trans r) = _
    have hh : r.trans g.toPath = (u.map (.subtypeVal A)).trans r := hu
    exact (congrArg r.symm.trans hh.symm).trans (cancel_back r g.toPath)
  · rintro ⟨k, rfl⟩; refine ⟨k.toPath,?_⟩
    change r.trans (((FundamentalGroup.fundamentalGroupMulEquivOfPath p)
      (FundamentalGroup.map (.subtypeVal A) a k)).toPath) = _
    rw [transport_read]
    change r.trans (r.symm.trans ((k.toPath.map (ContinuousMap.subtypeVal A)).trans r)) = _
    exact cancel_path r _


end RelativeHomotopy.Endpoint
end
