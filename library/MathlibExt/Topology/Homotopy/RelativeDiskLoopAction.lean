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
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic
import MathlibExt.Topology.Homotopy.RelativeOneDiskPaths
import Mathlib.Analysis.Normed.Module.Connected

/-! # The ambient loop action on relative one-disks

The interval model and its moving-endpoint equality criterion are those of
`Topology/Homotopy/RelativeOneDiskPaths.lean` (ATLAS #46908). The disk classes themselves
are the existing ones, not a new quotient.
-/
noncomputable section
open Set Metric Function CategoryTheory ContinuousMap Topology
namespace RelativeHomotopy.Endpoint
open OneDisk
variable {X : Type*} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)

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
  obtain ⟨f, hf, hs⟩ := d
  obtain rfl : ⟨f s.val, hf s.2⟩ = x := Subtype.ext hs
  let B : Set (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := {z | ‖z.val‖ = 1}
  let z : B := ⟨⟨-s.val.val, mem_closedBall_zero_iff.mpr (by rw [norm_neg, s.2])⟩,
    (norm_neg _).trans s.2⟩
  let v : DiskMap s (A := B) s := ⟨.id _, mapsTo_id _, rfl⟩
  obtain ⟨a, p, hp⟩ := exists_path s (A := B) s v.toClass
  have read : fromPath s _ (.mk _) = DiskMap.toClass ⟨f, hf, hs⟩ := post_ofPath s _ f hf p v hp
  rw [← read, boundary_path]
  have abs_coord (y : B) : |y.val.val 0| = 1 := by
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using (show ‖y.val.val‖ = 1 from y.2)
  -- The path of the identity disk starts at a rim point: the mark `s` or its antipode `z`.
  -- If at the mark, then that disk is null, and its null homotopy carries `z` to `s` in the rim.
  rcases abs_eq_abs.mp ((abs_coord a).trans (abs_coord s).symm) with h | h
  · obtain rfl : s = a := Subtype.ext (Subtype.ext (by ext i; fin_cases i; exact h.symm))
    have := contractibleSpace_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) zero_le_one
    have h0 : v.toClass = 0 := hp.symm.trans ((ofPath_congr s (A := B) s
      (SimplyConnectedSpace.paths_homotopic p (.refl _))).trans (ofPath_refl s _))
    obtain ⟨H⟩ := Quotient.exact h0
    let u : Path (⟨f z, hf z.2⟩ : A) ⟨f s.val, hf s.2⟩ :=
      ⟨⟨fun t => ⟨f (H (t, z)), hf ((H.prop t).1 z.2)⟩, by fun_prop⟩,
        Subtype.ext (congrArg f (H.apply_zero z)), Subtype.ext (congrArg f (H.apply_one z))⟩
    exact (ZerothHomotopy.sound u).symm
  · obtain rfl : z = a := Subtype.ext (Subtype.ext (by ext i; fin_cases i; exact h.symm))
    rfl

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
