/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.LoopRepresentatives
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-! # The ambiguity of change of basepoint

Two tracks may induce the same change of basepoint without being endpoint-homotopic.
The obstruction is their return loop modulo the center; for agreement on a family of
marked loops one needs its centralizer instead. All transports below are Mathlib's
change-of-basepoint isomorphism on the fundamental group itself.
-/

public noncomputable section

open CategoryTheory FundamentalGroup Function
namespace FundamentalGroup.Transport

variable {X : Type*} [TopologicalSpace X] {x y z : X}

private abbrev track (p : Path x y) : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk p)

/- Travel along the first path, then return along the second. -/
def difference (p q : Path x y) : FundamentalGroup X x :=
  fromPath (.mk (p.trans q.symm))

private lemma conj_difference (p q : Path x y) (a : FundamentalGroup X x) :
    ((track p ≪≫ (track q).symm).conj a) = difference p q * a * (difference p q)⁻¹ := by
  let e := track p ≪≫ (track q).symm
  have h : (difference p q).asHom = e.hom := rfl
  have hi : (difference p q)⁻¹.asHom = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id, ← h]; exact congrArg End.asHom (inv_mul_cancel (difference p q))
  apply End.ext
  change e.inv ≫ a.asHom ≫ e.hom = (difference p q)⁻¹.asHom ≫ a.asHom ≫ (difference p q).asHom
  rw [h, hi]

private lemma eq_on_loop (p q : Path x y) (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p a = fundamentalGroupMulEquivOfPath q a ↔
      a * difference p q = difference p q * a := by
  change (track p).conj a = (track q).conj a ↔ _
  rw [← ((track q).symm.conj.injective.eq_iff), Iso.symm_self_conj, ← Iso.trans_conj,
    conj_difference, mul_inv_eq_iff_eq_mul, eq_comm]

/-- **Two changes of basepoint agree on marked loops exactly up to a centralizer.**
For paths $p,q:x\to y$, transport agrees on every loop class in a set $S$ at $x$
if and only if traveling out along $p$ and back along $q$ gives a class in the
centralizer of $S$. The paths need not be homotopic, and $S$ need not be a subgroup.

Source: Derived here from the change-of-basepoint formula in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Proposition 1.5, p. 28, for the question posed as an exercise in
§1.1, Exercise 3, p. 38. -/
theorem agree_on_iff (p q : Path x y) (S : Set (FundamentalGroup X x)) :
    Set.EqOn (fundamentalGroupMulEquivOfPath p) (fundamentalGroupMulEquivOfPath q) S ↔
      difference p q ∈ Subgroup.centralizer S := by
  simp only [Set.EqOn, Subgroup.mem_centralizer_iff, eq_on_loop]

/-- **Two paths induce the same basepoint isomorphism exactly up to a central loop.**
For specific paths from $x$ to $y$, the induced isomorphisms of fundamental groups
are equal if and only if the loop following the first path and returning along the
second is central at $x$. This needs no connectivity assumption on the space.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38, using Proposition 1.5, p. 28. -/
theorem eq_iff (p q : Path x y) :
    fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q ↔
      difference p q ∈ Subgroup.center (FundamentalGroup X x) := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h a ↦ (eq_on_loop p q a).mp (DFunLike.congr_fun h a),
    fun h ↦ MulEquiv.ext fun a ↦ (eq_on_loop p q a).mpr (h a)⟩

private def prepend (r : Path x y) (a : FundamentalGroup X x) := (loopRepresentative a).trans r

private lemma diff_prepend (r : Path x y) (a b : FundamentalGroup X x) :
    difference (prepend r b) (prepend r a) = a⁻¹ * b := by
  apply End.ext
  change (Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _).symm =
    b.toPath.trans a.toPath.symm
  rw [← Path.Homotopic.Quotient.mk_symm, show (prepend r a).symm = _ from
    Path.trans_symm (loopRepresentative a) r]
  simp only [prepend, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    mk_loopRepresentative, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk r),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private lemma prepend_returns (r p : Path x y) :
    (prepend r (difference p r)).Homotopic p := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [prepend, Path.Homotopic.Quotient.mk_trans, mk_loopRepresentative]
  let u := Path.Homotopic.Quotient.mk r
  change ((Path.Homotopic.Quotient.mk p).trans u.symm).trans u = _
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- **Endpoint independence at one joined pair detects an abelian vertex group.**
Given even one reference path from $x$ to $y$, all paths from $x$ to $y$ give the
same change of basepoint if and only if the fundamental group at $x$ is abelian.
The existence of a reference path matters: comparisons between unjoined points
are vacuous.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38, which assumes the whole space path-connected. -/
theorem at_pair_iff (r : Path x y) :
    (∀ p q : Path x y, fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q) ↔
      IsMulCommutative (FundamentalGroup X x) := by
  constructor
  · intro h
    apply Subgroup.center_eq_top_iff.mp
    apply top_unique; intro a _
    have ha := (eq_iff ..).mp (h (prepend r a) (prepend r 1))
    simpa only [diff_prepend, inv_one, one_mul] using ha
  · intro h p q; rw [eq_iff, Subgroup.center_eq_top]; exact Subgroup.mem_top _

/-- **Basepoint change depends only on endpoints if and only if the group is abelian.**
In a path-connected space, all changes of basepoint depend only on the two endpoints
exactly when the fundamental group at a single chosen point is abelian.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38. The isomorphism is Proposition 1.5, p. 28. -/
theorem endpoint_independence_iff [PathConnectedSpace X] (x : X) :
    (∀ (a b : X) (p q : Path a b), fundamentalGroupMulEquivOfPath p =
      fundamentalGroupMulEquivOfPath q) ↔ IsMulCommutative (FundamentalGroup X x) := by
  refine ⟨fun h ↦ (at_pair_iff (Path.refl x)).mp (h x x), fun h a b p q ↦ ?_⟩
  let e := fundamentalGroupMulEquivOfPathConnected x a
  exact (at_pair_iff p).mpr e.surjective.isMulCommutative p q


private lemma of_homotopic {p q : Path x y} (h : p.Homotopic q) :
    fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q :=
  congrArg (fun a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y ↦
    ((Groupoid.isoEquivHom _ _).symm a).conj) (Path.Homotopic.Quotient.eq.mpr h)

private lemma diff_one_iff (p q : Path x y) : difference p q = 1 ↔ p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq]
  change End.of ((track p).hom ≫ (track q).inv) = 1 ↔ (track p).hom = (track q).hom
  rw [← cancel_mono (track q).inv, Iso.hom_inv_id]
  exact ⟨congrArg End.asHom, fun h ↦ End.ext h⟩

/-- **Transport distinguishes path classes exactly when the center is trivial.**
For joined points $x,y$, the induced isomorphism uniquely determines the homotopy
class of the path relative to its endpoints if and only if the center at $x$ is
trivial. This is distinct from endpoint independence: that holds when the center is
the entire group.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38; Proposition 1.5, p. 28. -/
theorem faithful_iff (r : Path x y) :
    (∀ p q : Path x y, fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q →
      p.Homotopic q) ↔ Subgroup.center (FundamentalGroup X x) = ⊥ := by
  constructor
  · intro h; apply bot_unique; intro a ha
    have hc : difference (prepend r a) (prepend r 1) ∈ Subgroup.center _ := by
      simpa only [diff_prepend, inv_one, one_mul] using ha
    have e := (diff_one_iff ..).mpr (h _ _ ((eq_iff ..).mpr hc))
    simpa only [diff_prepend, inv_one, one_mul, Subgroup.mem_bot] using e
  · intro h p q e; apply (diff_one_iff ..).mp
    simpa only [h, Subgroup.mem_bot] using (eq_iff ..).mp e

private def chart {T : Type*} (F : Path x y → T) (H : Subgroup (FundamentalGroup X x))
    (eqF : ∀ p q, F q = F p ↔ difference p q ∈ H)
    (homF : ∀ {p q}, p.Homotopic q → F p = F q) (r : Path x y) :
    FundamentalGroup X x ⧸ H ≃ Set.range F := by
  let v (a : FundamentalGroup X x) := Set.rangeFactorization F (prepend r a)
  have hv : Surjective v := by
    rintro ⟨_, p, rfl⟩; exact ⟨difference p r, Subtype.ext (homF (prepend_returns r p))⟩
  refine (Quotient.congrRight (r := QuotientGroup.leftRel H) (r' := Setoid.ker v) ?_).trans
    (Setoid.quotientKerEquivOfSurjective v hv)
  intro a b
  rw [QuotientGroup.leftRel_apply]; change _ ↔ v a = v b
  rw [Subtype.ext_iff]; change _ ↔ F (prepend r a) = F (prepend r b)
  rw [eqF, diff_prepend]

/-- **The central quotient parametrizes the actual changes of basepoint.**
After choosing a reference path $r:x\to y$, the cosets of the center of $\pi_1(X,x)$
are in bijection with those isomorphisms to $\pi_1(X,y)$ induced by paths. The coset
of $a$ gives the transport along a loop representing $a$ followed by $r$. There is
no assertion that every abstract isomorphism is realized by a path.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38; Proposition 1.5, p. 28. -/
def coordinates (r : Path x y) : FundamentalGroup X x ⧸ Subgroup.center _ ≃
    Set.range (fun p : Path x y ↦ fundamentalGroupMulEquivOfPath p) :=
  chart _ _ (fun p q ↦ eq_comm.trans (eq_iff p q)) (fun h ↦ of_homotopic h) r

theorem coordinates_mk (r : Path x y) (a : FundamentalGroup X x) :
    (coordinates r a).val = fundamentalGroupMulEquivOfPath ((loopRepresentative a).trans r) := by
  rfl

theorem coordinates_path (r p : Path x y) :
    (coordinates r (difference p r)).val = fundamentalGroupMulEquivOfPath p :=
  of_homotopic (prepend_returns r p)

/-- **Changing the reference path translates central-quotient coordinates.**
Write $uv$ for traversing $v$ first and then $u$, unlike Hatcher's traversal-order product.
Let $d(r,s)$ follow $r$ and return along $s$. A coordinate $a$ relative to the reference
path $r$ becomes $d(r,s)a$ relative to $s$. For general joined endpoints this parametrization
uses a chosen reference path. When the endpoints coincide, the constant path supplies the
identity origin.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38; Proposition 1.5, p. 28. -/
theorem reference_change (r s : Path x y) (a : FundamentalGroup X x) :
    coordinates r a = coordinates s (difference r s * a) := by
  have hd : difference (prepend r a) s = difference r s * a := by
    apply End.ext
    change ((Path.Homotopic.Quotient.mk (loopRepresentative a)).trans
      (Path.Homotopic.Quotient.mk r)).trans (Path.Homotopic.Quotient.mk s).symm = _
    rw [mk_loopRepresentative, Path.Homotopic.Quotient.trans_assoc]; rfl
  apply Subtype.ext; rw [← hd, coordinates_path, coordinates_mk]; rfl

variable {G : Type*} [Group G]

abbrev post (φ : G →* FundamentalGroup X x) (p : Path x y) : G →* FundamentalGroup X y :=
  (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp φ

private lemma post_eq (φ : G →* FundamentalGroup X x) (p q : Path x y) :
    post φ p = post φ q ↔ difference p q ∈ Subgroup.centralizer (φ.range : Set _) := by
  rw [← agree_on_iff]
  exact ⟨fun h _ ⟨a, e⟩ ↦ e ▸ DFunLike.congr_fun h a,
    fun h ↦ MonoidHom.ext fun a ↦ h (Set.mem_range_self a)⟩

/-- **Transporting a marked homomorphism is parametrized by centralizer cosets.**
For a homomorphism into the group at $x$, change the target basepoint by paths
from $x$ to $y$ and fix a reference path. Write $uv$ for traversing $v$ first and
then $u$, unlike Hatcher's traversal-order product. Two classes $a,b$ give the same
transported homomorphism exactly when $a^{-1}b$ centralizes the original image.
These are the left cosets of its centralizer, which need not be normal.

Source: Derived here from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 3, p. 38; Proposition 1.5, p. 28. -/
def markedCoordinates (φ : G →* FundamentalGroup X x) (r : Path x y) :
    FundamentalGroup X x ⧸ Subgroup.centralizer (φ.range : Set _) ≃
      Set.range (fun p : Path x y ↦ post φ p) :=
  chart _ _ (fun p q ↦ eq_comm.trans (post_eq φ p q))
    (fun h ↦ congrArg (fun e : FundamentalGroup X x ≃* FundamentalGroup X y ↦
      e.toMonoidHom.comp φ) (of_homotopic h)) r

theorem markedCoordinates_path (φ : G →* FundamentalGroup X x) (r p : Path x y) :
    (markedCoordinates φ r (difference p r)).val = post φ p :=
  congrArg (fun e : FundamentalGroup X x ≃* FundamentalGroup X y ↦ e.toMonoidHom.comp φ)
    (of_homotopic (prepend_returns r p))


/-- **Setwise transport uses a normalizer rather than a centralizer.**
Two paths give the same transported subset of the fundamental group exactly when
their difference loop normalizes the original subset. For a subgroup this asks
only for equality of image subgroups, not agreement on individual loops.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Proposition 1.5, p. 28, and the question posed as an exercise in
§1.1, Exercise 3, p. 38. -/
theorem image_eq_iff (p q : Path x y) (S : Set (FundamentalGroup X x)) :
    fundamentalGroupMulEquivOfPath p '' S = fundamentalGroupMulEquivOfPath q '' S ↔
      difference p q ∈ Subgroup.normalizer S := by
  have comp : ((track q).symm.conj) ∘ (track p).conj = MulAut.conj (difference p q) := by
    funext a; rw [Function.comp_apply, ← Iso.trans_conj]; exact conj_difference p q a
  rw [Subgroup.mem_normalizer_iff_conj_image_eq, ← comp, Set.image_comp]
  change (track p).conj '' S = (track q).conj '' S ↔ _
  rw [← (Set.image_injective.mpr (track q).symm.conj.injective).eq_iff]
  simp only [← Set.image_comp, show ((track q).symm.conj) ∘ (track q).conj = id from
    funext (fun a ↦ (track q).symm_self_conj a), Set.image_id]

variable {Y : Type*} [TopologicalSpace Y] {f g : C(X, Y)}

/-- **Which changes of basepoint identify the maps induced by a homotopy?**
For a homotopy from $f$ to $g$, its track at $x$ transports $f_*$ to $g_*$.
Another path with the same endpoints gives exactly the same induced homomorphism
if and only if its difference from that track centralizes the image of $f_*$.
This tests the induced homomorphisms; it does not assert a homotopy with the other track.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37 (the homotopy track); the centralizer
test is derived here from the question posed as an exercise in §1.1, Exercise 3, p. 38. -/
theorem homotopy_iff (H : f.Homotopy g) (x : X) (p : Path (f x) (g x)) :
    post (map f x) p = map g x ↔
      difference p (H.evalAt x) ∈ Subgroup.centralizer ((map f x).range : Set _) := by
  have he : post (map f x) (H.evalAt x) = map g x :=
    MonoidHom.ext (map_homotopy_naturality H x)
  rw [← he, post_eq]

end FundamentalGroup.Transport
