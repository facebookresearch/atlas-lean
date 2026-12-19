/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# From the folded triangle to the twisted strip

Cut the unit triangle $0\le l\le r\le1$ on $l+r=1$. Its two pieces give the two
triangles of a square cut on $u+v=1$. Passing through either cut applies exactly the gluing
relation on the other side. In strip coordinates the map to the core circle reads $u$.
-/

public noncomputable section
open Topology Set
open scoped unitInterval
namespace MobiusSeam.Geometry

abbrev Tri := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}
abbrev Rect := I × I

private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one
private lemma clip_val {s : ℝ} (a : 0 ≤ s) (b : s ≤ 1) : (clip s : ℝ) = s := by
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨a,b⟩)

private def ordered (l r : ℝ) : Tri := ⟨(clip l, max (clip l : ℝ) (clip r)),
  (clip l).2.1,le_max_left ..,max_le (clip l).2.2 (clip r).2.2⟩

private lemma ordered_val {l r : ℝ} (a : 0 ≤ l) (b : l ≤ r) (c : r ≤ 1) :
    (ordered l r).val = (l,r) := by simp [ordered,clip_val a (b.trans c),clip_val (a.trans b) c,b]

abbrev first (t : I) : Tri := ⟨(0,t),le_rfl,t.2.1,t.2.2⟩
abbrev last (t : I) : Tri := ⟨(t,1),t.2.1,t.2.2,le_rfl⟩
abbrev long (t : I) : Tri := ⟨(t,t),t.2.1,le_rfl,t.2.2⟩

abbrev Folded := Quot (fun x y : Tri => ∃ t : I, x = first t ∧ y = last t)
abbrev Strip := Quot (fun x y : Rect => ∃ t : I, x = (0,t) ∧ y = (1,unitInterval.symm t))
abbrev triPoint (x : Tri) : Folded := Quot.mk _ x
abbrev stripPoint (x : Rect) : Strip := Quot.mk _ x

lemma fold_join (t : I) : triPoint (first t) = triPoint (last t) := Quot.sound ⟨t,rfl,rfl⟩
lemma twist_join (t : I) : stripPoint (0,t) = stripPoint (1,unitInterval.symm t) :=
  Quot.sound ⟨t,rfl,rfl⟩

private def lo (l r : ℝ) : Rect := (clip (l+r),clip (1-r+l))
private def hi (l r : ℝ) : Rect := (clip (l+r-1),clip (r-l))
private def upper (u v : ℝ) : Tri := ordered ((u+v-1)/2) ((u-v+1)/2)
private def lower (u v : ℝ) : Tri := ordered ((u+1-v)/2) ((u+1+v)/2)

private lemma lo_val {l r : ℝ} (a : 0 ≤ l) (b : l ≤ r) (c : r ≤ 1) (h : l + r ≤ 1) :
    ((lo l r).1 : ℝ) = l+r ∧ ((lo l r).2 : ℝ) = 1-r+l :=
  ⟨clip_val (by linarith) h,clip_val (by linarith) (by linarith)⟩
private lemma hi_val {l r : ℝ} (a : 0 ≤ l) (b : l ≤ r) (c : r ≤ 1) (h : 1 ≤ l + r) :
    ((hi l r).1 : ℝ) = l+r-1 ∧ ((hi l r).2 : ℝ) = r-l :=
  ⟨clip_val (by linarith) (by linarith),clip_val (by linarith) (by linarith)⟩
private lemma upper_val (u v : I) (h : 1 ≤ (u : ℝ) + v) : (upper u v).val =
    (((u : ℝ) + v-1)/2,((u:ℝ)-v+1)/2) := by
  have := u.2; have := v.2; apply ordered_val <;> linarith [u.2.1,u.2.2,v.2.1,v.2.2]
private lemma lower_val (u v : I) (h : (u : ℝ) + v ≤ 1) : (lower u v).val =
    (((u:ℝ)+1-v)/2,((u:ℝ)+1+v)/2) := by
  apply ordered_val <;> linarith [u.2.1,u.2.2,v.2.1,v.2.2]

private def forward (p : Tri) : Strip :=
  if p.val.1 + p.val.2 ≤ 1 then stripPoint (lo p.val.1 p.val.2)
  else stripPoint (hi p.val.1 p.val.2)
private def backward (p : Rect) : Folded := if 1 ≤ (p.1:ℝ)+p.2 then triPoint (upper p.1 p.2)
  else triPoint (lower p.1 p.2)

private lemma forward_cut (p : Tri) (h : p.val.1 + p.val.2 = 1) :
    stripPoint (lo p.val.1 p.val.2) = stripPoint (hi p.val.1 p.val.2) := by
  obtain ⟨⟨l,r⟩,a,b,c⟩ := p; change l+r=1 at h
  obtain ⟨u,v⟩ := lo_val a b c h.le; obtain ⟨s,t⟩ := hi_val a b c h.ge
  let q := (hi l r).2
  have H : hi l r = (0,q) := Prod.ext (Subtype.ext (by change (↑(hi l r).1 : ℝ) = 0; linarith)) rfl
  have L : lo l r = (1,unitInterval.symm q) := by
    apply Prod.ext <;> apply Subtype.ext
    · exact u.trans h
    · change (↑(lo l r).2 : ℝ) = 1 - (q:ℝ); dsimp [q]; linarith
  change stripPoint (lo l r) = stripPoint (hi l r); rw [L,H]; exact (twist_join q).symm

private lemma backward_cut (u v : I) (h : (u : ℝ) + v = 1) :
    triPoint (upper u v) = triPoint (lower u v) := by
  have a := upper_val u v h.ge; have b := lower_val u v h.le
  have A : upper u v = first u := Subtype.ext (by rw [a]; apply Prod.ext <;> dsimp <;> linarith)
  have B : lower u v = last u := Subtype.ext (by rw [b]; apply Prod.ext <;> dsimp <;> linarith)
  rw [A,B]; exact fold_join u

private lemma forward_cont : Continuous forward := by
  apply Continuous.if_le <;> try fun_prop (disch := positivity) [lo,hi,stripPoint]
  exact forward_cut

private lemma backward_cont : Continuous backward := by
  apply Continuous.if_le <;> try fun_prop (disch := positivity) [upper,lower,ordered,triPoint]
  exact fun p h => backward_cut p.1 p.2 h.symm

private lemma forward_hi (p : Tri) (h : 1 ≤ p.val.1 + p.val.2) :
    forward p = stripPoint (hi p.val.1 p.val.2) := by
  unfold forward; split_ifs with e
  · exact forward_cut p (le_antisymm e h)
  · rfl

private lemma backward_lo (u v : I) (h : (u : ℝ) + v ≤ 1) :
    backward (u,v) = triPoint (lower u v) := by
  unfold backward; split_ifs with e
  · exact backward_cut u v (le_antisymm h e)
  · rfl

private lemma forward_join (t : I) : forward (first t) = forward (last t) := by
  rw [forward_hi (last t) (by change 1 ≤ (t:ℝ)+1; linarith [t.2.1])]
  change (if 0+(t:ℝ) ≤ 1 then _ else _) = _; rw [ite_eq_left (by simpa using t.2.2)]
  apply congrArg stripPoint; apply Prod.ext <;> apply congrArg clip <;> dsimp [lo,hi] <;> ring

private lemma backward_join (v : I) : backward (0,v) = backward (1,unitInterval.symm v) := by
  rw [backward_lo 0 v (by simpa using v.2.2)]
  unfold backward; rw [ite_eq_left (by change 1 ≤ 1 + (1-(v:ℝ)); linarith [v.2.2])]
  apply congrArg triPoint; apply Subtype.ext
  rw [lower_val 0 v (by simpa using v.2.2), upper_val 1 (unitInterval.symm v) (by
    change 1 ≤ 1+(1-(v:ℝ)); linarith [v.2.2])]
  apply Prod.ext <;> dsimp <;> ring

private def toStrip : C(Folded, Strip) :=
  ⟨Quot.lift forward (by rintro _ _ ⟨t,rfl,rfl⟩; exact forward_join t),
    continuous_quot_lift _ forward_cont⟩

private def toTriangle : C(Strip, Folded) :=
  ⟨Quot.lift backward (by rintro _ _ ⟨t,rfl,rfl⟩; exact backward_join t),
    continuous_quot_lift _ backward_cont⟩

private lemma left (p : Tri) : toTriangle (forward p) = triPoint p := by
  obtain ⟨⟨l,r⟩,a,b,c⟩ := p; unfold forward; split_ifs with h
  · obtain ⟨hu,hv⟩ := lo_val a b c h
    have e : 1 ≤ ((lo l r).1:ℝ)+(lo l r).2 := by linarith
    change backward (lo l r) = _; unfold backward; rw [ite_eq_left e]
    apply congrArg triPoint; apply Subtype.ext; rw [upper_val _ _ e,hu,hv]; congr 1 <;> ring
  · obtain ⟨hu,hv⟩ := hi_val a b c (le_of_not_ge h)
    have e : ((hi l r).1:ℝ)+(hi l r).2 ≤ 1 := by linarith
    change backward ((hi l r).1,(hi l r).2) = _; rw [backward_lo _ _ e]
    apply congrArg triPoint; apply Subtype.ext; rw [lower_val _ _ e,hu,hv]; congr 1 <;> ring

private lemma right (u v : I) : toStrip (backward (u,v)) = stripPoint (u,v) := by
  unfold backward; split_ifs with h
  · let z := upper u v; have V := upper_val u v h
    have S : z.val.1+z.val.2 = u := by dsimp [z]; rw [V]; dsimp; ring
    have e := lo_val z.property.1 z.property.2.1 z.property.2.2 (S.le.trans u.2.2)
    change forward z = _; unfold forward; rw [ite_eq_left (S.le.trans u.2.2)]
    apply congrArg stripPoint; apply Prod.ext <;> apply Subtype.ext
    · exact e.1.trans S
    · rw [e.2]; dsimp [z]; rw [V]; dsimp; ring
  · let z := lower u v; have V := lower_val u v (le_of_not_ge h)
    have S : z.val.1+z.val.2 = (u:ℝ)+1 := by dsimp [z]; rw [V]; dsimp; ring
    have ge : 1 ≤ z.val.1+z.val.2 := by linarith [u.2.1]
    have e := hi_val z.property.1 z.property.2.1 z.property.2.2 ge
    change forward z = _; rw [forward_hi z ge]
    apply congrArg stripPoint; apply Prod.ext <;> apply Subtype.ext
    · rw [e.1,S]; ring
    · rw [e.2]; dsimp [z]; rw [V]; dsimp; ring

/-- **A triangle with its two short sides identified is a Möbius strip.** In the ordered
triangle $0\le l\le r\le1$, identify $(0,t)$ with $(t,1)$. The resulting quotient is
homeomorphic to the square with $(0,v)$ identified with $(1,1-v)$. The construction folds
along $l+r=1$ and glues along the diagonal of the square.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the Möbius bands.
The piecewise affine homeomorphism is derived here. -/
def stripHomeo : Folded ≃ₜ Strip where
  toFun := toStrip
  invFun := toTriangle
  left_inv := by rintro ⟨p⟩; exact left p
  right_inv := by rintro ⟨u,v⟩; exact right u v
  continuous_toFun := toStrip.continuous
  continuous_invFun := toTriangle.continuous

abbrev Circle := AddCircle (1 : ℝ)

def phase : C(Strip, Circle) := ⟨Quot.lift (fun p : Rect => ((p.1:ℝ) : Circle)) (by
  rintro _ _ ⟨v,rfl,rfl⟩; exact (by simpa using (AddCircle.coe_period (1:ℝ)).symm)),
    continuous_quot_lift _ (by fun_prop)⟩

lemma phase_read (p : Tri) :
    phase (stripHomeo (triPoint p)) = ((p.val.1 + p.val.2 : ℝ) : Circle) := by
  change phase (forward p) = _; unfold forward; split_ifs with h
  · exact congrArg (fun x : ℝ => (x : Circle))
      (lo_val p.property.1 p.property.2.1 p.property.2.2 h).1
  · change (((hi _ _).1:ℝ) : Circle) = _
    rw [(hi_val p.property.1 p.property.2.1 p.property.2.2 (le_of_not_ge h)).1,
      AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

abbrev mid : I := ⟨1/2,by norm_num,by norm_num⟩
private lemma flip_mid : unitInterval.symm mid = mid := Subtype.ext (by norm_num [mid])

private def centreLine (r : ℝ) := stripPoint (clip r, mid)
private lemma line_at (u : I) : centreLine u = stripPoint (u,mid) := by
  apply congrArg stripPoint; exact Prod.ext (Subtype.ext (clip_val u.property.1 u.property.2)) rfl
private lemma line_ends : centreLine 0 = centreLine 1 := by
  change centreLine (0 : I) = centreLine (1 : I)
  rw [line_at,line_at,twist_join,flip_mid]

def core : C(Circle, Strip) := ⟨AddCircle.liftIco 1 0 centreLine,
  AddCircle.liftIco_zero_continuous line_ends (by unfold centreLine; fun_prop)⟩

lemma core_at (u : I) : core ((u:ℝ) : Circle) = stripPoint (u,mid) := by
  have read (v : I) (hv : (v:ℝ) < 1) : core ((v:ℝ) : Circle) = stripPoint (v,mid) :=
    (AddCircle.liftIco_zero_coe_apply (f := centreLine) ⟨v.property.1,hv⟩).trans (line_at v)
  rcases lt_or_eq_of_le u.property.2 with h | h
  · exact read u h
  · have eq : u = 1 := Subtype.ext h; subst u
    change core ((1:ℝ) : Circle) = _; rw [AddCircle.coe_period]
    exact (read 0 (by norm_num)).trans ((line_at 0).symm.trans (line_ends.trans (line_at 1)))

lemma phase_core (z : Circle) : phase (core z) = z := by
  let a := AddCircle.equivIco 1 0 z
  let u : I := ⟨a.val, a.property.1, by simpa using a.property.2.le⟩
  have hu : ((u:ℝ) : Circle) = z := AddCircle.coe_equivIco
  rw [← hu,core_at]; rfl

private abbrev shrink (v t : I) := Set.Icc.convexComb v mid t
private lemma shrink_flip (v t : I) :
    shrink (unitInterval.symm v) t = unitInterval.symm (shrink v t) := by
  apply Subtype.ext; simp [shrink,Set.Icc.coe_convexComb,mid]; ring

/-- **The Möbius strip deforms onto its horizontal core circle.** In the twisted unit
square, interpolate each transverse coordinate linearly to its midpoint. This descends
through the reversed side identification and defines a homotopy from the identity to the
core projection followed by inclusion, fixed throughout on the core circle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the core-circle
homotopy type. The explicit relative homotopy in strip coordinates is derived here. -/
def deformation : (ContinuousMap.id Strip).HomotopyRel (core.comp phase) (Set.range core) where
  toFun p := Quot.lift (fun z : Rect => stripPoint (z.1,shrink z.2 p.1)) (by
    rintro _ _ ⟨v,rfl,rfl⟩; rw [shrink_flip]; exact twist_join _) p.2
  continuous_toFun := by
    apply ((isQuotientMap_quot_mk (r := _) |>.prodMap_right (K := I)).continuous_iff).mpr
    change Continuous (fun p : I × Rect => stripPoint (p.2.1, shrink p.2.2 p.1))
    apply continuous_quot_mk.comp; exact continuous_snd.fst.prodMk
      (Set.Icc.continuous_convexComb_prod.comp
        (continuous_snd.snd.prodMk (continuous_const.prodMk continuous_fst)))
  map_zero_left := by
    rintro ⟨u,v⟩; change stripPoint (u,shrink v 0) = stripPoint (u,v)
    simp [shrink]
  map_one_left := by
    rintro ⟨u,v⟩; change stripPoint (u,shrink v 1) = core ((u:ℝ) : Circle)
    simp [shrink,core_at]
  prop' := by
    rintro t _ ⟨z,rfl⟩; let a := AddCircle.equivIco 1 0 z
    let u : I := ⟨a.val,a.property.1,by simpa using a.property.2.le⟩
    rw [← (show ((u:ℝ) : Circle) = z from AddCircle.coe_equivIco),core_at]
    change stripPoint (u,shrink mid t) = stripPoint (u,mid)
    apply congrArg (fun v : I => stripPoint (u,v)); apply Subtype.ext
    simp [shrink,mid]

lemma rim_ends : triPoint (long 0) = triPoint (long 1) := (fold_join 0).trans (fold_join 1)

/-- **The boundary of a Möbius band winds twice in the core coordinate.** The long edge
$t\mapsto(t,t)$ of the folded triangle closes to a boundary loop. Its projection to the
horizontal circle of the twisted strip is the positive double loop, so its winding number
is two, with the indicated seam orientation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the twice-wrapping boundary.
The marked loop identification in these coordinates is derived here. -/
theorem boundary_winding : (∀ t : I, phase (stripHomeo (triPoint (long t))) =
      AddCircle.zsmulLoop 1 0 2 t) ∧ AddCircle.windingNumber
        (.of (.mk (AddCircle.zsmulLoop 1 0 2))) = 2 := by
  refine ⟨fun t => ?_,AddCircle.windingNumber_zsmulLoop ..⟩
  rw [phase_read]; change (((t:ℝ)+t : ℝ) : Circle) = (((2 : ℤ) • ((t:ℝ)*1) + 0 : ℝ) : Circle)
  apply congrArg (fun x : ℝ => (x : Circle)); simp [two_mul]

end MobiusSeam.Geometry
