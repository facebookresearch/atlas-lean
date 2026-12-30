/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Coordinates
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lists

/-!
# Emitting the points of one translated site

For a fixed local site, the bend or corner data are fixed too.
Only the translation and grid bound vary with the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α : Type} [BitstringEncoding α] {x y : α → Z} {b : α → ℕ}

/-- The coordinate pairs used in the vertex list of `instanceOf`. -/
abbrev code (z : Z) := FlipDistancePointSetTriangulation.Hardness.parts z

/-- A point with polynomial-time coordinates gives its vertex code in raw
polynomial time by `PolyRaw.pair`. -/
theorem PolyPoint.encode (hx : PolyPoint x) : Raw (fun a => code (x a)) :=
  (hx.1.1.pair hx.1.2).pair (hx.2.1.pair hx.2.2)

private theorem atOrigin (hx : PolyPoint x) : Raw (fun a => decide (x a = (0, 0))) := by
  refine (Cslib.Complexity.PolynomialEncoding.PolyRaw.boolOp (· && ·)
    hx.1.zero hx.2.zero).congr fun a => ?_
  simp [Prod.ext_iff]

private theorem choose {p : α → Prop} [DecidablePred p] (hp : Raw (fun a => decide (p a)))
    (hx : PolyPoint x) (hy : PolyPoint y) :
    PolyPoint (fun a => if p a then x a else y a) := by
  unfold PolyPoint
  simp only [apply_ite Prod.fst, apply_ite Prod.snd]
  exact ⟨.branch hp hx.1 hy.1, .branch hp hx.2 hy.2⟩

private theorem signTime {f : α → ℤ} (hf : PolyInt f) :
    PolyInt (fun a => opposite (f a)) := by
  have hp := hf.neg.negative.congr (g := fun a => decide (f a > 0)) fun a => by simp
  exact .branch hp (.const _) (.const _)

private theorem centerTime {p : α → Port} (hb : Raw b) (hx : PolyPoint x)
    (hi : PolyInt (fun a => (p a).slot)) (ho : PolyPoint (fun a => (p a).offset)) :
    PolyPoint (fun a => center (b a) (x a) (p a)) := by
  have hn := (PolyInt.cast hb).pow 50
  have hj := ((PolyInt.const 3).mul (hx.indexTime hb)).add hi
  have hm : PolyPoint (fun a => moment (3 * index (b a) (x a) + (p a).slot)) :=
    ⟨hj, hj.pow 2⟩
  exact (((hx.coarseTime hb).scaleBy (hn.pow 700)).add (ho.scaleBy (hn.pow 640))).add
    (hm.scaleBy (hn.pow 500))

private theorem deltaTime {p : α → Port} (hb : Raw b) (hx : PolyPoint x)
    (hr : PolyPoint (fun a => (p a).ray)) (hs : PolyInt (fun a => (p a).sign)) :
    PolyPoint (fun a => delta (scale (b a)) (x a) (p a)) := by
  have hn := (PolyInt.cast hb).pow 50
  have ht : PolyPoint (fun a => tilt (scale (b a)) (p a)) := by
    unfold tilt
    refine choose hr.1.zero ?_ ?_
    · exact ⟨hs.mul (hn.round hr.2), .const 0⟩
    · exact ⟨.const 0, hs.neg.mul (hn.round hr.1)⟩
  have h := ht.scaleBy (hn.pow 70)
  exact choose (atOrigin hx) h ((hr.scaleBy (hn.pow 100)).add h)

private theorem portTime (hb : Raw b) (hx : PolyPoint x) (slot : ℤ)
    {r o : α → Z} {s : α → ℤ} (hr : PolyPoint r) (ho : PolyPoint o) (hs : PolyInt s) :
    Raw (fun a =>
      let p : Port := ⟨slot, r a, o a, s a⟩
      let v := center (b a) (x a) p
      [code v, code (v + delta (scale (b a)) (x a) p)]) := by
  let p (a : α) : Port := ⟨slot, r a, o a, s a⟩
  have hc := centerTime (p := p) hb hx (.const slot) ho
  have hd := deltaTime (p := p) hb hx hr hs
  exact hc.encode.cons (hc.add hd).encode.singleton

/-- For a fixed local site, a raw polynomial-time bound and a translation
with polynomial-time coordinates suffice to emit the ordered list of
encoded port points in raw polynomial time. -/
theorem siteTime (hb : Raw b) (hx : PolyPoint x) (s : Site) :
    Raw (fun a => (points (b a) (place (x a) s)).map code) := by
  obtain ⟨v, w, other⟩ := s
  have hv := hx.add (.const v)
  have hw : PolyPoint (fun a => if w = v then (0, 0) else x a + w) := by
    by_cases h : w = v
    · simp only [ite_eq_left h]; exact .const _
    · simp only [ite_eq_right h]; exact hx.add (.const w)
  have hr := (hw.coarseTime hb).sub (hv.coarseTime hb)
  have directionTime (z : Z) :=
    ((hx.add (.const z)).coarseTime hb).sub (hv.coarseTime hb)
  simp only [points, List.map_flatMap, List.map_cons, List.map_nil]
  cases other with
  | terminal => exact portTime hb hv 0 hr (.const (0, 0)) (.const (-1))
  | bend z =>
    have hu := directionTime z
    exact (portTime hb hv 0 hr (.const (0, 0)) (signTime (hr.determinant hu))).append
      (portTime hb hv 1 hu (hu.sub hr) (signTime (hu.determinant hr)))
  | corner z z' =>
    have hu := directionTime z
    have hd := directionTime z'
    have hU := hu.scaleBy (((PolyInt.const 2).mul (hr.determinant hd).abs).add (.const 1))
    have hl := (hU.scaleBy (.const 2)).add hd
    have ht := hU.add (hd.scaleBy (.const 2))
    exact (portTime hb hv 0 hr (.const (0, 0)) (signTime (hr.determinant hl))).append
      ((portTime hb hv 1 hu hl (signTime (hu.determinant hd))).append
        (portTime hb hv 2 hd ht (signTime (hd.determinant hu))))

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
