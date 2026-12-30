/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Sites
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Row-major traversal of a tile table

Select the list of local sites by six Boolean tests. Emit one list of
vertex codes per site, so the length of the outer list also gives the site
count needed for the threshold.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {m n i j : α → ℕ} {mask : α → List Bool}

private theorem select {p : α → Bool} (hp : Raw p) (f : Bool → α → β)
    (h : ∀ c, Raw (f c)) : Raw (fun a => f (p a) a) :=
  (hp.ite (h true) (h false)).congr fun a => by cases p a <;> rfl

private theorem selectMode (hm : Raw m) (hn : Raw n) (hb : Raw mask) (hi : Raw i) (hj : Raw j)
    (f : Mode → α → β) (h : ∀ u, Raw (f u)) :
    Raw (fun a => f (mode (m a) (n a) (mask a) (i a) (j a)) a) := by
  let u a := mode (m a) (n a) (mask a) (i a) (j a)
  have h₂ : Raw (fun _ : α => (2 : ℕ)) := .const 2
  have hrow := hi.natMul (h₂.natMul hn)
  have hcol := h₂.natMul hj
  have hp := hb.getD_comp (hrow.natAdd hcol) false
  have hq := hb.getD_comp (hrow.natAdd (hcol.natAdd (.const 1))) false
  refine select hp (fun p a => f ⟨p, (u a).neg, (u a).west, (u a).east, (u a).north,
    (u a).south⟩ a) fun p => ?_
  refine select hq (fun q a => f ⟨p, q, (u a).west, (u a).east, (u a).north,
    (u a).south⟩ a) fun q => ?_
  refine select ((hj.pair (.const 0)).comp .natEq)
    (fun w a => f ⟨p, q, w, (u a).east, (u a).north, (u a).south⟩ a) fun w => ?_
  refine select (((hj.comp .succ).pair hn).comp .natEq)
    (fun e a => f ⟨p, q, w, e, (u a).north, (u a).south⟩ a) fun e => ?_
  refine select ((hi.pair (.const 0)).comp .natEq)
    (fun r a => f ⟨p, q, w, e, r, (u a).south⟩ a) fun r => ?_
  exact select (((hi.comp .succ).pair hm).comp .natEq)
    (fun s => f ⟨p, q, w, e, r, s⟩) fun _ => h _

private theorem extentTime (t : Table) (hm : Raw m) (hn : Raw n) :
    Raw (fun a => extent t (m a) (n a)) :=
  Cslib.Complexity.PolynomialEncoding.PolyRaw.natMul (.const _) ((hm.natAdd hn).comp .succ)

/-- The drawing bound for a fixed table is raw polynomial-time in two raw
polynomial-time dimensions, independently of the mask. -/
theorem boundTime (t : Table) (hm : Raw m) (hn : Raw n) (bits : α → List Bool) :
    Raw (fun a => (draw t (m a) (n a) (bits a)).bound) :=
  Cslib.Complexity.PolynomialEncoding.PolyRaw.natMul (.const _) ((extentTime t hm hn).comp .succ)

/-- For fixed tile data and raw polynomial-time dimensions and indices,
the tile translation has polynomial-time coordinates. -/
theorem shiftTime (t : Table) (hm : Raw m) (hn : Raw n) (hi : Raw i) (hj : Raw j) :
    PolyPoint (fun a => shift t (m a) (n a) (i a) (j a)) :=
  ⟨((PolyInt.const 4).mul (.cast (extentTime t hm hn))).add
    ((PolyInt.cast hj).mul (.const _)), ((PolyInt.cast hi).mul (.const _)).neg⟩

private theorem tileTime (t : Table) (hm : Raw m) (hn : Raw n) (hb : Raw mask)
    (hi : Raw i) (hj : Raw j) :
    Raw (fun a =>
      let d := draw t (m a) (n a) (mask a)
      let v := shift t (m a) (n a) (i a) (j a)
      (t.sites (mode (m a) (n a) (mask a) (i a) (j a))).map fun s =>
        (points d.bound (place v s)).map code) := by
  refine selectMode hm hn hb hi hj (fun u a => (t.sites u).map fun s =>
    (points (draw t (m a) (n a) (mask a)).bound
      (place (shift t (m a) (n a) (i a) (j a)) s)).map code) fun u => ?_
  induction t.sites u with
  | nil => exact .nil
  | cons s l ih =>
    exact (siteTime (boundTime t hm hn mask) (shiftTime t hm hn hi hj) s).cons ih

/-- The vertex codes grouped by nonroot site in drawing order. -/
def blocks (d : Drawing) := d.rest.map fun s => (points d.bound s).map code

/-- For any fixed table, if the two dimension lists and the mask are
raw polynomial-time, so are the grouped vertex codes of the drawing with
those list lengths as dimensions. -/
theorem blocksTime (t : Table) {rows cols : α → List Bool}
    (hr : Raw rows) (hc : Raw cols) (hb : Raw mask) :
    Raw (fun a => blocks (draw t (rows a).length (cols a).length (mask a))) := by
  simp only [blocks, draw, array, List.map_flatMap, List.map_map, Function.comp_def]
  refine Cslib.Complexity.PolynomialEncoding.PolyRaw.listFlatMap (hr.comp .rangeLength) ?_
  have hc' : Raw (fun p : α × ℕ => cols p.1) :=
    Cslib.Complexity.PolynomialEncoding.PolyRaw.fst.comp hc
  refine Cslib.Complexity.PolynomialEncoding.PolyRaw.listFlatMap (hc'.comp .rangeLength) ?_
  have hf : Raw (fun p : (α × ℕ) × ℕ => p.1.1) :=
    Cslib.Complexity.PolynomialEncoding.PolyRaw.fst.comp .fst
  exact tileTime t ((hf.comp hr).comp .length) ((hf.comp hc).comp .length)
    (hf.comp hb) (Cslib.Complexity.PolynomialEncoding.PolyRaw.fst.comp .snd) .snd

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
