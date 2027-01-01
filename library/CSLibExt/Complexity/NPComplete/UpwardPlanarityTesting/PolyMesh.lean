/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Encoding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Polynomial cost of generating the mesh

Both axes are enumerated from a list length. A bounded scan of the dual links chooses
the template, which always has at most twelve arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open MetaMathlibExt Cslib.Complexity.PolynomialEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem productRaw {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a) ×ˢ (g a)) := by
  exact PolyRaw.listFlatMap (f := fun a i => (g a).map (Prod.mk i)) hf
    (PolyRaw.listMap (f := fun ai j => (ai.2, j)) (PolyRaw.fst.comp hg)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem filterRaw {f : α → List β} {p : α → β → Bool} (hf : PolyRaw f)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) :
    PolyRaw (fun a => (f a).filter (p a)) := by
  have h := PolyRaw.listFlatMap (f := fun a i => if p a i then [i] else []) hf
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)
  refine h.congr fun a => ?_
  induction f a with
  | nil => rfl
  | cons i l ih => cases e : p a i <;> simp [e, ih]

private theorem anyRaw {f : α → List β} {p : α → β → Bool} (hf : PolyRaw f)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) :
    PolyRaw (fun a => (f a).any (p a)) := by
  have h := (filterRaw (p := p) hf hp).comp PolyRaw.length
  refine (((PolyRaw.const 0).pair h).comp PolyRaw.natLt).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.length_pos_iff_exists_mem, List.any_eq_true]

private theorem linksRaw : PolyRaw (fun d : Grid => links d.1.length) := by
  have l : PolyRaw (fun d : Grid => List.range (d.1.length + 1)) := by
    have h : PolyRaw (fun d : Grid => d.1 ++ [false]) := PolyRaw.fst.append (PolyRaw.const _)
    exact (h.comp PolyRaw.rangeLength).congr fun _ => by simp
  have n : PolyRaw (fun p : Grid × Link => p.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  exact filterRaw (p := fun d e => if e.2.2 then decide (e.2.1 < d.1.length)
      else decide (e.1 < d.1.length)) (productRaw l (productRaw l (PolyRaw.const [false, true])))
    ((PolyRaw.snd.comp PolyRaw.snd_snd).ite
      (((PolyRaw.snd.comp PolyRaw.snd_fst).pair n).comp PolyRaw.natLt)
      (((PolyRaw.snd.comp PolyRaw.fst).pair n).comp PolyRaw.natLt))

private theorem hitRaw (w : ℕ) : PolyRaw (fun a : Grid × Link => hit a.1 a.2 w) := by
  let U := (Grid × Link) × (ℕ × ℕ × Bool × ℕ)
  have x : PolyRaw (fun a : U => a.2.1) := PolyRaw.snd_fst
  have y : PolyRaw (fun a : U => a.2.2.1) := PolyRaw.snd_snd.comp PolyRaw.fst
  have b : PolyRaw (fun a : U => a.2.2.2.1) := PolyRaw.snd_snd.comp PolyRaw.snd_fst
  have t : PolyRaw (fun a : U => a.2.2.2.2) := PolyRaw.snd_snd.comp PolyRaw.snd_snd
  have l : PolyRaw (fun a : U => a.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have eq {f g : U → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun a => f a == g a) := ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => by
    apply Bool.eq_iff_iff.mpr; simp
  have mul := @PolyRaw.boolOp U _ (· && ·)
  have c := eq t (PolyRaw.const w)
  unfold hit
  apply anyRaw (PolyRaw.fst.comp PolyRaw.snd)
  exact (l.comp PolyRaw.snd_snd).ite
    (mul (mul (mul (eq (x.natAdd (PolyRaw.const 1)) (l.comp PolyRaw.fst))
      (eq y (l.comp PolyRaw.snd_fst))) (PolyRaw.boolOp (fun z _ => !z) b b)) c)
    (mul (mul (mul (eq x (l.comp PolyRaw.fst))
      (eq (y.natAdd (PolyRaw.const 1)) (l.comp PolyRaw.snd_fst))) b) c)

private theorem siteRaw : PolyRaw (fun p : Link × ℕ => site p.1 p.2) := by
  have x : PolyRaw (fun p : Link × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have y : PolyRaw (fun p : Link × ℕ => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have b : PolyRaw (fun p : Link × ℕ => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have i : PolyRaw (fun p : Link × ℕ => p.2) := PolyRaw.snd
  have test (w : ℕ) := (i.pair (PolyRaw.const w)).comp PolyRaw.natEq
  have base := x.pair (y.pair (PolyRaw.const (0 : ℕ)))
  have v := b.ite (x.pair ((y.natAdd (PolyRaw.const 1)).pair (PolyRaw.const (0 : ℕ))))
    ((x.natAdd (PolyRaw.const 1)).pair (y.pair (PolyRaw.const (0 : ℕ))))
  have aux := x.pair (y.pair (b.ite (i.natAdd (PolyRaw.const 8)) i))
  exact ((test 0).ite base ((test 9).ite v aux)).congr fun _ => by simp [site, tail, tip]

private theorem templateRaw : PolyRaw template := by
  have test (w : ℕ) := ((PolyRaw.id (α := ℕ)).pair (PolyRaw.const w)).comp PolyRaw.natEq
  exact ((test 1).ite (PolyRaw.const (template 1)) ((test 2).ite
    (PolyRaw.const (template 2)) (PolyRaw.const (template 0)))).congr fun _ => by simp [template]

private theorem pairSite : PolyRaw (fun a : (Grid × Link) × ℕ × ℕ =>
    (site a.1.2 a.2.1, site a.1.2 a.2.2)) := by
  have link : PolyRaw (fun a : (Grid × Link) × ℕ × ℕ => a.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have x := (link.pair PolyRaw.snd_fst).comp siteRaw
  have y := (link.pair PolyRaw.snd_snd).comp siteRaw
  exact x.pair y

private theorem decorate : PolyRaw (fun a : Grid × Link =>
    (template (sizeAt a.1 a.2)).map fun t => (site a.2 t.1, site a.2 t.2)) := by
  have hw : PolyRaw (fun a : Grid × Link => sizeAt a.1 a.2) :=
    (hitRaw 1).ite (PolyRaw.const 1) ((hitRaw 2).ite (PolyRaw.const 2) (PolyRaw.const 0))
  exact PolyRaw.listMap (α := Grid × Link) (δ := ℕ × ℕ) (β := Site × Site)
    (f := fun a t => (site a.2 t.1, site a.2 t.2)) (hw.comp templateRaw) pairSite

private theorem meshRaw : PolyRaw mesh := by
  exact PolyRaw.listFlatMap (α := Grid) (δ := Link) (β := Site × Site)
    (f := fun d e => (template (sizeAt d e)).map fun t =>
      (site e t.1, site e t.2)) linksRaw decorate

private theorem numberRaw : PolyRaw (fun p : ℕ × Site => number p.1 p.2) := by
  have y : PolyRaw (fun p : ℕ × Site => p.2.2.1) := PolyRaw.snd_snd.comp PolyRaw.fst
  exact (((y.natMul (PolyRaw.fst.natAdd (PolyRaw.const 1))).natAdd PolyRaw.snd_fst).natMul
    (PolyRaw.const 17)).natAdd (PolyRaw.snd_snd.comp PolyRaw.snd)

/-- The numbered mesh can be generated in raw polynomial time from every grid. -/
public theorem emit_polyRaw : PolyRaw emit := by
  unfold emit
  have n : PolyRaw (fun d : Grid => d.1.length) := PolyRaw.fst.comp PolyRaw.length
  have len := n.natAdd (PolyRaw.const 1)
  have w : PolyRaw (fun p : Grid × Site × Site => p.1.1.length) := PolyRaw.fst.comp n
  have xy := ((w.pair PolyRaw.snd_fst).comp numberRaw).pair
    ((w.pair PolyRaw.snd_snd).comp numberRaw)
  have es := PolyRaw.listMap (α := Grid) (δ := Site × Site) (β := ℕ × ℕ)
    (f := fun d e => (number d.1.length e.1, number d.1.length e.2)) meshRaw xy
  exact ((len.natMul len).natMul (PolyRaw.const 17)).pair es

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
