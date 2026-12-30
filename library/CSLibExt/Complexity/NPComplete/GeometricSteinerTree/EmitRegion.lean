/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Emit
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-! # Closure properties for enumerating lattice regions -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open GeometricTravelingSalesman (point toInt)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

namespace Emits

variable {s t : α → Finset Pt}

private theorem congr (hs : Emits s) (h : ∀ a, s a = t a) : Emits t := funext h ▸ hs

/-- If `s` and `t` are emitted, so is their pointwise union. -/
theorem union (hs : Emits s) (ht : Emits t) : Emits (fun a => s a ∪ t a) := by
  obtain ⟨f, hf, hfe⟩ := hs
  obtain ⟨g, hg, hge⟩ := ht
  refine ⟨_, hf.append hg, fun a => ?_⟩
  dsimp only
  rw [← hfe, ← hge]; simp [pts]

/-- If `s` and `t` are emitted, so is the choice between them by a `PolyRaw` test. -/
theorem cond {p : α → Prop} [DecidablePred p] (hp : PolyRaw fun a => decide (p a))
    (hs : Emits s) (ht : Emits t) : Emits (fun a => if p a then s a else t a) := by
  obtain ⟨f, hf, hfe⟩ := hs
  obtain ⟨g, hg, hge⟩ := ht
  refine ⟨_, hp.ite_comp hf hg, fun a => ?_⟩
  dsimp only
  split <;> first | exact hfe _ | exact hge _

private theorem empty : Emits (fun _ : α => ∅) := ⟨_, PolyRaw.nil, fun _ => by simp [pts]⟩

/-- If `s` is emitted, so is `extra (p a) (s a)` for a `PolyRaw` test `p`. -/
theorem guard {p : α → Prop} [DecidablePred p] (hp : PolyRaw fun a => decide (p a))
    (hs : Emits s) : Emits (fun a => extra (p a) (s a)) := cond hp hs empty

/-- The union of an emitted family over a `PolyRaw` range of indices is emitted. -/
theorem over {n : α → ℕ} {f : α → ℕ → Finset Pt}
    (hn : PolyRaw fun a => List.range (n a)) (hf : Emits fun z : α × ℕ => f z.1 z.2) :
    Emits (fun a => (Finset.range (n a)).biUnion (f a)) := by
  obtain ⟨g, hg, hge⟩ := hf
  refine ⟨_, PolyRaw.listFlatMap (f := fun a i => g (a,i)) hn hg, fun a => ?_⟩
  ext p
  have he (j : ℕ) : f a j = pts (g (a,j)) := (hge (a,j)).symm
  simp only [Finset.mem_biUnion, Finset.mem_range, he, pts, List.mem_toFinset,
    List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u, ⟨i, hi, hu⟩, rfl⟩; exact ⟨i, hi, u, hu, rfl⟩
  · rintro ⟨i, hi, u, hu, rfl⟩; exact ⟨u, ⟨i, hi, hu⟩, rfl⟩

private def code (p : Pt) : Code := ((p.1.toNat, (-p.1).toNat), p.2.toNat, (-p.2).toNat)

private theorem point_code (p : Pt) : point (code p) = p := by
  ext <;> simp [point, code, toInt]

private theorem one (f : α → Code) (hf : PolyRaw f) : Emits (fun a => {point (f a)}) :=
  ⟨_, hf.singleton, fun a => by simp [pts]⟩

/-- A fixed finite set of points is emitted. -/
theorem constant (u : Finset Pt) : Emits (fun _ : α => u) := by
  induction u using Finset.induction_on with
  | empty => exact empty
  | @insert p t _ ih =>
    exact ((one _ (PolyRaw.const (code p))).union ih).congr fun _ => by simp [point_code]

open PolyRaw in
private theorem rawAdd : PolyRaw (fun z : Code × Code =>
    ((z.1.1.1 + z.2.1.1, z.1.1.2 + z.2.1.2), z.1.2.1 + z.2.2.1, z.1.2.2 + z.2.2.2)) :=
  (((fst.comp fst).comp fst).natAdd ((snd.comp fst).comp fst) |>.pair
    (((fst.comp fst).comp snd).natAdd ((snd.comp fst).comp snd))).pair
      ((((fst.comp snd).comp fst).natAdd ((snd.comp snd).comp fst)).pair
        (((fst.comp snd).comp snd).natAdd ((snd.comp snd).comp snd)))

private theorem image_code {F : α → Pt → Pt} {g : α × Code → Code} (hs : Emits s)
    (hg : PolyRaw g) (he : ∀ a p, point (g (a, p)) = F a (point p)) :
    Emits (fun a => (s a).image (F a)) := by
  obtain ⟨f, hf, hfe⟩ := hs
  refine ⟨_, PolyRaw.listMap (f := fun a p => g (a,p)) hf hg, fun a => ?_⟩
  dsimp only
  rw [← hfe]
  simp only [pts, List.map_map, Function.comp_def, he]
  ext p
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

private theorem add {v : α → Code} (hv : PolyRaw v) (hs : Emits s) :
    Emits (fun a => (s a).image (fun p => point (v a) + p)) := by
  apply image_code hs (((PolyRaw.fst.comp hv).pair PolyRaw.snd).comp rawAdd)
  intro a p
  ext <;> simp [point, toInt] <;> omega

/-- If `s` is emitted, so is its shift to a `PolyRaw` row and column. -/
theorem translated {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (hs : Emits s) :
    Emits (fun a => shift (i a) (j a) (s a)) := by
  have hv := (((PolyRaw.const 16).natMul hj).pair (PolyRaw.const 0)).pair
    (((PolyRaw.const 14).natMul hi).pair (PolyRaw.const 0))
  exact (add hv hs).congr fun a => by simp [point, toInt, shift, origin]

/-- A fixed point translated to a `PolyRaw` row and column is emitted. -/
theorem corner {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (p : Pt) :
    Emits (fun a => {origin (i a) (j a) + p}) :=
  (translated hi hj (constant {p})).congr fun a => by simp [shift]

private theorem tripled (hs : Emits s) : Emits (fun a => (s a).image Board.trip) := by
  have h := (PolyRaw.snd (α := α) (β := Code))
  have d := (h.pair h).comp rawAdd
  apply image_code hs ((d.pair h).comp rawAdd)
  intro a p
  ext <;> simp [point, toInt, Board.trip] <;> omega

private theorem offset (hs : Emits s) (v : Pt) :
    Emits (fun a => (s a).image (fun p => p + v)) :=
  (add (PolyRaw.const (code v)) hs).congr fun _ => by simp [point_code, add_comm]

private theorem translateAll (hs : Emits s) (u : Finset Pt) :
    Emits (fun a => (s a).biUnion (fun p => u.image (fun v => p + v))) := by
  induction u using Finset.induction_on with
  | empty => exact empty.congr fun _ => by ext; simp [Finset.mem_biUnion]
  | @insert v t _ ih =>
    refine ((hs.offset v).union ih).congr fun a => ?_
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert]
    grind

/-- If `s` is emitted, so are the crosses at its points scaled by three. -/
theorem crosses (hs : Emits s) :
    Emits (fun a => (s a).biUnion (fun p => Board.cross (Board.trip p))) := by
  refine (hs.tripled.translateAll (Board.cross 0)).congr fun a => ?_
  rw [Finset.image_biUnion]
  refine Finset.biUnion_congr rfl fun p _ => ?_
  simp [Board.cross, sub_eq_add_neg]

/-- If `s` is emitted, so are the pluses at its points scaled by three. -/
theorem pluses (hs : Emits s) :
    Emits (fun a => (s a).biUnion (fun p => Board.plus (Board.trip p))) := by
  refine (hs.tripled.translateAll (Board.plus 0)).congr fun a => ?_
  rw [Finset.image_biUnion]
  refine Finset.biUnion_congr rfl fun p _ => ?_
  simp [Board.plus, Board.cross, sub_eq_add_neg]

end Emits
end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
