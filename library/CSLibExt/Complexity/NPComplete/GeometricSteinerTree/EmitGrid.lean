/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.EmitRegion
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Layout
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-! # Polynomial-time enumeration of the switch board -/
public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Label Choice Hole
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

private def panel (x : Input) (i j : ℕ) : Finset Pt :=
  fibres x (anchor i j) ∪ fibres x (bridge i j) ∪ fibres x (left i j) ∪ fibres x (right i j) ∪
  extra (j < cols x) (fibres x (hub i j) ∪ fibres x (wire i j))

private def sites (x : Input) (i j : ℕ) : Finset Pt :=
  {site (seam i j false)} ∪ {site (seam i j true)} ∪ extra (j < cols x)
    ({site (wheel i j sw)} ∪ {site (wheel i j se)} ∪
      extra (i+1 < rows x ∧ dest x j ≠ i) ({site (wheel i j nw)} ∪ {site (wheel i j ne)}) ∪
      extra (dest x j = i) {site (wheel i j we)})

private def run (x : Input) (u : Input → ℕ → ℕ → Finset Pt) :=
  (Finset.range (min (rows x) (cols x))).biUnion fun i =>
    (Finset.range (cols x + 1)).biUnion (u x i)

private def baseSet (x : Input) := fibres x root ∪ run x panel

private def siteSet (x : Input) :=
  ((Finset.range x.2.length).biUnion fun g => {site (source g)}) ∪ run x sites

/-- The layout of `x` with only the first `min (rows x) (cols x)` rows drawn. -/
def cappedLayout (x : Input) :=
  ((baseSet x).biUnion fun p => Board.plus (Board.trip p)) ∪
  (siteSet x).biUnion fun q => Board.cross (Board.trip q)

private theorem baseSet_eq {x : Input} (h : rows x ≤ cols x) :
    baseSet x = (grid x).Pts (fibres x) := by
  ext p
  rw [baseSet, run, min_eq_left h, Board.Pts, Board.all, Finset.biUnion_insert]
  change p ∈ fibres x root ∪ _ ↔ p ∈ fibres x root ∪ _
  rw [Finset.mem_union, Finset.mem_union]
  apply or_congr_right
  simp only [Finset.mem_biUnion, Finset.mem_range, panel, Finset.mem_union, mem_extra, mem_labels]
  constructor
  · rintro ⟨i, hi, j, hj, (((hp | hp) | hp) | hp) | ⟨hj', hp | hp⟩⟩
    · exact ⟨anchor i j, ⟨hi, Nat.le_of_lt_succ hj⟩, hp⟩
    · exact ⟨bridge i j, ⟨hi, Nat.le_of_lt_succ hj⟩, hp⟩
    · exact ⟨left i j, ⟨hi, Nat.le_of_lt_succ hj⟩, hp⟩
    · exact ⟨right i j, ⟨hi, Nat.le_of_lt_succ hj⟩, hp⟩
    · exact ⟨hub i j, ⟨hi, hj'⟩, hp⟩
    · exact ⟨wire i j, ⟨hi, hj'⟩, hp⟩
  · rintro ⟨c, hc, hp⟩
    cases c with
    | root => contradiction
    | anchor i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_le hc.2, .inl (.inl (.inl (.inl hp)))⟩
    | bridge i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_le hc.2, .inl (.inl (.inl (.inr hp)))⟩
    | left i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_le hc.2, .inl (.inl (.inr hp))⟩
    | right i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_le hc.2, .inl (.inr hp)⟩
    | hub i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_lt hc.2, .inr ⟨hc.2, .inl hp⟩⟩
    | wire i j => exact ⟨i,hc.1,j,Nat.lt_succ_of_lt hc.2, .inr ⟨hc.2, .inr hp⟩⟩

private theorem siteSet_eq {x : Input} (h : rows x ≤ cols x) :
    siteSet x = (grid x).holes.image site := by
  ext p
  rw [siteSet, run, min_eq_left h]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton,
    sites, mem_extra, Finset.mem_image, mem_holes]
  constructor
  · rintro (⟨g,hg,rfl⟩ | ⟨i,hi,j,hj,(rfl | rfl) | ⟨hj',
      ((rfl | rfl) | ⟨hk,rfl | rfl⟩) | ⟨hk,rfl⟩⟩⟩)
    · exact ⟨source g, hg, rfl⟩
    · exact ⟨seam i j false, ⟨hi, Nat.le_of_lt_succ hj⟩, rfl⟩
    · exact ⟨seam i j true, ⟨hi, Nat.le_of_lt_succ hj⟩, rfl⟩
    · exact ⟨wheel i j sw, ⟨hi,hj',trivial⟩, rfl⟩
    · exact ⟨wheel i j se, ⟨hi,hj',trivial⟩, rfl⟩
    · exact ⟨wheel i j nw, ⟨hi,hj',hk⟩, rfl⟩
    · exact ⟨wheel i j ne, ⟨hi,hj',hk⟩, rfl⟩
    · exact ⟨wheel i j we, ⟨hi,hj',hk⟩, rfl⟩
  · rintro ⟨k,hk,rfl⟩
    cases k with
    | source g => exact .inl ⟨g,hk,rfl⟩
    | seam i j b =>
      refine .inr ⟨i,hk.1,j,Nat.lt_succ_of_le hk.2,.inl ?_⟩
      cases b <;> simp
    | wheel i j c =>
      obtain ⟨hi,hj,hc⟩ := hk
      refine .inr ⟨i,hi,j,Nat.lt_succ_of_lt hj,.inr ⟨hj,?_⟩⟩
      cases c with
      | sw => exact .inl (.inl (.inl rfl))
      | se => exact .inl (.inl (.inr rfl))
      | nw => exact .inl (.inr ⟨hc,.inl rfl⟩)
      | ne => exact .inl (.inr ⟨hc,.inr rfl⟩)
      | we => exact .inr ⟨hc,rfl⟩

/-- If `0 < rows x ≤ cols x`, then `cappedLayout x` is `layout x`. -/
theorem cappedLayout_eq {x : Input} (hm : 0 < rows x) (h : rows x ≤ cols x) :
    cappedLayout x = layout x := by
  rw [layout_eq hm, cappedLayout, baseSet_eq h, siteSet_eq h, Finset.image_biUnion]

namespace Raw
open PolyRaw
open BinaryNatGcd (raw_getD mod2)

/-- The number of rows is a `PolyRaw` function of the input. -/
theorem rows_raw : PolyRaw rows := (const 3).natMul fst

/-- The number of columns is a `PolyRaw` function of the input. -/
theorem cols_raw : PolyRaw cols := (const 3).natMul (snd.comp length)

/-- The budget is a `PolyRaw` function of the input. -/
theorem budget_raw : PolyRaw budget :=
  (rows_raw.natMul (((const 2).natMul cols_raw).natAdd (const 1))).natAdd fst

private theorem col_le (x : Input) : cols x ≤ 3 * (bitEncode x).length := by
  have h := length_le_encode_list x.2
  rw [encode_prod, List.length_append]
  unfold cols; omega

private theorem col_range : PolyRaw fun x : Input => List.range (cols x + 1) := by
  apply (cols_raw.natAdd (const 1)).range (Polynomial.C 3 * Polynomial.X + 1)
  intro x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  have := col_le x
  omega

private theorem row_range : PolyRaw fun x : Input => List.range (min (rows x) (cols x)) := by
  have h : PolyRaw (fun x : Input => min (rows x) (cols x)) :=
    (ite_comp (decide_lt rows_raw cols_raw) rows_raw cols_raw).congr fun x => by split <;> omega
  apply h.range (Polynomial.C 3 * Polynomial.X)
  intro x
  simpa using (min_le_right (rows x) (cols x)).trans (col_le x)

variable {α : Type} [BitstringEncoding α] {u : α → Input} {i j : α → ℕ}

private theorem dest_raw (hu : PolyRaw u) (hj : PolyRaw j) :
    PolyRaw fun a => dest (u a) (j a) :=
  ((((hu.comp snd).pair (hj.natDiv (const 3))).comp (raw_getD [])).pair
    (mod2 hj (const 3))).comp (raw_getD 0)

private theorem panel_raw (hu : PolyRaw u) (hi : PolyRaw i) (hj : PolyRaw j) :
    Emits (fun a => panel (u a) (i a) (j a)) := by
  have hz := decide_eq hi (const 0)
  have hm := decide_eq (mod2 hj (const 3)) (const 0)
  have hl := decide_lt hj (hu.comp cols_raw)
  have hd := dest_raw hu hj
  have he := decide_eq hd hi
  have hp := decide_eq hd (hi.natSub (const 1))
  have ha : Emits (fun a => anchorPattern (u a) (i a) (j a)) :=
    (Emits.constant spine).union (Emits.cond hz
      (Emits.guard (decide_and hm hl) (Emits.constant lower))
      ((Emits.constant upper).union (Emits.guard (decide_and hl hp) (Emits.constant upperArm))))
  have hb : Emits (fun a => leftPattern (u a) (i a) (j a)) :=
    (Emits.constant acrossLeft).union (Emits.guard (decide_and (decide_lt (const 0) hj)
      (decide_eq (dest_raw hu (hj.natSub (const 1))) hi)) (Emits.constant armLeft))
  have hc : Emits (fun a => rightPattern (u a) (i a) (j a)) :=
    (Emits.constant acrossRight).union (Emits.guard (decide_and hl he) (Emits.constant armRight))
  have ht : Emits (fun a => hubPattern (u a) (i a) (j a)) :=
    (Emits.constant hubBase).union (Emits.guard
      (decide_and (decide_lt (hi.natAdd (const 1)) (hu.comp rows_raw))
        ((not_comp he).congr fun _ => decide_not.symm)) (Emits.constant hubTop))
  have hr : Emits (fun a => bottom (j a)) := Emits.cond hm (Emits.constant first)
    (Emits.cond (decide_eq (mod2 hj (const 3)) (const 1))
      (Emits.constant middle) (Emits.constant last))
  have hw : Emits (fun a => wirePattern (u a) (i a) (j a)) :=
    (Emits.constant stem).union (Emits.cond hz hr (Emits.guard
      ((not_comp hp).congr fun _ => decide_not.symm) (Emits.constant stemLong)))
  exact ((((Emits.translated hi hj ha).union
    (Emits.translated hi hj (Emits.constant {(0,0)}))).union
    (Emits.translated hi hj hb)).union (Emits.translated hi hj hc)).union
    (Emits.guard hl ((Emits.translated hi hj ht).union (Emits.translated hi hj hw)))

private theorem sites_raw (hu : PolyRaw u) (hi : PolyRaw i) (hj : PolyRaw j) :
    Emits (fun a => sites (u a) (i a) (j a)) := by
  have hd := decide_eq (dest_raw hu hj) hi
  have htop := decide_and (decide_lt (hi.natAdd (const 1)) (hu.comp rows_raw))
    ((not_comp hd).congr fun _ => decide_not.symm)
  have pt := Emits.corner hi hj
  exact ((pt (-1,0)).union (pt (1,0))).union (Emits.guard (decide_lt hj (hu.comp cols_raw))
    ((((pt (5,-3)).union (pt (11,-3))).union
      (Emits.guard htop ((pt (5,3)).union (pt (11,3))))).union
      (Emits.guard hd (pt (8,3)))))

private theorem run_raw (f : Input → ℕ → ℕ → Finset Pt)
    (hf : Emits (fun a : (Input × ℕ) × ℕ => f a.1.1 a.1.2 a.2)) :
    Emits (fun x => run x f) := by
  apply Emits.over (f := fun x i => (Finset.range (cols x+1)).biUnion (f x i)) row_range
  exact Emits.over (n := fun a : Input × ℕ => cols a.1 + 1)
    (f := fun a j => f a.1 a.2 j) (fst.comp col_range) hf

/-- Some `PolyRaw` map enumerates the points of each `cappedLayout x`. -/
theorem capped_raw : Emits cappedLayout := by
  have caps : Emits (fun x : Input => fibres x root) :=
    Emits.over (f := fun x j => shift (rows x) j cap) col_range
      (Emits.translated (fst.comp rows_raw) snd (Emits.constant cap))
  have base : Emits baseSet := caps.union
    (run_raw panel (panel_raw (fst.comp fst) (fst.comp snd) snd))
  have src : Emits (fun x : Input =>
      (Finset.range x.2.length).biUnion fun g => {site (source g)}) :=
    Emits.over (f := fun _ g => {site (source g)}) (snd.comp rangeLength)
      (Emits.corner (const 0) ((const 3).natMul snd) (24,-10))
  have junctions : Emits siteSet := src.union
    (run_raw sites (sites_raw (fst.comp fst) (fst.comp snd) snd))
  exact base.pluses.union junctions.crosses

end Raw
end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
