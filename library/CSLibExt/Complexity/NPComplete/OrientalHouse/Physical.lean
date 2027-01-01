/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Engine
import Mathlib.Tactic.FinCases

/-!
# The ink on the white blocks

Away from the cut and the seeds, the table uses the current or previous
side of the block. The local open-side test includes the blank attachments.
Thus it reads the actual seam permutation, even at a patch boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Block Tile

variable (P : Plan) (pre : Before) (edge : Point → Fin 4 → Prop)

theorem stripe_side (h : P.Filled edge) {i j} (hi : i < P.rows) (hj : j < P.cols)
    {q} (hq : Within (index q)) (x : P.Paper) (eq : x.val = move i j + q) (d) :
    stripeSide (P.flags i j) q d ↔
    (x, d) ∈ Set.range (P.mark (P.full edge)) ∨ (P.mat (P.full edge)).Used x d := by
  have used := P.opened edge h.good (x, d)
  rw [P.open_iff] at used
  refine Iff.trans ?_ (or_congr (P.mark_iff (x, d) _) used.symm)
  simp only [stripeSide, P.read_core hi hj hq, P.read_ext hi hj hq, eq,
    h.localEdge hi hj q d hq]

private theorem no_label (x : P.Corner) {i j} (hi : i < P.rows) (hj : j < P.cols)
    {q} (hq : Within (index q)) (eq : x.1.val = move i j + q) :
    ¬∃ c, (P.flags i j).coreAt q x.2 (hubAt c) := by
  rintro ⟨c, hit⟩
  apply P.no_hub x c
  rw [eq]
  exact (P.read_core hi hj hq _ _).mp hit

theorem seed_read (j k) :
    let bond := P.full edge
    P.inkAt pre ((P.mat bond).atCorner (RotatedInk.seed P bond j k)) =
      (Paint.seed (RotatedInk.dir P j) k).encode (0, 0) := by
  intro bond
  let x : P.Corner := RotatedInk.seed P bond j k
  obtain ⟨i, r, q, hi, hr, hq, eq⟩ := P.block_decompose x.1.val x.1.property.1
  have off (e) : corner (move i r + q) x.2 ≠ corner Stamp.cutBlock e := by
    rw [← eq]
    intro he
    have bad : (RotatedInk.seed P bond j k).1.val = Stamp.cutBlock := (corner_inj he).1
    obtain ⟨⟨h, t⟩, rfl⟩ := P.numbering.surjective j
    rw [(P.seed_slot _ h t k).1] at bad
    let y := Core.seedCorner (P.span_bounds h).2 (P.slit h) t k
    exact P.not_cut (h := h) y.1.property.1
      (by unfold y; fin_cases k <;> simp [Core.seedCorner, Core.leaf]) bad
  let z := (RotatedInk.dir P j, k)
  have atSeed : P.coreAt x.1.val x.2 (seedAt z.1 z.2) :=
    (P.seed_iff x bond _ _).mpr ⟨j, rfl, rfl⟩
  have query (a : Fin 4 × Fin 8) :
      (P.flags i r).coreAt q x.2 (seedAt a.1 a.2) ↔ P.coreAt x.1.val x.2 (seedAt a.1 a.2) := by
    rw [eq]; exact P.read_core hi hr hq _ _
  have seed : ∃ a : Fin 4 × Fin 8, (P.flags i r).coreAt q x.2 (seedAt a.1 a.2) :=
    ⟨z, (query z).mpr atSeed⟩
  have he : seed.choose = z := by
    obtain ⟨a, b⟩ := P.single_seed (x := x) ((query _).mp seed.choose_spec) atSeed
    exact Prod.ext a b
  change P.inkAt pre (corner x.1.val x.2) = _
  rw [eq, P.regular pre hq i r (off 0) (off 1), draw,
    dite_eq_right (P.no_label x hi hr hq eq), dite_eq_left seed, he]
  rfl

private theorem ordinary (h : P.Filled edge) (x : P.Corner)
    (nz : corner x.1.val x.2 ≠ corner Stamp.cutBlock 0)
    (ns : corner x.1.val x.2 ≠ corner Stamp.cutBlock 1)
    (none : ∀ j k, x ≠ RotatedInk.seed P (P.full edge) j k) :
    letI := Classical.propDecidable
    let S := P.mat (P.full edge)
    let marked := Set.range (P.mark (P.full edge))
    let into := fun x => if x ∈ marked then x.2 + 2 else S.arrow x
    let out := fun x => if x ∈ marked then x.2 else S.arrow x
    let u := P.inkAt pre (S.atCorner x)
    (u.1 % 8, u.2) = if RotatedInk.early P (P.full edge) pre x then
      (0, Block.code (into (S.seams.contour.symm x))) else (1, Block.code (out x)) := by
  classical
  let S := P.mat (P.full edge)
  let marked := Set.range (P.mark (P.full edge))
  have fixed (y) (on : y ∈ marked) : S.exchange y = y := by
    obtain ⟨j, rfl⟩ := on
    exact S.fixed (P.unused_mark _ j)
  have prev := incoming (S := S) (· ∈ marked) fixed x
  obtain ⟨i, j, q, hi, hj, hq, eq⟩ := P.block_decompose x.1.val x.1.property.1
  have noSeed : ¬∃ z : Fin 4 × Fin 8, (P.flags i j).coreAt q x.2 (seedAt z.1 z.2) := by
    rintro ⟨z, hit⟩
    have core := (P.read_core hi hj hq _ _).mp hit
    rw [← eq] at core
    obtain ⟨t, e, -⟩ := (P.seed_iff x (P.full edge) _ _).mp core
    exact none t z.2 e
  have before : (P.flags i j).coreAt q x.2 (beforeAt pre) ↔
      RotatedInk.early P (P.full edge) pre x := by
    rw [P.read_core hi hj hq, ← eq]
    exact P.early_iff x _ _
  have raw : P.inkAt pre (S.atCorner x) =
      (draw pre (P.flags i j) q x.2).encode (Stamp.rc (corner q x.2)) := by
    change P.inkAt pre (corner x.1.val x.2) = _
    rw [eq] at nz ns ⊢
    exact P.regular pre hq i j nz ns
  rw [draw, dite_eq_right (P.no_label x hi hj hq eq), dite_eq_right noSeed] at raw
  dsimp only at prev ⊢
  have flag := P.stripe_side edge h hi hj hq x.1 eq
  have select (d u v : Fin 4)
      [Decidable (stripeSide (P.flags i j) q d)]
      [Decidable ((x.1, d) ∈ marked ∨ S.Used x.1 d)] :
      (if stripeSide (P.flags i j) q d then u else v) =
        if (x.1, d) ∈ marked ∨ S.Used x.1 d then u else v := by
    by_cases a : stripeSide (P.flags i j) q d
    · rw [ite_eq_left a, ite_eq_left ((flag d).mp a)]
    rw [ite_eq_right a, ite_eq_right (mt (flag d).mpr a)]
  by_cases e : RotatedInk.early P (P.full edge) pre x
  · rw [ite_eq_left (before.mpr e)] at raw
    rw [raw, ite_eq_left e, prev]
    simp only [Paint.encode, stripe, Nat.mul_add_mod]
    exact Prod.ext rfl (congrArg Block.code (@select (x.2 - 1) (x.2 + 1) x.2
      (Classical.propDecidable _) (Classical.propDecidable _)))
  rw [ite_eq_right (mt before.mp e)] at raw
  rw [raw, ite_eq_right e]
  have direction (T : Sewing) (z : T.White × Fin 4) (m : Prop) :
      (if m then z.2 else T.arrow z) = if m ∨ T.Used z.1 z.2 then z.2 else z.2 + 1 := by
    unfold Sewing.arrow
    split_ifs <;> tauto
  have out := direction S x (x ∈ marked)
  simp only [Paint.encode, stripe, Nat.mul_add_mod]
  exact Prod.ext rfl (congrArg Block.code ((select x.2 x.2 (x.2 + 1)).trans out.symm))

theorem white_read (h : P.Filled edge) :
    RotatedInk.Reads P (P.full edge) pre (P.inkAt pre) := by
  exact ⟨P.seed_read pre edge, (P.at_cut pre).1, (P.at_cut pre).2, P.ordinary pre edge h⟩

theorem plain (x : P.Corner) : (P.inkAt pre (corner x.1.val x.2)).1 ≠ 6 := by
  by_cases nz : corner x.1.val x.2 = corner Stamp.cutBlock 0
  · rw [nz, (P.at_cut pre).1]; decide
  by_cases ns : corner x.1.val x.2 = corner Stamp.cutBlock 1
  · rw [ns, (P.at_cut pre).2]; decide
  obtain ⟨i, j, q, hi, hj, hq, eq⟩ := P.block_decompose x.1.val x.1.property.1
  rw [eq] at nz ns ⊢
  rw [P.regular pre hq i j nz ns, draw, dite_eq_right (P.no_label x hi hj hq eq)]
  split_ifs <;> simp only [Paint.encode, stripe] <;> first | omega | split <;> omega

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
