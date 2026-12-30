/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Dense
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial time for the corrected figure

All variable loop bounds are unary counts. Boolean tests of membership in a tile, the
coarse region, or its correction use bounded searches and fixed finite tables. We count
adjacencies and tile scores before enumerating the final square and emitting just the
selected coordinates in their canonical encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Reduction

open Core Grid MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

private abbrev Raw := List Bool

private def Test (p : Raw → Prop) : Prop :=
  ∃ f : Raw → Bool, IsPolyTime f ∧ ∀ x, f x ↔ p x

variable {p q : Raw → Prop} {a b : Raw → ℕ} {w : Raw → Raw}

private theorem Test.congr (h : Test p) (e : ∀ x, p x ↔ q x) : Test q := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨f, hf, fun x => (hs x).trans (e x)⟩

private theorem Test.const (p : Prop) : Test (fun _ => p) := by
  classical
  exact ⟨fun _ => decide p, polyDecode (polyConst _), fun _ => decide_eq_true_iff⟩

private theorem Test.and (h : Test p) (k : Test q) : Test (fun x => p x ∧ q x) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyIteB hf hg (show IsPolyTime (fun _ : Raw => false) from
    polyDecode (polyConst _)), fun x => ?_⟩
  by_cases he : f x <;> simp [← ef, ← eg, he]

private theorem Test.or (h : Test p) (k : Test q) : Test (fun x => p x ∨ q x) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyIteB hf (show IsPolyTime (fun _ : Raw => true) from
    polyDecode (polyConst _)) hg, fun x => ?_⟩
  by_cases he : f x <;> simp [← ef, ← eg, he]

private theorem Test.not (h : Test p) : Test (fun x => ¬p x) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyNotB hf, fun x => by simp [← ef]⟩

private theorem Test.branch [DecidablePred p] (h : Test p) {l r : Raw → Raw}
    (hl : IsPolyTime l) (hr : IsPolyTime r) :
    IsPolyTime (fun x => if p x then l x else r x) := by
  obtain ⟨f, hf, ef⟩ := h
  simpa only [ef] using polyIte hf hl hr

private theorem Test.value [DecidablePred p] (h : Test p) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if p x then a x else b x) := by
  unfold PolyCount at *
  simpa only [apply_ite (fun n => List.replicate n false)] using h.branch ha hb

private theorem Test.table {α : Type} (S : Finset α) {P : Raw → α → Prop}
    (h : ∀ i, Test (fun x => P x i)) : Test (fun x => ∃ i ∈ S, P x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Test.const False
  | insert i S _ ih => simpa only [Finset.exists_mem_insert] using (h i).or ih

private theorem equal (ha : PolyCount a) (hb : PolyCount b) : Test (fun x => a x = b x) :=
  ⟨_, ha.eq hb, fun _ => decide_eq_true_iff⟩

private theorem less (ha : PolyCount a) (hb : PolyCount b) : Test (fun x => a x < b x) :=
  ⟨_, (ha.add (PolyCount.const 1)).le hb, fun _ => decide_eq_true_iff⟩

private theorem back (ha : PolyCount a) : PolyCount (fun z => a (afterFrame z)) :=
  polyAfterFrame.comp ha

private theorem index : PolyCount (fun z => (firstFrame z).length) :=
  PolyCount.length polyFirstFrame

private theorem total {f : Raw → ℕ → ℕ} (ha : PolyCount a)
    (hf : PolyCount (fun z => f (afterFrame z) (firstFrame z).length)) :
    PolyCount (fun x => ∑ i ∈ Finset.range (a x), f x i) := by
  have t := polyFlatMapRange (f := fun x i => List.replicate (f x i) false) ha hf
  unfold PolyCount
  convert t using 2 with x
  change List.replicate (∑ i ∈ Finset.range (a x), f x i) false = _
  induction a x with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, List.replicate_add, ih]

private theorem bounded {P : Raw → ℕ → Prop} (ha : PolyCount a)
    (hp : Test (fun z => P (afterFrame z) (firstFrame z).length)) :
    Test (fun x => ∃ i < a x, P x i) := by
  classical
  have ht := total (f := fun x i => if P x i then 1 else 0) ha
    (hp.value (PolyCount.const 1) (PolyCount.const 0))
  exact (less (PolyCount.const 0) ht).congr fun x => by simp [Finset.Nonempty]

private theorem skip (hw : IsPolyTime w) (ha : PolyCount a) :
    IsPolyTime (fun x => (w x).drop (a x)) := by
  simpa only [List.tail_iterate] using polyCountIterate polyTail (by simp) ha hw

private theorem sub (ha : PolyCount a) (hb : PolyCount b) : PolyCount (fun x => a x - b x) := by
  unfold PolyCount at ha ⊢
  simpa only [List.drop_replicate] using skip ha hb

private theorem quotient (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x / b x) := by
  have cut : Test (fun z => (firstFrame z).length < a (afterFrame z) / b (afterFrame z)) := by
    have t := (less (PolyCount.const 0) (back hb)).and
      (less (back ha) ((index.add (PolyCount.const 1)).mul (back hb))).not
    apply t.congr
    intro x
    by_cases h : 0 < b (afterFrame x)
    · simp only [h, true_and, not_lt]
      exact (Nat.le_div_iff_mul_le h).symm
    · simp [Nat.eq_zero_of_not_pos h]
  have ht := total (f := fun x i => if i < a x / b x then 1 else 0) ha
    (cut.value (PolyCount.const 1) (PolyCount.const 0))
  convert ht using 1
  funext x
  rw [Finset.sum_boole]
  have eq : (Finset.range (a x)).filter (fun i => i < a x / b x) = Finset.range (a x / b x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (Nat.div_le_self _ _)
  simp [eq]

private theorem remainder (ha : PolyCount a) (m : ℕ) : PolyCount (fun x => a x % m) := by
  simp only [Nat.mod_eq_sub_mul_div]
  exact sub ha ((PolyCount.const m).mul (quotient ha (PolyCount.const m)))

private theorem readBit (hw : IsPolyTime w) (ha : PolyCount a) :
    Test (fun x => (w x).getD (a x) false) := by
  refine ⟨_, polyHead (skip hw ha), fun x => ?_⟩
  simp only [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

private theorem takeOnes : IsPolyTime (fun x : Raw => x.takeWhile id) := by
  let st := fun (q b : Bool) => (q && b, if q && b then [true] else [])
  have off (x : Raw) : scan st (fun _ => []) false x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  have on (x : Raw) : scan st (fun _ => []) true x = x.takeWhile id := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      cases b
      · exact off x
      · exact congrArg (true :: ·) ih
  simpa only [funext on] using polyScan st (fun _ => []) true

private theorem columns : PolyCount cols := quotient (PolyCount.length polyId) (PolyCount.const 2)

private theorem polyRest : IsPolyTime rest := skip PadDense.isPolyTime_padDense
  (columns.add (PolyCount.const 1))

private theorem numRows : PolyCount count := PolyCount.length (polyRest.comp takeOnes)

private theorem flags : IsPolyTime payload := skip polyRest (numRows.add (PolyCount.const 1))

private theorem polySide : PolyCount side := by
  unfold side
  exact (PolyCount.const 1000).mul ((numRows.add columns).add (PolyCount.const 1))

private theorem signed (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) (s : Option Bool) :
    Test (fun x => sign (w x) (a x) (b x) = s) := by
  have n : PolyCount (fun x => cols (w x)) := hw.comp columns
  have i := (ha.mul ((PolyCount.const 2).mul n)).add ((PolyCount.const 2).mul hb)
  have h₁ := readBit (hw.comp flags) i
  have h₂ := readBit (hw.comp flags) (i.add (PolyCount.const 1))
  rcases s with _ | (_ | _)
  · apply (h₁.not.and h₂.not).congr
    intro x
    simp only [sign, Function.comp_apply]
    split_ifs <;> simp_all
  · apply (h₁.not.and h₂).congr
    intro x
    simp only [sign, Function.comp_apply]
    split_ifs <;> simp_all
  · apply h₁.congr
    intro x
    simp only [sign, Function.comp_apply]
    split_ifs <;> simp_all

private theorem fixed (A : Panel) (c : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : PolyCount a) (hb : PolyCount b) :
    Test (fun x => A.site (a x % m) (b x % n) = some c) := by
  let S := Finset.range m ×ˢ Finset.range n
  have t := Test.table S (P := fun x i => a x % m = i.1 ∧ b x % n = i.2 ∧
      A.site i.1 i.2 = some c) (fun i =>
    (equal (remainder ha m) (PolyCount.const i.1)).and
      ((equal (remainder hb n) (PolyCount.const i.2)).and (Test.const _)))
  apply t.congr
  intro x
  constructor
  · rintro ⟨⟨i, j⟩, _, e, e', h⟩
    rw [e, e']
    exact h
  · intro h
    exact ⟨(_, _), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm),
      Finset.mem_range.mpr (Nat.mod_lt _ hn)⟩, rfl, rfl, h⟩

private def Has (x : Raw) (i j : ℕ) (c : Bool) : Prop :=
  (i, j) ∈ (matrix x).net.sites ∧ (matrix x).net.large (i, j) = c

private theorem has_iff (x : Raw) (i j : ℕ) (c : Bool) : Has x i j c ↔
    i < width (cols x) ∧ j < depth (count x) + 6 ∧
    ((j < 6 ∧ ((i < 6 ∧ pad.site (i % 6) (j % 6) = some c) ∨
        (¬i < 6 ∧ (tie true).site ((i - 6) % 120) (j % 6) = some c))) ∨
     (¬j < 6 ∧ j < depth (count x) ∧
       ((i < 6 ∧ start.site (i % 6) ((j - 6) % 96) = some c) ∨
        (¬i < 6 ∧ ∃ s ∈ ({none, some false, some true} : Finset (Option Bool)),
          sign x ((j - 6) / 96) ((i - 6) / 120) = s ∧
          (slot s).site ((i - 6) % 120) ((j - 6) % 96) = some c))) ∨
     (¬j < depth (count x) ∧
       ((i < 6 ∧ pad.site (i % 6) ((j - depth (count x)) % 6) = some c) ∨
        (¬i < 6 ∧ (tie false).site ((i - 6) % 120) ((j - depth (count x)) % 6) = some c)))) := by
  have hs : Has x i j c ↔ i < width (cols x) ∧ j < depth (count x) + 6 ∧
      (matrix x).site i j = some c := by
    obtain ⟨hw, hh, _⟩ := formula_size (cols x) (count x) (sign x)
    rw [Has, Panel.mem_sites, matrix]
    simp only [hw, hh, Panel.net]
    cases (formula (count x) (cols x) (sign x)).site i j <;> simp [and_assoc]
  rw [hs]
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  rw [matrix, formula_site _ _ _ i j hi]
  have lookup (i j : ℕ) : (∃ s ∈ ({none, some false, some true} : Finset (Option Bool)),
      sign x ((j - 6) / 96) ((i - 6) / 120) = s ∧
      (slot s).site ((i - 6) % 120) ((j - 6) % 96) = some c) ↔
      (slot (sign x ((j - 6) / 96) ((i - 6) / 120))).site
        ((i - 6) % 120) ((j - 6) % 96) = some c := by
    constructor
    · rintro ⟨s, _, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, by rcases sign x ((j - 6) / 96) ((i - 6) / 120) with _ | (_ | _) <;> simp, rfl, h⟩
  rw [lookup]
  have d : 6 ≤ depth (count x) := by unfold depth; omega
  by_cases h : i < 6 <;> by_cases k : j < 6 <;> by_cases l : j < depth (count x) <;>
    first | omega | simp [h, k, l, Nat.mod_eq_of_lt, show j - depth (count x) < 6 by omega]

private theorem has (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) (c : Bool) :
    Test (fun x => Has (w x) (a x) (b x) c) := by
  have hn : PolyCount (fun x => cols (w x)) := hw.comp columns
  have hm : PolyCount (fun x => count (w x)) := hw.comp numRows
  have hd : PolyCount (fun x => depth (count (w x))) :=
    (PolyCount.const 6).add ((PolyCount.const 96).mul hm)
  have he : PolyCount (fun x => width (cols (w x))) :=
    (PolyCount.const 6).add ((PolyCount.const 120).mul hn)
  have hx := less ha (PolyCount.const 6)
  have hy := less hb (PolyCount.const 6)
  have hz := less hb hd
  have ax := sub ha (PolyCount.const 6)
  have by' := sub hb (PolyCount.const 6)
  have bz := sub hb hd
  simp only [has_iff]
  refine (less ha he).and ((less hb (hd.add (PolyCount.const 6))).and ?_)
  refine (hy.and ((hx.and ?_).or (hx.not.and ?_))).or
    ((hy.not.and (hz.and ((hx.and ?_).or (hx.not.and ?_)))).or
      (hz.not.and ((hx.and ?_).or (hx.not.and ?_))))
  · exact fixed pad c (by decide) (by decide) ha hb
  · exact fixed (tie true) c (by decide) (by decide) ax hb
  · exact fixed start c (by decide) (by decide) ha by'
  · apply Test.table
    intro s
    exact (signed hw (quotient by' (PolyCount.const 96)) (quotient ax (PolyCount.const 120)) s).and
      (fixed (slot s) c (by decide) (by decide) ax by')
  · exact fixed pad c (by decide) (by decide) ha bz
  · exact fixed (tie false) c (by decide) (by decide) ax bz

private theorem occupied (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) :
    Test (fun x => (a x, b x) ∈ (matrix (w x)).net.sites) := by
  apply ((has hw ha hb false).or (has hw ha hb true)).congr
  intro x
  unfold Has
  cases (matrix (w x)).net.large (a x, b x) <;> simp

private theorem tile_iff (x : Raw) (t : Tile) : t ∈ tiles x ↔
    ∃ i < width (cols x), ∃ j < depth (count x) + 6,
      (Has x i j false ∧ (t = ⟨anchor (i, j), 3⟩ ∨
        ∃ d ∈ (Finset.univ : Finset (Bool × Bool)),
          step (i, j) d.1 ∈ (matrix x).net.sites ∧
            t = ⟨anchor (i, j) + offset (some d), 1⟩)) ∨
      (Has x i j true ∧ t = ⟨anchor (i, j), 4⟩) := by
  obtain ⟨hw, hh, _⟩ := formula_size (cols x) (count x) (sign x)
  change (matrix x).w = _ at hw
  change (matrix x).h = _ at hh
  have origin (p : Cell) : (anchor p + offset none) = anchor p := by
    simp [offset, Prod.ext_iff]
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, a, ha, rfl⟩ := Net.mem_tiles.mp h
    obtain ⟨hi, hj, _⟩ := Panel.mem_sites.mp ha.1
    rw [hw] at hi
    rw [hh] at hj
    refine ⟨i, hi, j, hj, ?_⟩
    rcases a with _ | ⟨v, b⟩
    · cases h : (matrix x).net.large (i, j)
      · exact .inl ⟨⟨ha.1, h⟩, .inl (by simp [Net.tile, h, origin])⟩
      · exact .inr ⟨⟨ha.1, h⟩, by simp [Net.tile, h, origin]⟩
    · obtain ⟨hx, hv⟩ := ha.2 v b rfl
      exact .inl ⟨⟨ha.1, hx⟩, .inr ⟨(v, b), Finset.mem_univ _, hv, rfl⟩⟩
  · rintro ⟨i, _, j, _, ⟨⟨hp, hx⟩, he | ⟨⟨v, b⟩, _, hv, he⟩⟩ | ⟨⟨hp, hx⟩, he⟩⟩
    · exact Net.mem_tiles.mpr ⟨(i, j), none, ⟨hp, by simp⟩, by simp [Net.tile, hx, origin, he]⟩
    · refine Net.mem_tiles.mpr ⟨(i, j), some (v, b), ⟨hp, ?_⟩, he.symm⟩
      intro v' b' h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hx, hv⟩
    · exact Net.mem_tiles.mpr ⟨(i, j), none, ⟨hp, by simp⟩, by simp [Net.tile, hx, origin, he]⟩

private theorem member {z : Raw → ℕ} (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b)
    (hz : PolyCount z) : Test (fun x => (⟨(a x, b x), z x⟩ : Tile) ∈ tiles (w x)) := by
  have nw : PolyCount (fun x => width (cols (w x))) :=
    (PolyCount.const 6).add ((PolyCount.const 120).mul (show PolyCount (fun x => cols (w x)) from
      hw.comp columns))
  have nh : PolyCount (fun x => depth (count (w x)) + 6) :=
    ((PolyCount.const 6).add ((PolyCount.const 96).mul (show PolyCount (fun x => count (w x)) from
      hw.comp numRows))).add (PolyCount.const 6)
  simp only [tile_iff]
  apply bounded nw
  apply bounded (back nh)
  have h := polyAfterFrame.comp (polyAfterFrame.comp hw)
  have hi := back index
  have hj := index
  have hx := (((PolyCount.const 4).mul hi).add hj).add (PolyCount.const 1)
  have hy := (hi.add ((PolyCount.const 4).mul hj)).add (PolyCount.const 1)
  have h₁ := equal (back (back ha)) hx
  have h₂ := equal (back (back hb)) hy
  have h₃ := back (back hz)
  refine ((has h hi hj false).and (Test.or ?_ ?_)).or ((has h hi hj true).and ?_)
  · simp only [Tile.mk.injEq, Prod.ext_iff]
    exact (h₁.and h₂).and (equal h₃ (PolyCount.const 3))
  · apply Test.table
    rintro ⟨v, d⟩
    refine Test.and ?_ ?_
    · cases v
      · exact occupied h (hi.add (PolyCount.const 1)) hj
      · exact occupied h hi (hj.add (PolyCount.const 1))
    · let u := offset (some (v, d))
      have he := (equal (back (back ha)) (hx.add (PolyCount.const u.1))).and
        (equal (back (back hb)) (hy.add (PolyCount.const u.2)))
      simp only [Tile.mk.injEq, Prod.ext_iff]
      exact he.and (equal h₃ (PolyCount.const 1))
  · simp only [Tile.mk.injEq, Prod.ext_iff]
    exact (h₁.and h₂).and (equal h₃ (PolyCount.const 4))

private theorem cell_iff (x : Raw) (p : Cell) : p ∈ figure x ↔
    ∃ i < side x, ∃ j < side x, ∃ k ∈ Finset.range 5,
      (⟨(i, j), k⟩ : Tile) ∈ tiles x ∧
        ∃ q ∈ (Tile.shape ⟨(0, 0), k⟩).toFinset, (i, j) + q = p := by
  constructor
  · intro h
    obtain ⟨⟨⟨i, j⟩, k⟩, ht, hp⟩ := mem_board.mp h
    obtain ⟨q, hq, he⟩ := Tile.mem_region.mp hp
    obtain ⟨hx, hy, hk⟩ := tile_bound x ht
    dsimp only at hx hy hk
    exact ⟨i, by omega, j, by omega, k, Finset.mem_range.mpr hk, ht,
      q, List.mem_toFinset.mpr hq, he⟩
  · rintro ⟨i, _, j, _, k, _, ht, q, hq, he⟩
    exact mem_board.mpr ⟨_, ht, Tile.mem_region.mpr ⟨q, List.mem_toFinset.mp hq, he⟩⟩

private theorem cell (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) :
    Test (fun x => (a x, b x) ∈ figure (w x)) := by
  have h : PolyCount (fun x => side (w x)) := hw.comp polySide
  simp only [cell_iff]
  apply bounded h
  apply bounded (back h)
  apply Test.table
  intro k
  refine (member (polyAfterFrame.comp (polyAfterFrame.comp hw)) (back index) index
    (PolyCount.const k)).and ?_
  apply Test.table
  intro q
  simp only [Prod.ext_iff]
  exact (equal ((back index).add (PolyCount.const q.1)) (back (back ha))).and
    (equal (index.add (PolyCount.const q.2)) (back (back hb)))

private def square (s : ℕ) := Finset.range s ×ˢ Finset.range s

private theorem sumSquare {f : Raw → Cell → ℕ} (ha : PolyCount a)
    (hf : ∀ (w : Raw → Raw) (i j : Raw → ℕ), IsPolyTime w → PolyCount i → PolyCount j →
      PolyCount (fun x => f (w x) (i x, j x))) :
    PolyCount (fun x => ∑ p ∈ square (a x), f x p) := by
  simp only [square, Finset.sum_product]
  apply total ha
  apply total (back ha)
  exact hf _ _ _ (polyAfterFrame.comp polyAfterFrame) (back index) index

set_option maxRecDepth 4096 in
private theorem sumFigure {f : Raw → Cell → ℕ}
    (hf : ∀ (w : Raw → Raw) (i j : Raw → ℕ), IsPolyTime w → PolyCount i → PolyCount j →
      PolyCount (fun x => f (w x) (i x, j x))) :
    PolyCount (fun x => ∑ p ∈ figure x, f x p) := by
  have eq (x : Raw) : (∑ p ∈ figure x, f x p) =
      ∑ p ∈ square (side x), if p ∈ figure x then f x p else 0 := by
    have hb := figure_bound x
    generalize figure x = S at hb ⊢
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    intro p hp
    obtain ⟨hi, hj⟩ := hb p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
  simp only [eq]
  apply sumSquare polySide
  intro w i j hw hi hj
  exact (cell hw hi hj).value (hf w i j hw hi hj) (PolyCount.const 0)

private theorem area : PolyCount (fun x => (figure x).card) := by
  simp only [Finset.card_eq_sum_ones]
  exact sumFigure (f := fun _ _ => 1) (fun _ _ _ _ _ _ => PolyCount.const 1)

private theorem edges : PolyCount (fun x => (adj (figure x)).card) := by
  simp only [adj, Finset.card_filter, Finset.sum_product, Fintype.sum_bool]
  apply sumFigure
  intro w i j hw hi hj
  have one := PolyCount.const 1
  have zero := PolyCount.const 0
  exact ((cell hw hi (hj.add one)).value one zero).add ((cell hw (hi.add one) hj).value one zero)

set_option maxRecDepth 4096 in
private theorem limits_eq (x : Raw) : (∑ t ∈ tiles x, t.limit) =
    ∑ p ∈ square (side x), ∑ k ∈ Finset.range 5,
      if (⟨p, k⟩ : Tile) ∈ tiles x then (⟨p, k⟩ : Tile).limit else 0 := by
  have hb := @tile_bound x
  generalize tiles x = T at hb ⊢
  let S := square (side x) ×ˢ Finset.range 5
  let tile (u : Cell × ℕ) : Tile := ⟨u.1, u.2⟩
  have eq : (∑ u ∈ S with tile u ∈ T, (tile u).limit) = ∑ t ∈ T, t.limit := by
    apply Finset.sum_bij (fun u _ => tile u)
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · intro a _ b _ e
      exact Prod.ext (Tile.mk.inj e).1 (Tile.mk.inj e).2
    · intro t ht
      obtain ⟨hx, hy, hn⟩ := hb ht
      exact ⟨(t.o, t.n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩,
        Finset.mem_range.mpr hn⟩, ht⟩, rfl⟩
    · exact fun _ _ => rfl
  rw [← eq, Finset.sum_filter]
  exact Finset.sum_product _ _ _

private theorem limits : PolyCount (fun x => ∑ t ∈ tiles x, t.limit) := by
  simp only [limits_eq]
  apply sumSquare polySide
  intro w i j hw hi hj
  apply total (PolyCount.const 5)
  apply (member (polyAfterFrame.comp hw) (back hi) (back hj) index).value
  · exact (equal index (PolyCount.const 1)).value (PolyCount.const 1)
      ((equal index (PolyCount.const 3)).value (PolyCount.const 11) (PolyCount.const 30))
  · exact PolyCount.const 0

private theorem polyFactor : PolyCount factor := by
  unfold factor scale
  exact ((PolyCount.const 32).mul area).add (PolyCount.const 8)

private theorem polyCost : PolyCount cost := by
  unfold cost budget
  exact (polyFactor.mul (quotient (sub ((PolyCount.const 2).mul edges) limits)
    (PolyCount.const 2))).add ((PolyCount.const 16).mul area)

private theorem solid (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) :
    Test (fun x => Solid (figure (w x)) (factor (w x)) (a x, b x)) := by
  have h : PolyCount (fun x => factor (w x)) := hw.comp polyFactor
  exact cell hw (quotient ha h) (quotient hb h)

private theorem pixel (hw : IsPolyTime w) (ha : PolyCount a) (hb : PolyCount b) :
    Test (fun x => Pixel (figure (w x)) (factor (w x)) (a x, b x)) := by
  have ax := ha.add (PolyCount.const 1)
  have up := hb.add (PolyCount.const 1)
  have down := sub hb (PolyCount.const 1)
  exact (solid hw ha hb).or ((solid hw ax hb).and
    (((solid hw ha up).and (solid hw ax up).not).or
      ((solid hw ha down).and (solid hw ax down).not)))

set_option maxRecDepth 4096 in
open Classical in
private theorem encoded_pixels (w : Raw) : bitEncode (pixels w) =
    (List.range (side w * factor w)).flatMap fun i =>
      (List.range (side w * factor w)).flatMap fun j =>
        if Pixel (figure w) (factor w) (i, j) then delimit (bitEncode (i, j)) else [] := by
  have aux (z : List ℕ) (F : Cell → Prop) [DecidablePred F] :
      bitEncode ((z.flatMap fun i => z.map (Prod.mk i)).filter fun p => decide (F p)) =
        z.flatMap fun i => z.flatMap fun j =>
          if F (i, j) then delimit (bitEncode (i, j)) else [] := by
    rw [List.filter_flatMap, PolyRaw.encode_flatMap]
    apply List.flatMap_congr
    intro i hi
    clear hi
    induction z with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, List.flatMap_cons]
      split <;> simp only [PolyRaw.encode_cons, ih, List.nil_append]
  unfold pixels
  dsimp only
  exact aux (List.range (side w * factor w)) (Pixel (figure w) (factor w))

private theorem polyPixels : IsPolyTime (fun x => bitEncode (pixels x)) := by
  classical
  simp only [encoded_pixels]
  have h := polySide.mul polyFactor
  apply polyFlatMapRange h
  apply polyFlatMapRange (back h)
  refine (pixel (polyAfterFrame.comp polyAfterFrame) (back index) index).branch ?_ (polyConst [])
  exact (polyPack (back index).binary index.binary).comp polyDelimit

/-- The canonical bitstring of the corrected rectangular partition instance, with the
empty-formula branch, is computable in polynomial time on all raw words. -/
public theorem emit_poly : IsPolyTime emit := by
  unfold emit
  refine (equal numRows (PolyCount.const 0)).branch (polyConst _) ?_
  simp only [PolyRaw.encode_pair]
  exact polyPack polyPixels polyCost.binary

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Reduction
