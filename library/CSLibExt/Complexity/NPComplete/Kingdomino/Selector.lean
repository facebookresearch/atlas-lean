/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.KingdominoDefs
import Mathlib.Order.SuccPred.Int
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.ByContra

/-!
# A grid obstruction for the KINGDOMINO reduction

The three arms of a selector start in three different directions from one cell and end at
one common cell. Comparing signed crossings of a vertical ray detects which arm is trapped
between the other two. The calculation works for walks: no simplicity assumption is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Selector

private abbrev Point := ℤ × ℤ

/-- **Board steps.** Adjacent cells differ by one on one axis and agree on the other.
This is a corollary of Mathlib's `SimpleGraph.boxProd_adj`, `SimpleGraph.hasse_adj` and
`Order.covBy_iff_add_one_eq`. -/
public theorem step {p q : ℤ × ℤ} (h : boardGraph.Adj p q) :
    (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨
    (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1 := by
  simpa only [boardGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Order.covBy_iff_add_one_eq] using h

-- Signed crossing by the directed edge p → q, measured just above and right of z.
private def flux (p q z : Point) : ℤ :=
  if p.2 > z.2 then (if p.1 > z.1 then 1 else 0) - (if q.1 > z.1 then 1 else 0)
  else 0

private def offset (z w p : Point) : ℤ :=
  if p.1 = max z.1 w.1 ∧ p.2 > z.2 then w.1 - z.1 else 0

private theorem flux_move {p q z w : Point} (hpq : boardGraph.Adj p q)
    (hzw : boardGraph.Adj z w) (hpz : p ≠ z) (hpw : p ≠ w) (hqz : q ≠ z) (hqw : q ≠ w) :
    flux p q w - flux p q z = offset z w q - offset z w p := by
  simp only [Ne, Prod.ext_iff] at hpz hpw hqz hqw
  obtain h | h := step hpq <;> obtain g | g := step hzw
  · simp only [flux, offset, h.2, g.2]
    split_ifs <;> omega
  · simp only [flux, offset, g.2, sub_self, ite_self]
    split_ifs <;> omega
  · simp only [flux, offset, h.2, sub_self, ite_self]
    split_ifs <;> omega
  · simp only [flux, offset, h.2, g.2, sub_self, ite_self]

-- Unlike an ordinary step, the first step shares the origin with the moving probe.
private def turn (b d w : Point) : ℤ :=
  if d.2 > b.2 ∧ w.1 < b.1 then 1 else if d.1 > b.1 ∧ w.2 < b.2 then -1 else 0

private theorem flux_origin {b d w : Point} (hd : boardGraph.Adj b d) (hw : boardGraph.Adj b w)
    : flux b d w - flux b d b = offset b w d - offset b w b + turn b d w := by
  have := step hd
  have := step hw
  simp only [flux, offset, turn, gt_iff_lt, lt_self_iff_false, and_false, ite_false]
  split_ifs <;> omega

private def dir (b d : Point) : Fin 4 :=
  if d.1 > b.1 then 0 else if d.2 > b.2 then 1 else if d.1 < b.1 then 2 else 3

private def corner (d w : Fin 4) : ℤ :=
  if d = 1 ∧ w = 2 then 1 else if d = 0 ∧ w = 3 then -1 else 0

private theorem dir_ne {b d w : Point} (hd : boardGraph.Adj b d) (hw : boardGraph.Adj b w)
    (hne : d ≠ w) : dir b d ≠ dir b w := by
  simp only [Ne, Prod.ext_iff] at hne
  have h₁ := step hd
  have h₂ := step hw
  unfold dir
  split_ifs <;> omega

private theorem corner_dir {b d w : Point} (hd : boardGraph.Adj b d) (hw : boardGraph.Adj b w) :
    turn b d w = corner (dir b d) (dir b w) := by
  have h₁ := step hd
  have h₂ := step hw
  unfold dir
  split_ifs <;> simp [turn, corner] <;> omega

private theorem turn_ne {b x y z : Point} (hx : boardGraph.Adj b x) (hy : boardGraph.Adj b y)
    (hz : boardGraph.Adj b z) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    turn b y x - turn b z x + (turn b z y - turn b x y) + (turn b x z - turn b y z) ≠ 0 := by
  have h : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
      corner j i - corner k i + (corner k j - corner i j) + (corner i k - corner j k) ≠ 0 := by
    decide +kernel
  rw [corner_dir hy hx, corner_dir hz hx, corner_dir hz hy, corner_dir hx hy,
    corner_dir hx hz, corner_dir hy hz]
  exact h _ _ _ (dir_ne hx hy hxy) (dir_ne hy hz hyz) (dir_ne hz hx hzx)

@[expose] public section

/-- **Walk within a set of cells.** Every step has both endpoints in `P`. -/
def Route (P : ℤ × ℤ → Prop) :=
  Relation.ReflTransGen fun x y => P x ∧ P y ∧ boardGraph.Adj x y

/-- **Coordinate box.** Pairs drawn from the coordinate projections of the selector. -/
def box (S : Finset (ℤ × ℤ)) := S.image Prod.fst ×ˢ S.image Prod.snd

end

-- Off the box the signed crossings telescope: either there are no crossings or the
-- whole path stays on the same side of the horizontal line through the probe.
private structure Field (S : Finset Point) (P : Point → Prop) (b d a : Point) where
  val : Point → ℤ
  move : ∀ {z w}, boardGraph.Adj z w → z ≠ b → w ≠ b → ¬P z → ¬P w →
    val w - val z = offset z w a - offset z w b
  start : ∀ {w}, boardGraph.Adj b w → ¬P w →
    val w - val b = offset b w a - offset b w b + turn b d w
  column : ∀ {z : Point}, z.1 ∉ S.image Prod.fst → val z = 0
  row : ∀ {z : Point}, z.2 ∉ S.image Prod.snd → (a.2 > z.2 ↔ b.2 > z.2) ∧ val z = flux b a z

private theorem absent {S : Finset Point} {b d : Point} (hb : b ∈ S) (hd : d ∈ S)
    (h : boardGraph.Adj b d) :
    (∀ z : Point, z.1 ∉ S.image Prod.fst → flux b d z = 0) ∧
    (∀ z : Point, z.2 ∉ S.image Prod.snd → (d.2 > z.2 ↔ b.2 > z.2)) := by
  have h' := step h
  constructor
  · intro z hz
    have hb' : b.1 ≠ z.1 := fun e => hz (Finset.mem_image.mpr ⟨b, hb, e⟩)
    have hd' : d.1 ≠ z.1 := fun e => hz (Finset.mem_image.mpr ⟨d, hd, e⟩)
    unfold flux
    split_ifs <;> omega
  · intro z hz
    have hb' : b.2 ≠ z.2 := fun e => hz (Finset.mem_image.mpr ⟨b, hb, e⟩)
    have hd' : d.2 ≠ z.2 := fun e => hz (Finset.mem_image.mpr ⟨d, hd, e⟩)
    omega

private theorem field_exists {S : Finset Point} {P : Point → Prop} {b d a : Point}
    (hb : b ∈ S) (hs : ∀ x, P x → x ∈ S) (hn : ¬P b) (hd : P d)
    (h : boardGraph.Adj b d) (r : Route P d a) : Nonempty (Field S P b d a) := by
  induction r with
  | refl =>
    have hh := absent hb (hs d hd) h
    refine ⟨⟨flux b d, ?_, ?_, fun {_} => hh.1 _, fun {z} hz => ⟨hh.2 z hz, rfl⟩⟩⟩
    · intro z w hw hz hw' hzP hwP
      exact flux_move h hw (Ne.symm hz) (Ne.symm hw') (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
    · intro w hw hwP
      exact flux_origin h hw
  | @tail p q _ e ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨hp, hq, hpq⟩ := e
    have hh := absent (hs _ hp) (hs _ hq) hpq
    refine ⟨⟨fun z => f.val z + flux p q z, ?_, ?_, ?_, ?_⟩⟩
    · intro z w hw hz hw' hzP hwP
      have := f.move hw hz hw' hzP hwP
      have := flux_move hpq hw (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      omega
    · intro w hw hwP
      have := f.start hw hwP
      have := flux_move hpq hw (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      omega
    · intro z hz
      rw [f.column hz, hh.1 _ hz, add_zero]
    · intro z hz
      obtain ⟨he, hf⟩ := f.row hz
      refine ⟨(hh.2 _ hz).trans he, ?_⟩
      rw [hf]
      unfold flux
      simp only [he]
      split <;> omega

private theorem Field.same {S : Finset Point} {P Q : Point → Prop} {b d e a w v : Point}
    (f : Field S P b d a) (g : Field S Q b e a) (hw : boardGraph.Adj b w)
    (hp : ¬P w) (hq : ¬Q w) (hv : v ∉ box S)
    (r : Route (fun z => z ≠ b ∧ ¬P z ∧ ¬Q z) w v) :
    f.val b + turn b d w = g.val b + turn b e w := by
  have h : f.val v - g.val v = f.val w - g.val w := by
    clear hv
    induction r with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, ht⟩ := h
      have := f.move ht h₁ h₄ h₂ h₅
      have := g.move ht h₁ h₄ h₃ h₆
      omega
  have hfg : f.val v = g.val v := by
    by_cases hx : v.1 ∈ S.image Prod.fst
    · have hy : v.2 ∉ S.image Prod.snd := fun hy => hv (Finset.mem_product.mpr ⟨hx, hy⟩)
      exact (f.row hy).2.trans (g.row hy).2.symm
    · rw [f.column hx, g.column hx]
  have := f.start hw hp
  have := g.start hw hq
  omega

/-- **A trapped arm.** Let `b` belong to a finite set `S` of board sites. Three subsets
`P i` of `S` exclude `b`. The three distinct neighbors `d i` of `b` each belong to their
own `P i` and to neither other set. Suppose each `d i` has a route to the same site `a`
within `P i`. Then for some `i`, every route from `d i` avoiding `b` and the other two
sets ends in the product of the coordinate projections of `S`. -/
public theorem trapped {S : Finset (ℤ × ℤ)} {P : Fin 3 → ℤ × ℤ → Prop}
    {b a : ℤ × ℤ} {d : Fin 3 → ℤ × ℤ} (hb : b ∈ S) (hs : ∀ i x, P i x → x ∈ S)
    (hn : ∀ i, ¬P i b) (hd : ∀ i, P i (d i)) (hi : Function.Injective d)
    (ha : ∀ i, boardGraph.Adj b (d i)) (hr : ∀ i, Route (P i) (d i) a)
    (sep : ∀ i j, i ≠ j → ¬P j (d i)) :
    ∃ i, ∀ v, Route (fun z => z ≠ b ∧ ∀ j, i ≠ j → ¬P j z) (d i) v → v ∈ box S := by
  classical
  by_contra! h
  let f := fun i => Classical.choice (field_exists hb (hs i) (hn i) (hd i) (ha i) (hr i))
  have eq (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      (f j).val b + turn b (d j) (d i) = (f k).val b + turn b (d k) (d i) := by
    obtain ⟨v, r, hv⟩ := h i
    refine (f j).same (f k) (ha i) (sep i j hij) (sep i k hik) hv ?_
    unfold Route at r ⊢
    refine Relation.ReflTransGen.mono ?_ _ _ r
    intro x y e
    exact ⟨⟨e.1.1, e.1.2 j hij, e.1.2 k hik⟩, ⟨e.2.1.1, e.2.1.2 j hij, e.2.1.2 k hik⟩, e.2.2⟩
  have := eq 0 1 2 (by decide) (by decide)
  have := eq 1 2 0 (by decide) (by decide)
  have := eq 2 0 1 (by decide) (by decide)
  apply turn_ne (ha 0) (ha 1) (ha 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  omega

/-- For any set of at most 20 sites, the product of its coordinate projections has at most
400 sites. -/
public theorem box_card {S : Finset (ℤ × ℤ)} (h : S.card ≤ 20) : (box S).card ≤ 400 := by
  rw [box, Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_image_le.trans h) (Finset.card_image_le.trans h)

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Selector
