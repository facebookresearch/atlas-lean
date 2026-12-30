/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Hardness of partial three - dimensional grid recognition

`satDec_polyManyOneRed_partialThreeDimensionalGridRecognition` uses a pair of rigid plates.
A rail running under all clauses occupies one of two tracks for each variable. Above it,
a column of leaves for each clause has one fewer shared space than leaves. A leaf can take
the remaining space only by displacing a blocker into a free literal track.

The plates occupy levels 0–1 and 5–6. At level 2 the rail for variable `i` follows the
line `y = axis i ± 1`, leaving the track of its true literal free. At level 4 each clause
has one leaf for each signed variable, with consecutive pegs two units apart. A leaf must
use one of the gaps between pegs or descend to level 3. Its blocker there can move down
and sideways relative to the leaf, to level 2 in the next column, only for a literal in
the clause. In a satisfying placement, leaves on either side of the chosen one point
inward, filling the gaps exactly. No nonedge imposes a constraint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

open MetaMathlibExt BitstringEncoding StatMech.Lattice Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance)

private abbrev V := ℕ × ℕ × ℕ
private abbrev P := ℤ × ℤ × ℤ
private abbrev pt (x y z : ℕ) : P := (↑x, ↑y, ↑z)

private def Near (a b : P) : Prop :=
  (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs = 1

private theorem Near.symm {a b : P} (h : Near a b) : Near b a := by
  unfold Near at *
  rwa [← Int.natAbs_neg (b.1 - a.1), ← Int.natAbs_neg (b.2.1 - a.2.1),
    ← Int.natAbs_neg (b.2.2 - a.2.2), neg_sub, neg_sub, neg_sub]

private abbrev width (m : ℕ) := 4 * m + 4
private abbrev height (n : ℕ) := 4 * n + 2
private abbrev col (j : ℕ) := 4 * j + 3
private abbrev row (k : ℕ) := 2 * k + 3
private abbrev axis (i : ℕ) := 4 * i + 4

-- The wall at x = 0,1 joins the plates. The strips at heights 2,3,4 fix the pegs.
private abbrev Frame (m n x y z : ℕ) : Prop :=
  x ≤ width m ∧ y ≤ height n ∧ z ≤ 6 ∧
  (x ≤ 1 ∨ y = 0 ∨ z ≤ 1 ∨ 5 ≤ z ∨ (z = 2 ∧ y % 2 = 0) ∨
    (z = 3 ∧ x % 4 ≠ 3) ∨ (z = 4 ∧ (x % 4 ≠ 3 ∨ y % 2 = 1 ∨ y = 2 ∨ y = height n)))

-- Tags 7, 8 and 9 denote the rails, clause leaves and blockers, respectively.
private abbrev Valid (m n : ℕ) (p : V) : Prop :=
  Frame m n p.1 p.2.1 p.2.2 ∨
  (p.2.2 = 7 ∧ 2 ≤ p.1 ∧ p.1 ≤ width m ∧ p.2.1 < n) ∨
  ((p.2.2 = 8 ∨ p.2.2 = 9) ∧ p.1 < m ∧ p.2.1 < 2 * n)

private abbrev Step (a b : V) : Prop :=
  (b.1 = a.1 + 1 ∧ b.2.1 = a.2.1 ∧ b.2.2 = a.2.2) ∨
  (b.1 = a.1 ∧ b.2.1 = a.2.1 + 1 ∧ b.2.2 = a.2.2) ∨
  (b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 + 1)

private abbrev Link (lit : ℕ → ℕ → Bool) (a b : V) : Prop :=
  (a.2.2 ≤ 6 ∧ b.2.2 ≤ 6 ∧ Step a b) ∨
  (a.2.2 = 7 ∧ (b = (a.1, axis a.2.1, 2) ∨ b = (a.1 + 1, a.2.1, 7))) ∨
  (a.2.2 = 8 ∧ b = (col a.1, row a.2.1, 4)) ∨
  (a.2.2 = 9 ∧ (b = (col a.1 + 1, row a.2.1, 3) ∨
    (lit a.1 a.2.1 = false ∧ b = (col a.1, row a.2.1, 4))))

private structure Drawing (m n : ℕ) (lit : ℕ → ℕ → Bool) (f : V → P) : Prop where
  inj : ∀ {a b}, Valid m n a → Valid m n b → f a = f b → a = b
  edge : ∀ {a b}, Valid m n a → Valid m n b → Link lit a b → Near (f a) (f b)

private def Solves (m n : ℕ) (lit : ℕ → ℕ → Bool) : Prop :=
  ∃ t : ℕ → ℕ, (∀ i, t i ≤ 1) ∧ ∀ j < m, ∃ k < 2 * n, lit j k = true ∧ k % 2 = t (k / 2)

variable {m n : ℕ} {lit : ℕ → ℕ → Bool} {f : V → P}

/-! ### Placing the pieces -/

private def place (t pick : ℕ → ℕ) (a : V) : P :=
  let x := a.1
  let y := a.2.1
  if a.2.2 = 7 then pt x (axis y + 1 - 2 * t y) 2
  else if a.2.2 = 8 then
    if y = pick x then pt (col x) (row y) 3
    else pt (col x) (if y < pick x then row y + 1 else row y - 1) 4
  else if a.2.2 = 9 then
    if y = pick x then pt (col x + 1) (row y) 2 else pt (col x) (row y) 3
  else pt x y a.2.2

private theorem place_fixed {x y z : ℕ} (hz : z ≤ 6) (t pick : ℕ → ℕ) :
    place t pick (x, y, z) = pt x y z := by
  simp [place, show z ≠ 7 by omega, show z ≠ 8 by omega, show z ≠ 9 by omega]

set_option maxHeartbeats 600000 in
-- The coordinate checks split over the different kinds of moving vertices.
private theorem place_free {t pick : ℕ → ℕ} (ht : ∀ i, t i ≤ 1)
    (hp : ∀ j < m, pick j < 2 * n ∧ (pick j) % 2 = t (pick j / 2))
    {x y z u v w : ℕ} (ha : Frame m n x y z) (hb : Valid m n (u, v, w))
    (hw : 6 < w) : pt x y z ≠ place t pick (u, v, w) := by
  have hv := ht v
  have hpu : u < m → pick u < 2 * n := fun h => (hp u h).1
  have h7 : w = 7 → 2 ≤ u := by simp only [Valid, Frame] at hb; omega
  have h8 : w = 8 → u < m ∧ v < 2 * n := by simp only [Valid, Frame] at hb; omega
  have h9 : w = 9 → u < m ∧ v < 2 * n := by simp only [Valid, Frame] at hb; omega
  clear hb hp ht
  intro e
  simp only [Frame, height, width] at ha
  simp only [place, pt, col, row, axis] at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

set_option maxHeartbeats 600000 in
-- The coordinate checks split over the different kinds of moving vertices.
private theorem place_inj {t pick : ℕ → ℕ} (ht : ∀ i, t i ≤ 1)
    (hp : ∀ j < m, pick j < 2 * n ∧ (pick j) % 2 = t (pick j / 2))
    {a b : V} (ha : Valid m n a) (hb : Valid m n b) (e : place t pick a = place t pick b) :
    a = b := by
  obtain ⟨x, y, z⟩ := a
  obtain ⟨u, v, w⟩ := b
  by_cases hz : z ≤ 6
  · rw [place_fixed hz] at e
    by_cases hw : w ≤ 6
    · rw [place_fixed hw] at e
      simpa [pt] using e
    · have hf : Frame m n x y z := ha.resolve_right (by dsimp; omega)
      exact (place_free ht hp hf hb (by omega) e).elim
  by_cases hw : w ≤ 6
  · rw [place_fixed hw] at e
    have hf : Frame m n u v w := hb.resolve_right (by dsimp; omega)
    exact (place_free ht hp hf ha (by omega) e.symm).elim
  have hx := ht y
  have hu := ht v
  have hxy : z = 9 → y = pick x → y / 2 = v → y % 2 = t v := by
    rintro rfl rfl rfl
    exact (hp x (by simp only [Valid, Frame] at ha; omega)).2
  have huv : w = 9 → v = pick u → v / 2 = y → v % 2 = t y := by
    rintro rfl rfl rfl
    exact (hp u (by simp only [Valid, Frame] at hb; omega)).2
  have tags : (z = 7 ∨ z = 8 ∨ z = 9) ∧ (w = 7 ∨ w = 8 ∨ w = 9) := by
    simp only [Valid, Frame] at ha hb; omega
  clear ha hb ht hp
  have hpick : x = u → pick x = pick u := congrArg pick
  simp only [place, pt, col, row, axis, Prod.mk.injEq] at e ⊢
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

private theorem place_edge {t pick : ℕ → ℕ} (ht : ∀ i, t i ≤ 1)
    (hp : ∀ j < m, lit j (pick j) = true) {a b : V} (ha : Valid m n a)
    (he : Link lit a b) : Near (place t pick a) (place t pick b) := by
  obtain ⟨x, y, z⟩ := a
  obtain ⟨u, v, w⟩ := b
  simp only [Link, Prod.mk.injEq] at he
  rcases he with ⟨hz, hw, hs⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | ⟨hn, h⟩⟩
  · rw [place_fixed hz, place_fixed hw]
    simp only [Near, Step] at *
    omega
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h
  · have := ht y
    simp [Near, place, axis, pt]
    omega
  · simp [Near, place, pt]
  · simp [Near, place, pt, row]
    split_ifs <;> simp
  · simp [Near, place, pt]
    split_ifs <;> simp
  · have hj : x < m := by simp only [Valid, Frame] at ha; omega
    have hne : y ≠ pick x := fun h => by rw [h, hp x hj] at hn; contradiction
    simp [Near, place, pt, hne]

private theorem draw_of_solves (h : Solves m n lit) : ∃ f, Drawing m n lit f := by
  classical
  obtain ⟨t, ht, h⟩ := h
  choose! pick hp using h
  exact ⟨place t pick, place_inj ht (fun j hj => ⟨(hp j hj).1, (hp j hj).2.2⟩),
    fun ha _ => place_edge ht (fun j hj => (hp j hj).2.1) ha⟩

/-! ### Orienting a drawing -/

private theorem no_reverse {a b c d : P} (ab : Near a b) (bd : Near b d) (cd : Near c d)
    (ad : a ≠ d) : b ≠ a + a - c := by
  rintro rfl
  simp only [Near, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add] at *
  omega

private abbrev Board (m n : ℕ) (v : V) := Frame m n v.1 v.2.1 v.2.2

private theorem Drawing.step (h : Drawing m n lit f) {a b : V} (ha : Board m n a)
    (hb : Board m n b) (s : Step a b) : Near (f a) (f b) :=
  h.edge (.inl ha) (.inl hb) (.inl ⟨ha.2.2.1, hb.2.2.1, s⟩)

private theorem Drawing.diff (h : Drawing m n lit f) {a b : V} (ha : Board m n a)
    (hb : Board m n b) (e : a ≠ b) : f a ≠ f b := fun he => e (h.inj (.inl ha) (.inl hb) he)

private theorem Drawing.corner (h : Drawing m n lit f) {a b c d : V} (ha : Board m n a)
    (hb : Board m n b) (hc : Board m n c) (hd : Board m n d)
    (ab : Step a b) (bd : Step b d) (cd : Step c d) (bc : b ≠ c) (ad : a ≠ d) :
    f b ≠ f c ∧ f b ≠ f a + f a - f c :=
  ⟨h.diff hb hc bc, no_reverse (h.step ha hb ab) (h.step hb hd bd) (h.step hc hd cd)
    (h.diff ha hd ad)⟩

private theorem Drawing.map (h : Drawing m n lit f) (g : P → P) (hi : Function.Injective g)
    (hg : ∀ {a b}, Near a b → Near (g a) (g b)) : Drawing m n lit (g ∘ f) :=
  ⟨fun ha hb he => h.inj ha hb (hi he), fun ha hb he => hg (h.edge ha hb he)⟩

private abbrev Origin (f : V → P) := f (0, 0, 0) = pt 0 0 0
private abbrev Oriented (f : V → P) := Origin f ∧ f (1, 0, 0) = pt 1 0 0 ∧
  f (0, 1, 0) = pt 0 1 0 ∧ f (0, 0, 1) = pt 0 0 1

private theorem directions {v : P} (h : Near (pt 0 0 0) v) :
    v = pt 1 0 0 ∨ v = (-1, 0, 0) ∨ v = pt 0 1 0 ∨ v = (0, -1, 0) ∨
    v = pt 0 0 1 ∨ v = (0, 0, -1) := by
  rcases v with ⟨x, y, z⟩
  simp only [Near, pt, Nat.cast_zero, Nat.cast_one, Prod.mk.injEq] at *
  by_cases hx : x = 0
  · right; right
    by_cases hy : y = 0
    · right; right; omega
    · have : z = 0 := by omega
      omega
  · have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    exact (show x = 1 ∨ x = -1 by omega).elim (fun h => .inl ⟨h, hy, hz⟩)
      (fun h => .inr (.inl ⟨h, hy, hz⟩))

set_option maxHeartbeats 800000 in
-- Check the signed permutations that align the three axes at the origin.
private theorem Drawing.orient (h : Drawing m n lit f) : ∃ g, Drawing m n lit g ∧ Oriented g := by
  have tiny (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
      Board m n (x, y, z) := by
    change Frame m n x y z
    exact ⟨by unfold width; omega, by unfold height; omega, by omega, .inl hx⟩
  have a := tiny 0 0 0 (by decide) (by decide) (by decide)
  have b := tiny 1 0 0 (by decide) (by decide) (by decide)
  have c := tiny 0 1 0 (by decide) (by decide) (by decide)
  have d := tiny 0 0 1 (by decide) (by decide) (by decide)
  have h₀ : ∃ g, Drawing m n lit g ∧ Origin g := by
    refine ⟨_, h.map (fun p => p - f (0, 0, 0)) (fun _ _ => sub_left_inj.mp) ?_, ?_⟩
    · simp only [Near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right, imp_self,
        implies_true]
    · simp [Origin, pt]; rfl
  obtain ⟨g, hg, e⟩ := h₀
  have h₁ : ∃ g, Drawing m n lit g ∧ Origin g ∧ g (1, 0, 0) = pt 1 0 0 := by
    have hn := hg.step a b (by decide)
    rw [e] at hn
    rcases directions hn with r | r | r | r | r | r
    · exact ⟨g, hg, e, r⟩
    case' inr.inl => refine ⟨_, hg.map (fun p => (-p.1, p.2.1, p.2.2)) ?_ ?_, ?_, ?_⟩
    case' inr.inr.inl => refine ⟨_, hg.map (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_, ?_, ?_⟩
    case' inr.inr.inr.inl => refine ⟨_, hg.map (fun p => (-p.2.1, p.1, p.2.2)) ?_ ?_, ?_, ?_⟩
    case' inr.inr.inr.inr.inl => refine ⟨_, hg.map (fun p => (p.2.2, p.2.1, p.1)) ?_ ?_, ?_, ?_⟩
    case' inr.inr.inr.inr.inr => refine ⟨_, hg.map (fun p => (-p.2.2, p.2.1, p.1)) ?_ ?_, ?_, ?_⟩
    all_goals
      unfold Origin at e
      first
      | solve | simp [Function.Injective, Prod.ext_iff, Origin, e, r, pt]
      | intro a b hNear; simp only [Near] at hNear ⊢; omega
  obtain ⟨g, hg, e, ex⟩ := h₁
  have h₂ : ∃ g, Drawing m n lit g ∧ Origin g ∧ g (1, 0, 0) = pt 1 0 0 ∧
      g (0, 1, 0) = pt 0 1 0 := by
    have hn := hg.step a c (by decide)
    have hr := hg.corner a c b (tiny 1 1 0 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [e] at hn
    rw [e, ex] at hr
    rcases directions hn with r | r | r | r | r | r
    · exact (hr.1 r).elim
    · exact (hr.2 r).elim
    · exact ⟨g, hg, e, ex, r⟩
    case' inr.inr.inr.inl => refine ⟨_, hg.map (fun p => (p.1, -p.2.1, p.2.2)) ?_ ?_, ?_, ?_, ?_⟩
    case' inr.inr.inr.inr.inl =>
      refine ⟨_, hg.map (fun p => (p.1, p.2.2, p.2.1)) ?_ ?_, ?_, ?_, ?_⟩
    case' inr.inr.inr.inr.inr =>
      refine ⟨_, hg.map (fun p => (p.1, -p.2.2, p.2.1)) ?_ ?_, ?_, ?_, ?_⟩
    all_goals
      unfold Origin at e
      first
      | solve | simp [Function.Injective, Prod.ext_iff, Origin, e, ex, r, pt]
      | intro a b hNear; simp only [Near] at hNear ⊢; omega
  obtain ⟨g, hg, e, ex, ey⟩ := h₂
  have hn := hg.step a d (by decide)
  have hr := hg.corner a d b (tiny 1 0 1 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := hg.corner a d c (tiny 0 1 1 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [e] at hn
  rw [e, ex] at hr
  rw [e, ey] at hs
  rcases directions hn with r | r | r | r | r | r
  · exact (hr.1 r).elim
  · exact (hr.2 r).elim
  · exact (hs.1 r).elim
  · exact (hs.2 r).elim
  · exact ⟨g, hg, e, ex, ey, r⟩
  · refine ⟨_, hg.map (fun p => (p.1, p.2.1, -p.2.2)) ?_ ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      unfold Origin at e
      first
      | solve | simp [Function.Injective, Prod.ext_iff, Origin, e, ex, ey, r, pt]
      | intro a b hNear; simp only [Near] at hNear ⊢; omega

/-! ### Propagating coordinates through the frame -/

private abbrev AtSite (f : V → P) (x y z : ℕ) := f (x, y, z) = pt x y z

private theorem Drawing.xy (h : Drawing m n lit f) {x y z : ℕ}
    (a : Frame m n x y z) (b : Frame m n (x + 1) y z) (c : Frame m n x (y + 1) z)
    (d : Frame m n (x + 1) (y + 1) z) (pa : AtSite f x y z) (pb : AtSite f (x + 1) y z)
    (pc : AtSite f x (y + 1) z) : AtSite f (x + 1) (y + 1) z := by
  have hb := h.step (a := (x + 1, y, z)) (b := (x + 1, y + 1, z)) b d (.inr (.inl ⟨rfl, rfl, rfl⟩))
  have hc := h.step (a := (x, y + 1, z)) (b := (x + 1, y + 1, z)) c d (.inl ⟨rfl, rfl, rfl⟩)
  have hn := h.diff (a := (x, y, z)) (b := (x + 1, y + 1, z)) a d (by simp)
  rw [pb] at hb
  rw [pc] at hc
  rw [pa] at hn
  clear * - hb hc hn
  simp only [AtSite, pt, Near, ne_eq, Prod.ext_iff] at *
  omega

private theorem Drawing.xz (h : Drawing m n lit f) {x y z : ℕ}
    (a : Frame m n x y z) (b : Frame m n (x + 1) y z) (c : Frame m n x y (z + 1))
    (d : Frame m n (x + 1) y (z + 1)) (pa : AtSite f x y z) (pb : AtSite f (x + 1) y z)
    (pc : AtSite f x y (z + 1)) : AtSite f (x + 1) y (z + 1) := by
  have hb := h.step (a := (x + 1, y, z)) (b := (x + 1, y, z + 1)) b d (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have hc := h.step (a := (x, y, z + 1)) (b := (x + 1, y, z + 1)) c d (.inl ⟨rfl, rfl, rfl⟩)
  have hn := h.diff (a := (x, y, z)) (b := (x + 1, y, z + 1)) a d (by simp)
  rw [pb] at hb
  rw [pc] at hc
  rw [pa] at hn
  clear * - hb hc hn
  simp only [AtSite, pt, Near, ne_eq, Prod.ext_iff] at *
  omega

private theorem Drawing.yz (h : Drawing m n lit f) {x y z : ℕ}
    (a : Frame m n x y z) (b : Frame m n x (y + 1) z) (c : Frame m n x y (z + 1))
    (d : Frame m n x (y + 1) (z + 1)) (pa : AtSite f x y z) (pb : AtSite f x (y + 1) z)
    (pc : AtSite f x y (z + 1)) : AtSite f x (y + 1) (z + 1) := by
  have hb := h.step (a := (x, y + 1, z)) (b := (x, y + 1, z + 1)) b d (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have hc := h.step (a := (x, y, z + 1)) (b := (x, y + 1, z + 1)) c d (.inr (.inl ⟨rfl, rfl, rfl⟩))
  have hn := h.diff (a := (x, y, z)) (b := (x, y + 1, z + 1)) a d (by simp)
  rw [pb] at hb
  rw [pc] at hc
  rw [pa] at hn
  clear * - hb hc hn
  simp only [AtSite, pt, Near, ne_eq, Prod.ext_iff] at *
  omega

private theorem Drawing.xzDown (h : Drawing m n lit f) {x y z : ℕ}
    (a : Frame m n x y z) (b : Frame m n (x + 1) y z) (c : Frame m n x y (z + 1))
    (d : Frame m n (x + 1) y (z + 1)) (pa : AtSite f x y z) (pc : AtSite f x y (z + 1))
    (pd : AtSite f (x + 1) y (z + 1)) : AtSite f (x + 1) y z := by
  have ha := h.step (a := (x, y, z)) (b := (x + 1, y, z)) a b (.inl ⟨rfl, rfl, rfl⟩)
  have hd := h.step (a := (x + 1, y, z)) (b := (x + 1, y, z + 1)) b d (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have hn := h.diff (a := (x, y, z + 1)) (b := (x + 1, y, z)) c b (by simp)
  rw [pa] at ha
  rw [pd] at hd
  rw [pc] at hn
  clear * - ha hd hn
  simp only [AtSite, pt, Near, ne_eq, Prod.ext_iff] at *
  omega

private theorem Drawing.yzDown (h : Drawing m n lit f) {x y z : ℕ}
    (a : Frame m n x y z) (b : Frame m n x (y + 1) z) (c : Frame m n x y (z + 1))
    (d : Frame m n x (y + 1) (z + 1)) (pa : AtSite f x y z) (pc : AtSite f x y (z + 1))
    (pd : AtSite f x (y + 1) (z + 1)) : AtSite f x (y + 1) z := by
  have ha := h.step (a := (x, y, z)) (b := (x, y + 1, z)) a b (.inr (.inl ⟨rfl, rfl, rfl⟩))
  have hd := h.step (a := (x, y + 1, z)) (b := (x, y + 1, z + 1)) b d (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have hn := h.diff (a := (x, y, z + 1)) (b := (x, y + 1, z)) c b (by simp)
  rw [pa] at ha
  rw [pd] at hd
  rw [pc] at hn
  clear * - ha hd hn
  simp only [AtSite, pt, Near, ne_eq, Prod.ext_iff] at *
  omega

private theorem wall (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ height n) (hz : z ≤ 6) :
    Frame m n x y z := ⟨by unfold width; omega, hy, hz, .inl hx⟩

set_option maxHeartbeats 800000 in
-- Each induction step checks two perpendicular squares and the remaining unit direction.
private theorem Drawing.zAxis (h : Drawing m n lit f) (o : Oriented f) (z : ℕ) (hz : z ≤ 6) :
    AtSite f 0 0 z ∧ AtSite f 1 0 z ∧ AtSite f 0 1 z := by
  have w (x y k : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hk : k ≤ 6) : Board m n (x, y, k) :=
    wall x y k hx (by unfold height; omega) hk
  suffices ∀ k < 6, AtSite f 0 0 k ∧ AtSite f 0 0 (k + 1) ∧ AtSite f 1 0 k ∧
      AtSite f 0 1 k by
    by_cases hl : z < 6
    · exact ⟨(this z hl).1, (this z hl).2.2⟩
    obtain rfl : z = 6 := by omega
    obtain ⟨ha, hb, hc, hd⟩ := this 5 (by decide)
    exact ⟨hb, h.xz (by apply wall <;> (try unfold height) <;> omega) (by apply wall <;> omega)
      (by apply wall <;> omega) (by apply wall <;> omega) ha hc hb,
      h.yz (by apply wall <;> omega) (by apply wall <;> (try unfold height) <;> omega)
        (by apply wall <;> omega) (by apply wall <;> (try unfold height) <;> omega) ha hd hb⟩
  intro k hk
  induction k with
  | zero => exact ⟨o.1, o.2.2.2, o.2.1, o.2.2.1⟩
  | succ k ih =>
    obtain ⟨pa, pb, pc, pd⟩ := ih (by omega)
    have a := w 0 0 k (by decide) (by decide) (by omega)
    have b := w 0 0 (k + 1) (by decide) (by decide) (by omega)
    have c := w 1 0 (k + 1) (by decide) (by decide) (by omega)
    have d := w 0 1 (k + 1) (by decide) (by decide) (by omega)
    have e := w 0 0 (k + 1 + 1) (by decide) (by decide) (by omega)
    have px := h.xz a (w 1 0 k (by decide) (by decide) (by omega)) b c pa pc pb
    have py := h.yz a (w 0 1 k (by decide) (by decide) (by omega)) b d pa pd pb
    refine ⟨pb, ?_, px, py⟩
    have hn := h.step b e (.inr (.inr ⟨rfl, rfl, rfl⟩))
    have hr := h.diff e a (by simp; omega)
    have hx := h.corner b e c (w 1 0 (k + 1 + 1) (by decide) (by decide) (by omega))
      (.inr (.inr ⟨rfl, rfl, rfl⟩)) (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl, rfl⟩))
      (by simp) (by simp)
    have hy := h.corner b e d (w 0 1 (k + 1 + 1) (by decide) (by decide) (by omega))
      (.inr (.inr ⟨rfl, rfl, rfl⟩)) (.inr (.inl ⟨rfl, rfl, rfl⟩)) (.inr (.inr ⟨rfl, rfl, rfl⟩))
      (by simp) (by simp)
    rw [pb] at hn hx hy
    rw [pa] at hr
    rw [px] at hx
    rw [py] at hy
    clear * - hn hr hx hy
    simp only [AtSite, Near, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, pt] at *
    omega

set_option maxHeartbeats 800000 in
-- Each induction step checks two perpendicular squares and the remaining unit direction.
private theorem Drawing.wallAt (h : Drawing m n lit f) (o : Oriented f) (x y z : ℕ)
    (hx : x ≤ 1) (hy : y ≤ height n) (hz : z ≤ 6) : AtSite f x y z := by
  have w (i j k : ℕ) (hi : i ≤ 1) (hj : j ≤ height n) (hk : k ≤ 6) : Board m n (i, j, k) :=
    wall i j k hi hj hk
  have axisY (j : ℕ) (hj : j ≤ height n) :
      AtSite f 0 j 0 ∧ AtSite f 1 j 0 ∧ AtSite f 0 j 1 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => exact ⟨o.1, o.2.1, o.2.2.2⟩
      | succ k =>
        have a := w 0 k 0 (by decide) (by omega) (by decide)
        have b := w 0 (k + 1) 0 (by decide) hj (by decide)
        have c := w 1 k 0 (by decide) (by omega) (by decide)
        have d := w 0 k 1 (by decide) (by omega) (by decide)
        have e := w 1 (k + 1) 0 (by decide) hj (by decide)
        have g := w 0 (k + 1) 1 (by decide) hj (by decide)
        obtain ⟨pa, pc, pd⟩ := ih k (by omega) (by omega)
        have pb : AtSite f 0 (k + 1) 0 := by
          cases k with
          | zero => exact o.2.2.1
          | succ k =>
            have pp := (ih k (by omega) (by omega)).1
            have hn := h.step a b (.inr (.inl ⟨rfl, rfl, rfl⟩))
            have hr := h.diff b (w 0 k 0 (by decide) (by omega) (by decide)) (by simp; omega)
            have hx' := h.corner a b c e (.inr (.inl ⟨rfl, rfl, rfl⟩)) (.inl ⟨rfl, rfl, rfl⟩)
              (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by simp) (by simp)
            have hz' := h.corner a b d g (.inr (.inl ⟨rfl, rfl, rfl⟩)) (.inr (.inr ⟨rfl, rfl, rfl⟩))
              (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by simp) (by simp)
            rw [pa] at hn hx' hz'
            rw [pp] at hr
            rw [pc] at hx'
            rw [pd] at hz'
            clear * - hn hr hx' hz'
            simp only [AtSite, Near, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_add, Prod.snd_add, pt] at *
            omega
        exact ⟨pb, h.xy a c b e pa pc pb, h.yz a b d g pa pb pd⟩
  have front (j k : ℕ) (hj : j ≤ height n) (hk : k ≤ 6) : AtSite f 0 j k := by
    induction j generalizing k with
    | zero => exact (h.zAxis o k hk).1
    | succ j ih =>
      induction k with
      | zero => exact (axisY _ hj).1
      | succ k ik =>
        exact h.yz (by apply wall <;> omega) (by apply wall <;> omega)
          (by apply wall <;> omega) (by apply wall <;> omega)
          (ih k (by omega) (by omega)) (ik (by omega)) (ih _ (by omega) hk)
  rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
  · exact front y z hy hz
  · induction y with
    | zero => exact (h.zAxis o z hz).2.1
    | succ y ih =>
      exact h.xy (by apply wall <;> omega) (by apply wall <;> omega)
        (by apply wall <;> omega) (by apply wall <;> omega)
        (front _ _ (by omega) hz) (ih (by omega)) (front _ _ hy hz)

set_option maxHeartbeats 800000 in
-- Each induction step checks two perpendicular squares and the remaining unit direction.
private theorem Drawing.plate (h : Drawing m n lit f) (o : Oriented f) (z : ℕ)
    (hz : z = 0 ∨ z = 5) (x y : ℕ) (hx : x ≤ width m) (hy : y ≤ height n) :
    AtSite f x y z ∧ AtSite f x y (z + 1) := by
  have p (i j k : ℕ) (hi : i ≤ width m) (hj : j ≤ height n) (hk : k = z ∨ k = z + 1) :
      Board m n (i, j, k) := by
    change Frame m n i j k
    exact ⟨hi, hj, by omega, by omega⟩
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx' : x ≤ 1
    · exact ⟨h.wallAt o _ _ _ hx' hy (by omega), h.wallAt o _ _ _ hx' hy (by omega)⟩
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
    have prev (j : ℕ) (hj : j ≤ height n) := ih (k + 1) (by omega) j (by omega) hj
    induction y with
    | zero =>
      have a := p (k + 1) 0 z (by omega) (by omega) (.inl rfl)
      have b := p (k + 2) 0 z hx (by omega) (.inl rfl)
      have c := p (k + 1) 1 z (by omega) (by unfold height; omega) (.inl rfl)
      have d := p (k + 1) 0 (z + 1) (by omega) (by omega) (.inr rfl)
      have e := p (k + 2) 1 z hx (by unfold height; omega) (.inl rfl)
      have g := p (k + 2) 0 (z + 1) hx (by omega) (.inr rfl)
      obtain ⟨pa, pd⟩ := prev 0 (by omega)
      have pc := (prev 1 (by unfold height; omega)).1
      have pb : AtSite f (k + 2) 0 z := by
        have pp := (ih k (by omega) 0 (by omega) (by omega)).1
        have hn := h.step a b (.inl ⟨rfl, rfl, rfl⟩)
        have hr := h.diff b (p k 0 z (by omega) (by omega) (.inl rfl)) (by simp)
        have hu := h.corner a b c e (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inl ⟨rfl, rfl, rfl⟩))
          (.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
        have hv := h.corner a b d g (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl, rfl⟩))
          (.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
        rw [pa] at hn hu hv
        rw [pp] at hr
        rw [pc] at hu
        rw [pd] at hv
        clear * - hn hr hu hv
        simp only [AtSite, Near, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, pt] at *
        omega
      exact ⟨pb, h.xz a b d g pa pb pd⟩
    | succ y iy =>
      have u := prev y (by omega)
      have v := prev (y + 1) hy
      have w := iy (by omega)
      constructor
      · exact h.xy (p _ _ z (by omega) (by omega) (.inl rfl)) (p _ _ z hx (by omega) (.inl rfl))
          (p _ _ z (by omega) hy (.inl rfl)) (p _ _ z hx hy (.inl rfl)) u.1 w.1 v.1
      · exact h.xy (p _ _ (z + 1) (by omega) (by omega) (.inr rfl))
          (p _ _ (z + 1) hx (by omega) (.inr rfl)) (p _ _ (z + 1) (by omega) hy (.inr rfl))
          (p _ _ (z + 1) hx hy (.inr rfl)) u.2 w.2 v.2

private theorem Drawing.rigid (h : Drawing m n lit f) (o : Oriented f) {x y z : ℕ}
    (w : Frame m n x y z) : AtSite f x y z := by
  obtain ⟨hx, hy, hz, hw⟩ := w
  have base (i j : ℕ) (hi : i ≤ width m) (hj : j ≤ height n) : Frame m n i j 1 :=
    ⟨hi, hj, by decide, by omega⟩
  have roof (i j : ℕ) (hi : i ≤ width m) (hj : j ≤ height n) : Frame m n i j 5 :=
    ⟨hi, hj, by decide, by omega⟩
  have low (i j : ℕ) (hi : i ≤ width m) (hj : j ≤ height n) (he : j % 2 = 0) :
      AtSite f i j 2 := by
    induction i with
    | zero => exact h.wallAt o _ _ _ (by decide) hj (by decide)
    | succ i ih =>
      exact h.xz (base i j (by omega) hj) (base _ j hi hj) ⟨by omega, hj, by decide, by omega⟩
        ⟨hi, hj, by decide, by omega⟩ (h.plate o 0 (.inl rfl) i j (by omega) hj).2
        (h.plate o 0 (.inl rfl) _ j hi hj).2 (ih (by omega))
  have high (i j : ℕ) (hi : i ≤ width m) (hj : j ≤ height n)
      (he : j = 0 ∨ j % 2 = 1 ∨ j = 2 ∨ j = height n) : AtSite f i j 4 := by
    induction i with
    | zero => exact h.wallAt o _ _ _ (by decide) hj (by decide)
    | succ i ih =>
      exact h.xzDown ⟨by omega, hj, by decide, by omega⟩ ⟨hi, hj, by decide, by omega⟩
        (roof i j (by omega) hj) (roof _ j hi hj) (ih (by omega))
        (h.plate o 5 (.inr rfl) i j (by omega) hj).1 (h.plate o 5 (.inr rfl) _ j hi hj).1
  have upper (i j : ℕ) (hi : i ≤ width m) (hj : j ≤ height n) (he : i % 4 ≠ 3) :
      AtSite f i j 4 := by
    induction j with
    | zero => exact high i 0 hi (by omega) (.inl rfl)
    | succ j ih =>
      exact h.yzDown ⟨hi, by omega, by decide, by omega⟩ ⟨hi, hj, by decide, by omega⟩
        (roof i j hi (by omega)) (roof i _ hi hj) (ih (by omega))
        (h.plate o 5 (.inr rfl) i j hi (by omega)).1 (h.plate o 5 (.inr rfl) i _ hi hj).1
  have middle (i : ℕ) (hi : i ≤ width m) : AtSite f i 0 3 := by
    induction i with
    | zero => exact h.wallAt o _ _ _ (by decide) (by omega) (by decide)
    | succ i ih =>
      exact h.xzDown ⟨by omega, by omega, by decide, by omega⟩ ⟨hi, by omega, by decide, by omega⟩
        ⟨by omega, by omega, by decide, by omega⟩ ⟨hi, by omega, by decide, by omega⟩
        (ih (by omega)) (high i 0 (by omega) (by omega) (.inl rfl))
        (high _ 0 hi (by omega) (.inl rfl))
  by_cases hx' : x ≤ 1
  · exact h.wallAt o _ _ _ hx' hy hz
  rcases show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h.plate o 0 (.inl rfl) x y hx hy).1
  · exact (h.plate o 0 (.inl rfl) x y hx hy).2
  · exact low x y hx hy (by omega)
  · by_cases h0 : y = 0
    · subst y; exact middle x hx
    have he : x % 4 ≠ 3 := by omega
    clear hw h0
    induction y with
    | zero => exact middle x hx
    | succ y ih =>
      exact h.yzDown ⟨hx, by omega, by decide, by omega⟩ ⟨hx, hy, by decide, by omega⟩
        ⟨hx, by omega, by decide, by omega⟩ ⟨hx, hy, by decide, by omega⟩
        (ih (by omega)) (upper _ y hx (by omega) he) (upper _ _ hx hy he)
  · by_cases he : x % 4 ≠ 3
    · exact upper x y hx hy he
    · exact high x y hx hy (by omega)
  · exact (h.plate o 5 (.inr rfl) x y hx hy).1
  · exact (h.plate o 5 (.inr rfl) x y hx hy).2

/-! ### Reading the assignment -/

private theorem six {p : P} {x y z : ℕ} (h : Near p (pt x y z))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    p = pt (x + 1) y z ∨ p = pt (x - 1) y z ∨ p = pt x (y + 1) z ∨ p = pt x (y - 1) z ∨
    p = pt x y (z + 1) ∨ p = pt x y (z - 1) := by
  have hh : Near (p - pt x y z) (pt 0 0 0) := by simpa [Near, pt] using h
  rcases directions hh.symm with e | e | e | e | e | e
  · left; simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega
  · right; left; simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega
  · right; right; left; simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega
  · right; right; right; left
    simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega
  · right; right; right; right; left
    simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega
  · right; right; right; right; right
    simp only [pt, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e ⊢; omega

private theorem Drawing.avoids (h : Drawing m n lit f) (o : Oriented f) {v : V}
    (hv : Valid m n v) (ht : 6 < v.2.2) (x y z : ℕ) (hp : Frame m n x y z) :
    f v ≠ pt x y z := by
  rw [← h.rigid o hp]
  intro e
  have he := congrArg (fun p : V => p.2.2) (h.inj hv (b := (x, y, z)) (.inl hp) e)
  change v.2.2 = z at he
  exact (Nat.not_lt_of_ge hp.2.2.1) (he ▸ ht : 6 < z)

set_option maxHeartbeats 900000 in
-- Checking the occupied neighbours requires the frame bounds in each direction.
private theorem Drawing.rail (h : Drawing m n lit f) (o : Oriented f) (i : ℕ) (hi : i < n) :
    ∃ t ≤ 1, ∀ x, 2 ≤ x → x ≤ width m → f (x, i, 7) = pt x (axis i + 1 - 2 * t) 2 := by
  have valid (x : ℕ) (hl : 2 ≤ x) (hx : x ≤ width m) : Valid m n (x, i, 7) :=
    .inr (.inl ⟨rfl, hl, hx, hi⟩)
  have peg (x : ℕ) (hx : x ≤ width m) : Frame m n x (axis i) 2 := by
    unfold Frame axis height; omega
  have near (x : ℕ) (hl : 2 ≤ x) (hx : x ≤ width m) : Near (f (x, i, 7)) (pt x (axis i) 2) := by
    rw [← h.rigid o (peg x hx)]
    exact h.edge (valid x hl hx) (b := (x, axis i, 2)) (.inl (peg x hx))
      (.inr (.inl ⟨rfl, .inl rfl⟩))
  have first : ∃ t ≤ 1, f (2, i, 7) = pt 2 (axis i + 1 - 2 * t) 2 := by
    have hn := near 2 le_rfl (by unfold width; omega)
    have av := h.avoids o (valid 2 le_rfl (by unfold width; omega)) (by dsimp; decide)
    have h₁ := av 1 (axis i) 2 (peg _ (by unfold width; omega))
    have h₂ := av 3 (axis i) 2 (peg _ (by unfold width; omega))
    have h₃ := av 2 (axis i) 1 (by unfold Frame axis width height; omega)
    have h₄ := av 2 (axis i) 3 (by unfold Frame axis width height; omega)
    rcases six hn (by decide) (by unfold axis; omega) (by decide) with e | e | e | e | e | e
    · exact (h₂ e).elim
    · exact (h₁ e).elim
    · exact ⟨0, by decide, e⟩
    · exact ⟨1, le_rfl, by rw [show axis i + 1 - 2 * 1 = axis i - 1 by omega]; exact e⟩
    · exact (h₄ e).elim
    · exact (h₃ e).elim
  obtain ⟨t, ht, hf⟩ := first
  refine ⟨t, ht, ?_⟩
  intro x hl hx
  induction x, hl using Nat.le_induction with
  | base => exact hf
  | succ x hl ih =>
    have hu := near (x + 1) (by omega) hx
    have hv := h.edge (valid x hl (by omega)) (valid (x + 1) (by omega) hx)
      (.inr (.inl ⟨rfl, .inr rfl⟩))
    rw [ih (by omega)] at hv
    have hw := h.avoids o (valid (x + 1) (by omega) hx) (by dsimp; decide) x (axis i) 2
      (peg x (by omega))
    clear * - hu hv hw ht
    simp only [Near, pt, axis, ne_eq, Prod.ext_iff] at *
    rcases show t = 0 ∨ t = 1 by omega with rfl | rfl <;> omega

set_option maxHeartbeats 900000 in
-- Checking the occupied neighbours requires the frame bounds in each direction.
private theorem Drawing.dropLeaf (h : Drawing m n lit f) (o : Oriented f) (hn : 0 < n)
    (j : ℕ) (hj : j < m) : ∃ k < 2 * n, f (j, k, 8) = pt (col j) (row k) 3 := by
  have valid (k : ℕ) (hk : k < 2 * n) : Valid m n (j, k, 8) := .inr (.inr ⟨.inl rfl, hj, hk⟩)
  by_contra! bad
  have up (k : ℕ) (hk : k < 2 * n) : f (j, k, 8) = pt (col j) (row k + 1) 4 := by
    induction k using Nat.strong_induction_on
    case ind k ih =>
      have hleft : f (j, k, 8) ≠ pt (col j) (row k - 1) 4 := by
        cases k with
        | zero =>
          exact h.avoids o (valid _ hk) (by dsimp; decide) (col j) 2 4
            (by unfold Frame width height col; omega)
        | succ k =>
          rw [show row (k + 1) - 1 = row k + 1 by unfold row; omega, ← ih k (by omega) (by omega)]
          exact fun he => (show (j, k + 1, 8) ≠ (j, k, 8) by simp)
            (h.inj (valid _ hk) (valid _ (by omega)) he)
      have peg : Frame m n (col j) (row k) 4 := by unfold Frame col row width height; omega
      have he := h.edge (valid _ hk) (b := (col j, row k, 4)) (.inl peg)
        (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      rw [h.rigid o peg] at he
      have av := h.avoids o (valid _ hk) (by dsimp; decide)
      have h₁ := av (col j - 1) (row k) 4 (by unfold Frame col row width height; omega)
      have h₂ := av (col j + 1) (row k) 4 (by unfold Frame col row width height; omega)
      have h₃ := av (col j) (row k) 5 (by unfold Frame col row width height; omega)
      rcases six he (by unfold col; omega) (by unfold row; omega) (by decide) with
        e | e | e | e | e | e
      · exact (h₂ e).elim
      · exact (h₁ e).elim
      · exact e
      · exact (hleft e).elim
      · exact (h₃ e).elim
      · exact (bad k hk e).elim
  have endpt := h.avoids o (valid (2 * n - 1) (by omega)) (by dsimp; decide) (col j) (height n) 4
    (by unfold Frame col width height; omega)
  apply endpt
  rw [up _ (by omega), show row (2 * n - 1) + 1 = height n by unfold row height; omega]

set_option maxHeartbeats 900000 in
-- Checking the occupied neighbours requires the frame bounds in each direction.
private theorem Drawing.openSlot (h : Drawing m n lit f) (o : Oriented f) {j k : ℕ}
    (hj : j < m) (hk : k < 2 * n) (e : f (j, k, 8) = pt (col j) (row k) 3) :
    lit j k = true ∧ f (j, k, 9) = pt (col j + 1) (row k) 2 := by
  have valid : Valid m n (j, k, 9) := .inr (.inr ⟨.inr rfl, hj, hk⟩)
  have side : Frame m n (col j + 1) (row k) 3 := by unfold Frame col row height width; omega
  have hu := h.edge valid (b := (col j + 1, row k, 3)) (.inl side)
    (.inr (.inr (.inr ⟨rfl, .inl rfl⟩)))
  rw [h.rigid o side] at hu
  have hn : f (j, k, 9) ≠ pt (col j) (row k) 3 := by
    rw [← e]
    exact fun eq => (show (j, k, 9) ≠ (j, k, 8) by simp) (h.inj valid
      (b := (j, k, 8)) (.inr (.inr ⟨.inl rfl, hj, hk⟩)) eq)
  have av := h.avoids o valid (by dsimp; decide)
  have h₁ := av (col j + 2) (row k) 3 (by unfold Frame col row height width; omega)
  have h₂ := av (col j + 1) (row k + 1) 3 (by unfold Frame col row height width; omega)
  have h₃ := av (col j + 1) (row k - 1) 3 (by unfold Frame col row height width; omega)
  have h₄ := av (col j + 1) (row k) 4 (by unfold Frame col row height width; omega)
  have hp : f (j, k, 9) = pt (col j + 1) (row k) 2 := by
    rcases six hu (by omega) (by unfold row; omega) (by decide) with e | e | e | e | e | e
    · exact (h₁ e).elim
    · exact (hn e).elim
    · exact (h₂ e).elim
    · exact (h₃ e).elim
    · exact (h₄ e).elim
    · exact e
  refine ⟨?_, hp⟩
  by_contra! hfalse
  have peg : Frame m n (col j) (row k) 4 := by unfold Frame col row height width; omega
  have he := h.edge valid (b := (col j, row k, 4)) (.inl peg)
    (.inr (.inr (.inr ⟨rfl, .inr ⟨by simpa using hfalse, rfl⟩⟩)))
  rw [hp, h.rigid o peg] at he
  simp [Near] at he

private theorem solves_of_draw (hn : 0 < n) (hh : ∃ f, Drawing m n lit f) : Solves m n lit := by
  classical
  obtain ⟨f, h⟩ := hh
  obtain ⟨g, hg, o⟩ := h.orient
  choose! t ht using hg.rail o
  refine ⟨fun i => if i < n then t i else 0, fun i => by
    dsimp only
    split
    · exact (ht i ‹_›).1
    · decide, ?_⟩
  intro j hj
  obtain ⟨k, hk, e⟩ := hg.dropLeaf o hn j hj
  obtain ⟨hl, hb⟩ := hg.openSlot o hj hk e
  refine ⟨k, hk, hl, ?_⟩
  have hi : k / 2 < n := by omega
  simp only [ite_eq_left hi]
  by_contra hne
  have hx : col j + 1 ≤ width m := by unfold col width; omega
  have he := (ht (k/2) hi).2 (col j + 1) (by unfold col; omega) hx
  have ht' := (ht (k/2) hi).1
  rw [show axis (k/2) + 1 - 2 * t (k/2) = row k by unfold axis row; omega] at he
  have eq := hg.inj (a := (j, k, 9)) (b := (col j + 1, k/2, 7)) (.inr (.inr ⟨.inr rfl, hj, hk⟩))
    (.inr (.inl ⟨rfl, by dsimp [col]; omega, hx, hi⟩)) (hb.trans he.symm)
  simp at eq

/-! ### Serializing the graph -/

private def verts (m n : ℕ) : List V :=
  ((List.range (width m + 1)) ×ˢ ((List.range (height n + 1)) ×ˢ (List.range 10))).filter
    (fun v => decide (Valid m n v))

private theorem mem_verts {v : V} : v ∈ verts m n ↔ Valid m n v := by
  obtain ⟨x, y, z⟩ := v
  simp only [verts, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => by
    simp only [Valid, Frame, width, height] at *
    omega

private theorem verts_nodup (m n : ℕ) : (verts m n).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_range.product (List.nodup_range.product List.nodup_range)

private abbrev lookup (l : List V) (i : ℕ) := l.getD i (0, 0, 0)

private def emit (vs : List V) (lit : ℕ → ℕ → Bool) : UnitLengthTreeGridEmbeddingInstance :=
  (vs.length, ((List.range vs.length) ×ˢ (List.range vs.length)).filter fun e =>
    decide (e.1 < e.2 ∧ (Link lit (lookup vs e.1) (lookup vs e.2) ∨
      Link lit (lookup vs e.2) (lookup vs e.1))))

private theorem mem_edges {vs : List V} {i j : ℕ} : (i, j) ∈ (emit vs lit).2 ↔
    (i < vs.length ∧ j < vs.length) ∧ i < j ∧
      (Link lit (lookup vs i) (lookup vs j) ∨ Link lit (lookup vs j) (lookup vs i)) := by
  simp only [emit, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]

private theorem simple (vs : List V) : PartialGridRecognition.WellFormed (emit vs lit) := by
  refine ⟨List.Nodup.filter _ (List.nodup_range.product List.nodup_range), ?_⟩
  rintro ⟨i, j⟩ he
  obtain ⟨⟨hi, hj⟩, hlt, _⟩ := mem_edges.mp he
  exact ⟨hi, hj, hlt.ne, fun h => (not_lt_of_ge hlt.le) (mem_edges.mp h).2.1⟩

private def siteOf (p : P) : Site 3 := ![p.1, p.2.1, p.2.2]
private def coords (s : Site 3) : P := (s 0, s 1, s 2)

private theorem near_iff (s t : Site 3) :
    Near (coords s) (coords t) ↔ (hypercubicLattice 3).Adj s t := by
  rw [hypercubicLattice_adj, Fin.sum_univ_three]
  rfl

private theorem emit_iff : PartialThreeDimensionalGridFeasible (emit (verts m n) lit) ↔
    ∃ f, Drawing m n lit f := by
  let vs := verts m n
  constructor
  · rintro ⟨g⟩
    let index (a : V) (ha : Valid m n a) : Fin vs.length :=
      ⟨vs.idxOf a, List.idxOf_lt_length_of_mem (mem_verts.mpr ha)⟩
    have atIndex (a : V) (ha : Valid m n a) : lookup vs (index a ha) = a := by
      rw [lookup, List.getD_eq_getElem _ _ (index a ha).isLt]
      exact List.getElem_idxOf (index a ha).isLt
    refine ⟨fun a => if h : Valid m n a then coords (g (index a h)) else 0, ?_, ?_⟩
    · intro a b ha hb e
      rw [dite_eq_left ha, dite_eq_left hb] at e
      have hi : index a ha = index b hb := by
        apply g.injective
        simp only [coords, Prod.mk.injEq] at e
        funext i
        fin_cases i
        · exact e.1
        · exact e.2.1
        · exact e.2.2
      exact (atIndex a ha).symm.trans ((congrArg (fun i : Fin vs.length => lookup vs i) hi).trans
        (atIndex b hb))
    · intro a b ha hb he
      rw [dite_eq_left ha, dite_eq_left hb, near_iff]
      apply g.toHom.map_rel
      have hn : index a ha ≠ index b hb := by
        intro e
        have eq := (atIndex a ha).symm.trans
          ((congrArg (fun i : Fin vs.length => lookup vs i) e).trans (atIndex b hb))
        subst b
        simp only [Link, Step, Prod.ext_iff] at he
        omega
      refine ⟨hn, ?_⟩
      rcases lt_or_gt_of_ne (show (index a ha).val ≠ (index b hb).val from
        fun e => hn (Fin.ext e)) with hlt | hlt
      · exact .inl (mem_edges.mpr ⟨⟨(index a ha).isLt, (index b hb).isLt⟩, hlt,
          .inl (by rwa [atIndex, atIndex])⟩)
      · exact .inr (mem_edges.mpr ⟨⟨(index b hb).isLt, (index a ha).isLt⟩, hlt,
          .inr (by rwa [atIndex, atIndex])⟩)
  · rintro ⟨f, h⟩
    have valid (i : Fin vs.length) : Valid m n (lookup vs i) := by
      rw [lookup, List.getD_eq_getElem _ _ i.isLt]
      exact mem_verts.mp (List.getElem_mem i.isLt)
    refine ⟨⟨⟨fun i => siteOf (f (lookup vs i)), ?_⟩, ?_⟩⟩
    · intro i j e
      apply (near_iff _ _).mp
      change Near (f (lookup vs i)) (f (lookup vs j))
      rcases e.2 with he | he
      · exact (mem_edges.mp he).2.2.elim (h.edge (valid i) (valid j))
          (fun r => (h.edge (valid j) (valid i) r).symm)
      · exact (mem_edges.mp he).2.2.elim (fun r => (h.edge (valid j) (valid i) r).symm)
          (h.edge (valid i) (valid j))
    · intro i j e
      have eq := h.inj (valid i) (valid j) (congrArg coords e)
      rw [lookup, lookup, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at eq
      exact Fin.ext ((verts_nodup m n).getElem_inj_iff.mp eq)

/-! ### Using just the variables occurring in the formula -/

private def names (cs : CNF) := cs.flatten.map Prod.fst
private def tracks (cs : CNF) := (names cs).length + 1
private def slot (cs : CNF) (l : ℕ × Bool) := 2 * (names cs).idxOf l.1 + (if l.2 then 1 else 0)
private def present (cs : CNF) (j k : ℕ) : Bool :=
  (cs.getD j []).any fun l => decide (slot cs l = k)

private def checkForm (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private theorem checkForm_iff (i : MonotoneThreeSatInstance) :
    checkForm i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [checkForm, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private theorem sat_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ Solves i.2.length (tracks i.2) (present i.2) := by
  constructor
  · obtain ⟨n, cs⟩ := i
    rintro ⟨as, _, hs⟩
    let t := fun r => if as.getD ((names cs).getD r 0) false then 1 else 0
    refine ⟨t, fun r => by simp only [t]; split <;> decide, ?_⟩
    intro j hj
    change j < cs.length at hj
    obtain ⟨⟨v, b⟩, hl, hv⟩ := hs cs[j] (List.getElem_mem hj)
    have hmem : v ∈ names cs := List.mem_map.mpr ⟨(v, b), List.mem_flatten.mpr
      ⟨cs[j], List.getElem_mem hj, hl⟩, rfl⟩
    have hlt := List.idxOf_lt_length_of_mem hmem
    change as.getD v false = b at hv
    refine ⟨slot cs (v, b), ?_, ?_, ?_⟩
    · change slot cs (v, b) < 2 * tracks cs
      simp only [slot, tracks]; split <;> omega
    · change present cs j (slot cs (v, b)) = true
      rw [present, List.getD_eq_getElem _ _ hj, List.any_eq_true]
      exact ⟨(v, b), hl, by simp⟩
    · have he : slot cs (v, b) / 2 = (names cs).idxOf v := by
        simp only [slot]; split <;> omega
      rw [he]
      simp only [t, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf, hv, slot]
      split <;> omega
  · rintro ⟨t, ht, hs⟩
    let as := List.ofFn fun v : Fin i.1 => decide (t ((names i.2).idxOf v.val) = 1)
    refine ⟨as, List.length_ofFn, ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨k, _, he, hk⟩ := hs j hj
    rw [present, List.getD_eq_getElem _ _ hj, List.any_eq_true] at he
    obtain ⟨⟨v, b⟩, hl, hvk⟩ := he
    obtain rfl : slot i.2 (v, b) = k := of_decide_eq_true hvk
    have hv : v < i.1 := (hw _ hc).2.1 _ hl
    have hav : v < as.length := by simpa [as] using hv
    refine ⟨(v, b), hl, ?_⟩
    change as.getD v false = b
    rw [List.getD_eq_getElem _ _ hav]
    simp only [as, List.getElem_ofFn]
    have hslot : slot i.2 (v, b) / 2 = (names i.2).idxOf v := by
      simp only [slot]; split <;> omega
    rw [hslot] at hk
    cases b <;> simp [slot] at hk ⊢ <;> omega

private def reject : UnitLengthTreeGridEmbeddingInstance := (0, [(0, 0)])

private def reduce (i : MonotoneThreeSatInstance) : UnitLengthTreeGridEmbeddingInstance :=
  if checkForm i then emit (verts i.2.length (tracks i.2)) (present i.2) else reject

/-! ### Polynomial time on the bitstring encoding -/

open FrameLoop StreamScan
open scoped Polynomial

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawHead : PolyRaw (fun p : List β × β => p.1.headD p.2) := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame (polyFirstFrame.comp polyFirstFrame),
    ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  | cons b bs =>
    have hn : delimit (bitEncode b) ≠ [] := by
      intro e
      simpa [length_delimit] using congrArg List.length e
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, hn]

private theorem rawGet {l : α → List β} {k : α → ℕ} (d : β) (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw (fun a => (l a).getD (k a) d) := by
  refine ((((hl.pair hk).comp PolyRaw.dropTakeOne).pair (.const d)).comp rawHead).congr ?_
  intro a
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw (fun a => (l a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite PolyRaw.snd.singleton .nil)).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h, ih]

private theorem rawProduct {l : α → List β} {r : α → List γ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun a => (l a) ×ˢ (r a)) := by
  exact PolyRaw.listFlatMap (f := fun a b => (r a).map (fun c => (b, c))) hl
    (PolyRaw.listMap (f := fun ab c => (ab.2, c)) (PolyRaw.fst.comp hr)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have hf := PolyRaw.foldl (PolyRaw.boolOp Bool.and (PolyRaw.fst (α := Bool) (β := Bool))
    PolyRaw.snd) (1 : ℕ[X]) (by intro c l; simp [PolyRaw.encode_bool])
  have he (l : List Bool) (b : Bool) : l.foldl (· && ·) b = (b && l.all id) := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  exact (((PolyRaw.const true).pair (PolyRaw.listMap (f := p) hl hp)).comp hf).congr
    fun a => by simp [he, List.all_map]

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun x _ => !x) hp hp

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) := by
  refine (rawNot (rawAll (p := fun a b => !p a b) hl (rawNot hp))).congr ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

private theorem rawEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => decide (a x = b x) := (ha.pair hb).comp PolyRaw.natEq

private theorem rawLt {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => decide (a x < b x) := (ha.pair hb).comp PolyRaw.natLt

private theorem rawLe {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => decide (a x ≤ b x) :=
  (rawNot (rawLt hb ha)).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem rawMod {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => a x % b x := (ha.pair hb).comp BinaryNatArith.natMod_raw

private theorem rawIndex : PolyRaw (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have he : PolyRaw (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => p.2.1 == p.1.2) :=
    (rawEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd)).congr
      fun p => Bool.eq_iff_iff.mpr (by simp)
  have hl := rawFilter (p := fun p q => q.1 == p.2) (PolyRaw.fst.comp PolyRaw.zipIdx) he
  have hi := PolyRaw.listMap (f := fun _ q => q.2) hl (PolyRaw.snd.comp PolyRaw.snd)
  refine ((hi.pair (PolyRaw.fst.comp PolyRaw.length)).comp rawHead).congr ?_
  rintro ⟨l, v⟩
  simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
    List.findIdx?_eq_fst_find?_zipIdx]

private theorem rawFst {p : α → β × γ} (hp : PolyRaw p) : PolyRaw fun a => (p a).1 :=
  hp.comp PolyRaw.fst

private theorem rawSnd {p : α → β × γ} (hp : PolyRaw p) : PolyRaw fun a => (p a).2 :=
  hp.comp PolyRaw.snd

private theorem rawTripleEq {p q : α → V} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => decide (p a = q a) := by
  refine (PolyRaw.boolOp Bool.and (rawEq (rawFst hp) (rawFst hq)) (PolyRaw.boolOp Bool.and
    (rawEq (rawFst (rawSnd hp)) (rawFst (rawSnd hq)))
    (rawEq (rawSnd (rawSnd hp)) (rawSnd (rawSnd hq))))).congr ?_
  intro a
  exact Bool.eq_iff_iff.mpr (by simp [Prod.ext_iff])

private theorem rawNames : PolyRaw names :=
  PolyRaw.listMap (f := fun (_ : CNF) (l : ℕ × Bool) => l.1) PolyRaw.flatten
    (PolyRaw.snd.comp PolyRaw.fst)

private theorem rawPresent : PolyRaw fun p : CNF × ℕ × ℕ => present p.1 p.2.1 p.2.2 := by
  unfold present
  apply rawAny (rawGet [] PolyRaw.fst (rawFst PolyRaw.snd))
  apply rawEq _ (rawSnd (rawSnd PolyRaw.fst))
  exact (PolyRaw.natMul (PolyRaw.const 2) (((PolyRaw.fst.comp (PolyRaw.fst.comp rawNames)).pair
    (rawFst PolyRaw.snd)).comp rawIndex)).natAdd
      ((rawSnd PolyRaw.snd).ite (.const 1) (.const 0))

private theorem rawCheck : PolyRaw checkForm := by
  unfold checkForm
  apply rawAll PolyRaw.snd
  apply PolyRaw.boolOp Bool.and
  · apply PolyRaw.boolOp Bool.and (rawEq (PolyRaw.snd.comp PolyRaw.length) (.const 3))
    apply rawAll PolyRaw.snd
    exact rawLt (rawFst PolyRaw.snd) (rawFst (rawFst PolyRaw.fst))
  · apply PolyRaw.boolOp Bool.or
    · apply rawAll PolyRaw.snd
      exact rawSnd PolyRaw.snd
    · apply rawAll PolyRaw.snd
      exact rawNot (rawSnd PolyRaw.snd)

end

set_option maxHeartbeats 1000000 in
-- The polynomial-time derivation follows all branches of the coordinate test.
private theorem polyValid : PolyRaw (fun p : (ℕ × ℕ) × V =>
    decide (Valid p.1.1 p.1.2 p.2)) := by
  simp only [Valid, Frame, width, height, Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  repeat' first
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply PolyRaw.boolOp Bool.and
    | apply PolyRaw.boolOp Bool.or
    | apply rawNot
    | apply rawEq
    | apply rawLt
    | apply rawLe
    | apply PolyRaw.natAdd
    | apply PolyRaw.natMul
    | apply rawMod
    | apply rawFst
    | apply rawSnd

set_option maxHeartbeats 1000000 in
-- The polynomial-time derivation follows all branches of the coordinate test.
private theorem polyLink : PolyRaw (fun p : CNF × V × V =>
    decide (Link (present p.1) p.2.1 p.2.2)) := by
  have h : PolyRaw (fun p : CNF × V × V =>
      decide (present p.1 p.2.1.1 p.2.1.2.1 = false)) := by
    refine (rawNot ((PolyRaw.fst.pair ((rawFst (rawFst PolyRaw.snd)).pair
      (rawFst (rawSnd (rawFst PolyRaw.snd))))).comp rawPresent)).congr ?_
    intro p; simp
  have ha : PolyRaw (fun p : CNF × V × V => p.2.1) := rawFst PolyRaw.snd
  have hb : PolyRaw (fun p : CNF × V × V => p.2.2) := rawSnd PolyRaw.snd
  have x := rawFst ha
  have y := rawFst (rawSnd ha)
  have z := rawSnd (rawSnd ha)
  have u := rawFst hb
  have v := rawFst (rawSnd hb)
  have w := rawSnd (rawSnd hb)
  have colX := ((PolyRaw.const 4).natMul x).natAdd (.const 3)
  have rowY := ((PolyRaw.const 2).natMul y).natAdd (.const 3)
  have axisY := ((PolyRaw.const 4).natMul y).natAdd (.const 4)
  have peg := rawTripleEq hb (colX.pair (rowY.pair (.const 4)))
  simp only [Link, Step, Bool.decide_and, Bool.decide_or]
  refine PolyRaw.boolOp Bool.or ?_ (PolyRaw.boolOp Bool.or ?_ (PolyRaw.boolOp Bool.or ?_ ?_))
  · refine PolyRaw.boolOp Bool.and (rawLe z (.const 6))
      (PolyRaw.boolOp Bool.and (rawLe w (.const 6)) ?_)
    refine PolyRaw.boolOp Bool.or ?_ (PolyRaw.boolOp Bool.or ?_ ?_)
    · exact PolyRaw.boolOp Bool.and (rawEq u (x.natAdd (.const 1)))
        (PolyRaw.boolOp Bool.and (rawEq v y) (rawEq w z))
    · exact PolyRaw.boolOp Bool.and (rawEq u x)
        (PolyRaw.boolOp Bool.and (rawEq v (y.natAdd (.const 1))) (rawEq w z))
    · exact PolyRaw.boolOp Bool.and (rawEq u x)
        (PolyRaw.boolOp Bool.and (rawEq v y) (rawEq w (z.natAdd (.const 1))))
  · exact PolyRaw.boolOp Bool.and (rawEq z (.const 7)) (PolyRaw.boolOp Bool.or
      (rawTripleEq hb (x.pair (axisY.pair (.const 2))))
      (rawTripleEq hb ((x.natAdd (.const 1)).pair (y.pair (.const 7)))))
  · exact PolyRaw.boolOp Bool.and (rawEq z (.const 8)) peg
  · exact PolyRaw.boolOp Bool.and (rawEq z (.const 9)) (PolyRaw.boolOp Bool.or
      (rawTripleEq hb ((colX.natAdd (.const 1)).pair (rowY.pair (.const 3))))
      (PolyRaw.boolOp Bool.and h peg))

private theorem polyRange (c : ℕ) {α : Type} [BitstringEncoding α] :
    PolyRaw (fun l : List α => List.range (4 * l.length + c)) := by
  apply PolyRaw.range (((PolyRaw.const 4).natMul PolyRaw.length).natAdd (.const c))
    (4 * Polynomial.X + Polynomial.C c)
  intro l
  have := PolyRaw.length_le_encode_list l
  simp
  omega

private theorem polyVerts : PolyRaw fun cs : CNF => verts cs.length (tracks cs) := by
  have hv : PolyRaw (fun cs : CNF => List.range (height (tracks cs) + 1)) :=
    rawNames.comp (polyRange 7)
  have hw : PolyRaw (fun cs : CNF => List.range (width cs.length + 1)) := polyRange 5
  unfold verts
  apply rawFilter (rawProduct hw (rawProduct hv (PolyRaw.const (List.range 10))))
  have ht : PolyRaw tracks := (rawNames.comp PolyRaw.length).comp PolyRaw.succ
  exact ((PolyRaw.fst.comp (PolyRaw.length.pair ht)).pair PolyRaw.snd).comp polyValid

private theorem polyEmit : PolyRaw fun p : CNF × List V => emit p.2 (present p.1) := by
  let A := (CNF × List V) × (ℕ × ℕ)
  have hi : PolyRaw fun q : A => q.2.1 := rawFst PolyRaw.snd
  have hj : PolyRaw fun q : A => q.2.2 := rawSnd PolyRaw.snd
  have hl : PolyRaw fun q : A => q.1.2 := rawSnd PolyRaw.fst
  have hc : PolyRaw fun q : A => q.1.1 := rawFst PolyRaw.fst
  have ha := rawGet (0, 0, 0) hl hi
  have hb := rawGet (0, 0, 0) hl hj
  have hr : PolyRaw fun p : CNF × List V => List.range p.2.length :=
    PolyRaw.snd.comp PolyRaw.rangeLength
  unfold emit
  apply PolyRaw.pair (PolyRaw.snd.comp PolyRaw.length)
  apply rawFilter (rawProduct hr hr)
  simp only [Bool.decide_and, Bool.decide_or]
  exact PolyRaw.boolOp Bool.and (rawLt hi hj) (PolyRaw.boolOp Bool.or
    ((hc.pair (ha.pair hb)).comp polyLink) ((hc.pair (hb.pair ha)).comp polyLink))

private theorem polyReduce : PolyRaw reduce :=
  rawCheck.ite (PolyRaw.snd.comp ((PolyRaw.id.pair polyVerts).comp polyEmit)) (.const reject)

private theorem correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (PartialGridRecognition.WellFormed (reduce i) ∧
        PartialThreeDimensionalGridFeasible (reduce i)) := by
  unfold reduce
  split
  · rename_i h
    have hw := (checkForm_iff i).mp h
    rw [and_iff_right hw, and_iff_right (simple _), sat_iff hw, emit_iff]
    exact ⟨draw_of_solves, solves_of_draw (Nat.succ_pos _)⟩
  · rename_i h
    have hw := mt (checkForm_iff i).mpr h
    simp [hw, reject, PartialGridRecognition.WellFormed]

/-- **SAT reduces to PARTIAL 3D GRID GRAPH RECOGNITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: de Sá, da Fonseca, Machado and de Figueiredo (2011). -/
public theorem satDec_polyManyOneRed_partialThreeDimensionalGridRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partialThreeDimensionalGridRecognitionDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim reject reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
        polyReduce reject).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, partialThreeDimensionalGridRecognitionDec, hx, bitDecode_bitEncode,
      reject, PartialGridRecognition.WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, partialThreeDimensionalGridRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct i)

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
