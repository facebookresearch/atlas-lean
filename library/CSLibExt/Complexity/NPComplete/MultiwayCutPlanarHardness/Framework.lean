/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Wheels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Drawing the rectangular framework and its satellites -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

/-- The spokes, rim cycles, and sixteen internal links, using local point numbers. -/
def innerBars : List Edge :=
  ((List.range 8).flatMap fun v => (cyclePairs v).flatMap fun (s, t) => [(v, s), (s, t)]) ++
    (List.range 16).map ports

/-- The framework before inserting satellites and the centers of negative links. -/
def Board.frame (b : Board) : List Edge :=
  (List.range (b.m + 1)).flatMap fun i => (List.range (2 * b.n + 2)).flatMap fun c =>
    let p := b.point i c
    innerBars.map (fun e => (p e.1, p e.2)) ++
    (if i < b.m then [b.link i c 16] else []) ++
    (if c < 2 * b.n + 1 then [b.link i c 17, b.link i c 18] else [])

private abbrev Pt := ℤ × ℤ
private abbrev Bar := Pt × Pt

-- The rims follow the angular order of the ports of the three four-point gates.
private def hub : List Pt :=
  [(0, 6000), (-6000, 0), (0, -6000), (6000, 0), (0, 0), (-2000, 2000),
    (-2000, -2000), (2000, 2000)]

private def offsets : List (List Pt) :=
  [[(-71, -71), (-45, -89), (0, -100), (45, -89), (71, -71), (16, 99)],
   [(-99, -16), (71, -71), (89, -45), (100, 0), (89, 45), (71, 71)],
   [(16, -99), (0, 100), (-45, 89), (-71, 71)],
   [(99, -16), (-71, 71), (-89, 45), (-100, 0)],
   [(-71, -71), (0, -100), (100, 0), (71, 71), (0, 100), (-71, 71), (-100, 0)],
   [(-89, -45), (71, -71), (45, 89)],
   [(45, -89), (71, 71), (-89, 45)],
   [(-71, -71), (89, -45), (-45, 89)]]

private def coord (p : ℕ) : Pt :=
  (hub ++ (hub.zip offsets).flatMap fun (h, os) => os.map (h + ·)).getD p (0, 0)

private def bars : List Bar :=
  innerBars.map (fun e => (coord e.1, coord e.2)) ++
    [(coord 20, coord 13 + (0, -16000)), (coord 24, coord 14 + (16000, 0)),
      (coord 13, coord 13 + (16000, 0))]

private def shifted (o : Pt) (e : Bar) : Bar := (e.1 + o, e.2 + o)

private def dot (n p : Pt) : ℤ := n.1 * p.1 + n.2 * p.2

-- Compare the projections of the two bars. A touching interval is acceptable if neither
-- projection collapses: then exactly one endpoint of each bar can lie on the separator.
private def before (x y z w : ℤ) : Bool :=
  let t := max x y + min z w
  decide (2*x ≤ t ∧ 2*y ≤ t ∧ x+y < t ∧ t ≤ 2*z ∧ t ≤ 2*w ∧ t < z+w)

private def splits (a b : Bar) (n : Pt) : Bool :=
  let x := dot n a.1
  let y := dot n a.2
  let z := dot n b.1
  let w := dot n b.2
  before x y z w || before z w x y

private def normal (e : Bar) : Pt := (e.1.2 - e.2.2, e.2.1 - e.1.1)

private def checkPair (a b : Bar) : Bool :=
  a == b || [(1, 0), (0, 1), normal a, normal b, normal a + normal b,
    normal a - normal b].any (splits a b)

private def checkOffset (x y : ℤ) : Bool :=
  bars.all fun a => bars.all fun b => checkPair a (shifted (16000*x, 16000*y) b)

set_option maxHeartbeats 4000000 in -- Kernel reduction compares all 91 × 91 bar pairs.
private theorem same_tile : checkOffset 0 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in -- Kernel reduction compares all 91 × 91 bar pairs.
private theorem next_row : checkOffset 0 1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in -- Kernel reduction compares all 91 × 91 bar pairs.
private theorem next_column : checkOffset 1 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in -- Kernel reduction compares all 91 × 91 bar pairs.
private theorem next_diagonal : checkOffset 1 1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in -- Kernel reduction compares all 91 × 91 bar pairs.
private theorem prev_diagonal : checkOffset 1 (-1) = true := by decide +kernel

private theorem coord_check : (List.range 44).all (fun i =>
    let p := coord i
    decide (-6099 ≤ p.1 ∧ p.1 ≤ 6099 ∧ -6099 ≤ p.2 ∧ p.2 ≤ 6099) &&
    (List.range 44).all fun j => decide (coord i = coord j → i = j)) = true := by decide +kernel

private theorem bar_check : bars.all (fun e => decide (e.1 ≠ e.2) && [e.1, e.2].all fun p =>
    decide (-6099 ≤ p.1 ∧ p.1 ≤ 16016 ∧ -9901 ≤ p.2 ∧ p.2 ≤ 6099)) = true := by decide +kernel

private theorem inner_check : innerBars.all (fun e => decide (e.1 < 44 ∧ e.2 < 44)) = true := by
  decide +kernel

private def cutAt (n : Pt) (t : ℤ) (e : Bar) : Prop :=
  2 * dot n e.1 ≤ t ∧ 2 * dot n e.2 ≤ t ∧ dot n e.1 + dot n e.2 < t

private def Sep (a b : Bar) : Prop :=
  a = b ∨ ∃ n t, cutAt n t a ∧ cutAt (-n) (-t) b

private theorem Sep.symm {a b : Bar} (h : Sep a b) : Sep b a := by
  rcases h with he | ⟨n, t, ha, hb⟩
  · exact .inl he.symm
  · exact .inr ⟨-n, -t, hb, by rwa [neg_neg, neg_neg]⟩

private theorem dot_neg (n x : Pt) : dot (-n) x = -dot n x := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

private theorem sep_before {a b : Bar} {n : Pt}
    (h : before (dot n a.1) (dot n a.2) (dot n b.1) (dot n b.2) = true) : Sep a b := by
  unfold before at h
  simp only [decide_eq_true_eq] at h
  refine .inr ⟨n, max (dot n a.1) (dot n a.2) + min (dot n b.1) (dot n b.2),
    ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  simp only [cutAt, dot_neg]
  omega

private theorem checked {x y : ℤ} {a b : Bar} (ha : a ∈ bars) (hb : b ∈ bars)
    (h : checkOffset x y = true) : Sep a (shifted (16000*x, 16000*y) b) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [checkPair, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hh
  rcases hh with he | ⟨n, _, hs⟩
  · exact .inl he
  simp only [splits, Bool.or_eq_true] at hs
  rcases hs with hl | hr
  · exact sep_before hl
  · exact (sep_before hr).symm

private theorem dot_add (n x y : Pt) : dot n (x + y) = dot n x + dot n y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

private theorem Sep.shift {a b : Bar} (h : Sep a b) (o : Pt) : Sep (shifted o a) (shifted o b) := by
  rcases h with rfl | ⟨n, t, ha, hb⟩
  · exact .inl rfl
  refine .inr ⟨n, t + 2 * dot n o, ?_⟩
  simp only [cutAt, shifted, dot_add, dot_neg] at ha hb ⊢
  omega

private def delta (x y : ℤ) : Pt := (16000*x, 16000*y)

private theorem sep_pos {a b : Bar} (ha : a ∈ bars) (hb : b ∈ bars) (x y : ℤ)
    (h : 0 < x ∨ (x = 0 ∧ 0 ≤ y)) : Sep a (shifted (delta x y) b) := by
  have h₁ := List.all_eq_true.mp bar_check a ha
  have h₂ := List.all_eq_true.mp bar_check b hb
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, and_true, decide_eq_true_eq] at h₁ h₂
  by_cases hx : 2 ≤ x
  · refine .inr ⟨(1, 0), 40000, ?_⟩
    norm_num [shifted, cutAt, dot, delta]; omega
  by_cases hy : 2 ≤ y
  · refine .inr ⟨(0, 1), 24000, ?_⟩
    norm_num [shifted, cutAt, dot, delta]; omega
  by_cases hz : y ≤ -2
  · refine .inr ⟨(0, -1), 24000, ?_⟩
    norm_num [shifted, cutAt, dot, delta]; omega
  rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
  · rcases show y = 0 ∨ y = 1 by omega with rfl | rfl
    · exact checked ha hb same_tile
    · exact checked ha hb next_row
  · rcases show y = 0 ∨ y = 1 ∨ y = -1 by omega with rfl | rfl | rfl
    · exact checked ha hb next_column
    · exact checked ha hb next_diagonal
    · exact checked ha hb prev_diagonal

private theorem separated {a b : Bar} (ha : a ∈ bars) (hb : b ∈ bars) (r s i j : ℤ) :
    Sep (shifted (delta r s) a) (shifted (delta i j) b) := by
  have aux {e f : Bar} (he : e ∈ bars) (hf : f ∈ bars) {x y u v : ℤ}
      (h : 0 < u - x ∨ (u - x = 0 ∧ 0 ≤ v - y)) :
      Sep (shifted (delta x y) e) (shifted (delta u v) f) := by
    have eq : delta (u-x) (v-y) + delta x y = delta u v := by
      ext <;> simp only [delta, Prod.fst_add, Prod.snd_add] <;> ring
    have hh := (sep_pos he hf (u-x) (v-y) h).shift (delta x y)
    simpa only [shifted, add_assoc, eq] using hh
  by_cases h : 0 < i - r ∨ (i - r = 0 ∧ 0 ≤ j - s)
  · exact aux ha hb h
  · exact (aux hb ha (by omega)).symm

private def plane (p : Pt) : ℝ × ℝ := (p.1, p.2)

private def traceBar (f : ℕ → Pt) (e : Edge) : Bar := (f e.1, f e.2)

private theorem below_of_cut {f : ℕ → Pt} {e : Edge} {n : Pt} {t : ℤ}
    (h : cutAt n t (traceBar f e)) :
    Below (plane ∘ f) (2 * n.1, 2 * n.2, -(t : ℝ)) e := by
  have h₁ : (2 : ℝ) * (dot n (f e.1) : ℝ) ≤ t := by exact_mod_cast h.1
  have h₂ : (2 : ℝ) * (dot n (f e.2) : ℝ) ≤ t := by exact_mod_cast h.2.1
  have h₃ : (dot n (f e.1) : ℝ) + dot n (f e.2) < t := by exact_mod_cast h.2.2
  simp only [Below, side, Function.comp_apply, plane, dot, Int.cast_add, Int.cast_mul] at *
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem sep_apart {f : ℕ → Pt} (hi : Function.Injective f) {a b : Edge}
    (h : Sep (traceBar f a) (traceBar f b)) : Apart (plane ∘ f) a b := by
  rcases h with eq | ⟨n, t, ha, hb⟩
  · exact .inl (.inl (Prod.ext (hi (congrArg Prod.fst eq)) (hi (congrArg Prod.snd eq))))
  · refine .inr ⟨_, below_of_cut ha, ?_⟩
    convert below_of_cut hb using 1
    simp

private def slot (s : ℕ) : ℕ :=
  if s < 8 then s else if 46 ≤ s ∧ s < 82 then s - 38 else 44

private def Board.place (b : Board) (u : ℕ) : Pt :=
  let a := b.coords u
  if slot a.1 < 44 then coord (slot a.1) + delta a.2.2 (-(a.2.1 : ℤ)) else (u, 8000)

private theorem Board.place_point (b : Board) {r c i : ℕ} (hr : r ≤ b.m)
    (hc : c ≤ 2 * b.n + 1) (hi : i < 44) :
    b.place (b.point r c i) = coord i + delta c (-(r : ℤ)) := by
  have h : slot (if i < 8 then i else 38 + i) = i := by
    unfold slot; split_ifs <;> omega
  simp only [place, point, b.coords_atPos hr hc, h, hi, ↓reduceIte]

private theorem coord_spec {i : ℕ} (hi : i < 44) :
    (-6099 ≤ (coord i).1 ∧ (coord i).1 ≤ 6099 ∧ -6099 ≤ (coord i).2 ∧ (coord i).2 ≤ 6099) ∧
    ∀ j < 44, coord i = coord j → i = j := by
  have h := List.all_eq_true.mp coord_check i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] using h

private theorem slot_inj {x y : ℕ} (hx : slot x < 44) (hy : slot y < 44) (he : slot x = slot y) :
    x = y := by
  unfold slot at *; split_ifs at * <;> omega

private theorem Board.place_injective (b : Board) : Function.Injective b.place := by
  intro u v he
  simp only [place] at he
  split_ifs at he with hu hv hv
  · obtain ⟨h₁, hi⟩ := coord_spec hu
    obtain ⟨h₂, _⟩ := coord_spec hv
    simp only [Prod.ext_iff, delta, Prod.fst_add, Prod.snd_add] at he
    have h₃ : (b.coords u).2.2 = (b.coords v).2.2 := by omega
    have h₄ : (b.coords u).2.1 = (b.coords v).2.1 := by omega
    have h₅ := hi _ hv (by rw [Prod.ext_iff]; omega)
    exact b.coords_injective (Prod.ext (slot_inj hu hv h₅) (Prod.ext h₄ h₃))
  · have h := (coord_spec hu).1
    simp only [Prod.ext_iff, delta, Prod.snd_add, Prod.fst_add] at he
    omega
  · have h := (coord_spec hv).1
    simp only [Prod.ext_iff, delta, Prod.snd_add, Prod.fst_add] at he
    omega
  · exact Int.ofNat_inj.mp (Prod.mk.inj he).1

private theorem Board.trace_mem (b : Board) {e : Edge} (h : e ∈ b.frame) :
    ∃ a ∈ bars, ∃ x y : ℤ, traceBar b.place e = shifted (delta x y) a := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hr hc
  have hr' : r ≤ b.m := by omega
  have hc' : c ≤ 2 * b.n + 1 := by omega
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      have he := of_decide_eq_true (List.all_eq_true.mp inner_check d hd)
      refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩), c, -(r : ℤ), ?_⟩
      simp only [traceBar, shifted, b.place_point hr' hc' he.1, b.place_point hr' hc' he.2]
    · split at h
      next hlt =>
        obtain rfl := List.mem_singleton.mp h
        refine ⟨_, List.mem_append_right _ List.mem_cons_self, c, -(r : ℤ), ?_⟩
        have he : delta c (-1 + -(r : ℤ)) = (0, -16000) + delta c (-(r : ℤ)) := by
          ext <;> simp [delta]; ring
        simp [traceBar, link, shifted, b.place_point hr' hc' (by decide : 20 < 44),
          b.place_point (show r + 1 ≤ b.m from hlt) hc' (by decide : 13 < 44), he, add_assoc]
      next => simp at h
  · split at h
    next hlt =>
      have he : delta ((c : ℤ) + 1) (-(r : ℤ)) = (16000, 0) + delta c (-(r : ℤ)) := by
        ext <;> simp [delta]; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · refine ⟨(coord 24, coord 14 + (16000, 0)), by simp [bars], c, -(r : ℤ), ?_⟩
        simp [traceBar, link, shifted, b.place_point hr' hc' (by decide : 24 < 44),
          b.place_point hr' (show c + 1 ≤ 2 * b.n + 1 from hlt) (by decide : 14 < 44), he,
          add_assoc]
      · refine ⟨(coord 13, coord 13 + (16000, 0)), by simp [bars], c, -(r : ℤ), ?_⟩
        simp [traceBar, link, shifted, b.place_point hr' hc' (by decide : 13 < 44),
          b.place_point hr' (show c + 1 ≤ 2 * b.n + 1 from hlt) (by decide : 13 < 44), he,
          add_assoc]
    next => simp at h

/-- For any bound, the board framework admits a drawing injective on vertex indices below that
bound, with distinct endpoints on each edge and affine separation of distinct unoriented edges. -/
theorem Board.frame_drawable (b : Board) : Drawable b.frame := by
  have pi : Function.Injective plane := by
    intro u v h
    exact Prod.ext (Int.cast_injective (Prod.mk.inj h).1) (Int.cast_injective (Prod.mk.inj h).2)
  intro n
  refine ⟨plane ∘ b.place, (pi.comp b.place_injective).injOn, ?_, ?_⟩
  · intro e he eq
    obtain ⟨a, ha, x, y, h⟩ := b.trace_mem he
    have hn := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bar_check a ha)).1
    have eq' := pi eq
    have h₁ := (Prod.mk.inj h).1
    have h₂ := (Prod.mk.inj h).2
    exact (of_decide_eq_true hn) (add_right_cancel (h₁.symm.trans (eq'.trans h₂)))
  · intro e he d hd
    apply sep_apart b.place_injective
    obtain ⟨a, ha, r, s, h₁⟩ := b.trace_mem he
    obtain ⟨c, hc, i, j, h₂⟩ := b.trace_mem hd
    rw [h₁, h₂]
    exact separated ha hc r s i j

/-- Both endpoints of each edge in `innerBars` are numbered below 44. -/
theorem inner_endpoints {d : Edge} (hd : d ∈ innerBars) : d.1 < 44 ∧ d.2 < 44 :=
  of_decide_eq_true (List.all_eq_true.mp inner_check d hd)

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
