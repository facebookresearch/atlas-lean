/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stitches
import CSLibExt.Complexity.NPComplete.OrientalHouse.LocalRule
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.FinCases

/-!
# From straight runs to the closed exterior contour

Order junctions by their first appearance in the prescribed tours. Check the parent
condition there, then subdivide the runs and attach the filler trees. On a clockwise
walk each filler excursion returns to the same block before the next run or port.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Block Tile

namespace ExteriorTransfer

@[expose] public section

/-- A vertical spacer: five tracks and a horizontal parent towards the center until a track. -/
def spacer : Sewing where
  white := square.Has
  bond p q := if p.1 ∈ offsets then q = (p.1, p.2 + 1)
    else q = (if p.1 < 0 then p.1 + 1 else p.1 - 1, p.2)

/-- None means the vertical spacer; some false and some true mean gate and signal respectively. -/
def piece (m : Shape) : Option Bool → Sewing
  | none => spacer
  | some s => ⟨fun p => square.Has p ∧ ¬Hole m s p, OutsideBond m s⟩

/-- Pairs of successive ports on the closed exterior before joining to other fragments. -/
def pairs (m : Shape) : Option Bool → List (Point × Point)
  | none => offsets.flatMap fun x => circle [(x, -260), (x, 260)]
  | some false => gatePairs m
  | some true => signalPairs m

/-- Every contact on a hole faces south; all others face the rim. -/
def portSide (p : Point) : Fin 4 :=
  if p.1 = -260 then 3 else if p.1 = 260 then 1 else if p.2 = -260 then 0 else 2

/-- The full block contour, including filler excursions, realizes the compressed port order. -/
def Closed : Prop := ∀ m s,
  let S := piece m s
  let L := pairs m s
  let K := {p : Point // p ∈ L.map Prod.fst}
  S.seams.Forest ∧ ∃ port : K → S.White × Fin 4,
    (∀ k, (port k).1.val = k.val ∧ (port k).2 = portSide k.val ∧ S.seams.across (port k) = port k) ∧
    (∀ x, ∃ k, Orbit.ToMark S.seams.contour port k x) ∧
    ∀ a b, (a.val, b.val) ∈ L → Orbit.ToMark S.seams.contour port b (S.seams.contour (port a))

end

private def tracks := offsets.map fun x => Tile.Run.mk (x, -260) (x, 260)

private def lines (m : Shape) : Option Bool → List Tile.Run
  | none => tracks
  | some s => drawing m s

private def visits (rs : List Tile.Run) (L : List (Point × Point)) :=
  (L.flatMap fun e => tour rs (L.map Prod.fst) e.1).map Prod.fst

private def TreeOrder (rs : List Tile.Run) (L : List (Point × Point)) :=
  let n := fun a => (visits rs L).idxOf a
  ∀ e ∈ darts rs, n e.1 ≠ n e.2 ∧
    (n e.2 < n e.1 → ∀ y ∈ exits rs e.1, n y < n e.1 → y = e.2) ∧
    (e.1 ∈ L.map Prod.fst ∨ ∃ y ∈ exits rs e.1, n y < n e.1)

private theorem treeOrder (m : Shape) (s : Option Bool) : TreeOrder (lines m s) (pairs m s) := by
  unfold TreeOrder
  rcases s with _ | (_ | _) <;> cases m <;> decide +kernel

private def On (rs : List Tile.Run) (p : Point) := ∃ r ∈ rs, r.box.Has p

private def Road (rs : List Tile.Run) (p : Point) (d : Fin 4) :=
  ∃ r ∈ rs, r.box.Has p ∧ r.box.Has (p + delta d)

private structure Picture (S : Sewing) (rs : List Tile.Run) (L : List (Point × Point)) where
  simple : Tile.Run.simple rs
  order : TreeOrder rs L
  tours : follows rs L
  stops : ClosedPairs L
  bounded : ∀ p, S.white p → square.Has p
  white : ∀ p, On rs p → S.white p
  outside : ∀ p ∈ L.map Prod.fst, ¬ S.white (p + delta (portSide p))
  parent : Point → Point
  height : Point → ℕ
  step : ∀ p, S.white p → ¬ On rs p → Neighbor p (parent p) ∧ height (parent p) < height p
  used : ∀ (b : S.White) d, S.Used b d ↔ Road rs b.val d ∨
    (¬ On rs b.val ∧ b.val + delta d = parent b.val) ∨
    (S.white (b.val + delta d) ∧ ¬ On rs (b.val + delta d) ∧ b.val = parent (b.val + delta d))

private theorem near (p : Point) (d : Fin 4) : Neighbor p (p + delta d) := by
  fin_cases d <;> simp [Neighbor, delta]

private theorem track_white {p : Point} (h : On tracks p) : square.Has p := by
  obtain ⟨_, hr, hp⟩ := h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have := (by decide : ∀ x ∈ offsets, -260 ≤ x ∧ x ≤ 260) x hx
  simp only [Tile.Run.box, Box.Has, square] at hp ⊢
  omega

private theorem spacer_on {p : Point} (hp : square.Has p) : On tracks p ↔ p.1 ∈ offsets := by
  constructor
  · rintro ⟨_, hr, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    simp only [Tile.Run.box, Box.Has] at h
    rwa [show p.1 = x by omega]
  intro h
  refine ⟨_, List.mem_map.mpr ⟨p.1, h, rfl⟩, ?_⟩
  simp only [Tile.Run.box, Box.Has, square] at hp ⊢
  omega

private def slide (p : Point) : Point := (if p.1 < 0 then p.1 + 1 else p.1 - 1, p.2)

private theorem slide_step (p : Point) (hp : square.Has p) (h : ¬ On tracks p) :
    Neighbor p (slide p) ∧ square.Has (slide p) ∧ (slide p).1.natAbs < p.1.natAbs := by
  have ne : p.1 ≠ 0 := fun e => h ((spacer_on hp).mpr (by rw [e]; decide))
  simp only [square, Box.Has, Neighbor, slide] at hp ⊢
  split <;> simp <;> omega

private theorem spacer_used (b : spacer.White) (d : Fin 4) :
    spacer.Used b d ↔ Road tracks b.val d ∨
    (¬ On tracks b.val ∧ b.val + delta d = slide b.val) ∨
    (square.Has (b.val + delta d) ∧ ¬ On tracks (b.val + delta d) ∧
      b.val = slide (b.val + delta d)) := by
  let q := b.val + delta d
  have hb : square.Has b.val := b.property
  by_cases hq : square.Has q
  · have path : Road tracks b.val d ↔ b.val.1 ∈ offsets ∧ b.val.1 = q.1 := by
      constructor
      · rintro ⟨_, hr, h, h'⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        simp only [Tile.Run.box, Box.Has, q] at h h' ⊢
        exact ⟨by rwa [show b.val.1 = x by omega], by omega⟩
      intro h
      refine ⟨_, List.mem_map.mpr ⟨_, h.1, rfl⟩, ?_⟩
      simp only [Tile.Run.box, Box.Has, q, square] at h hb hq ⊢
      omega
    have hn : Neighbor b.val q := near _ _
    have hh := spacer_on hq
    simp only [Sewing.Used, spacer, path, spacer_on hb, hh, slide,
      show b.val + delta d = q from rfl, hq, true_and, Prod.ext_iff]
    unfold Neighbor at hn
    split_ifs <;> grind
  have no : ¬ Road tracks b.val d := fun ⟨r, hr, _, h⟩ => hq (track_white ⟨r, hr, h⟩)
  have off : ¬ (¬ On tracks b.val ∧ q = slide b.val) :=
    fun ⟨hn, eq⟩ => hq (eq.symm ▸ (slide_step _ hb hn).2.1)
  simp only [Sewing.Used, spacer, no, show b.val + delta d = q from rfl, hq, off, false_and,
    or_self]

private theorem drawing_white {m : Shape} {s : Bool} {p : Point}
    (hp : On (drawing m s) p) : (piece m (some s)).white p := by
  obtain ⟨r, hr, h⟩ := hp
  have fit := fits_all m
  simp only [Tile.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fit
  cases s
  · have := fit.1.2 r hr
    simp only [piece, Hole, Bool.false_eq_true, false_and, not_false_eq_true, and_true]
    simp only [Box.Has, square] at h ⊢
    omega
  obtain ⟨lim, sep⟩ := fit.2 r hr
  refine ⟨?_, fun ⟨_, b, hb, he⟩ => Box.excludes (sep _ hb) h he⟩
  simp only [Box.Has, square] at h ⊢
  omega

private theorem drawing_used (m : Shape) (s : Bool) (b : (piece m (some s)).White) (d : Fin 4) :
    (piece m (some s)).Used b d ↔ Road (drawing m s) b.val d ∨
      Graft m s b.val (b.val + delta d) ∨
      ((piece m (some s)).white (b.val + delta d) ∧ Graft m s (b.val + delta d) b.val) := by
  have hb := b.property
  constructor
  · rintro ⟨hq, ⟨_, _, graft | ⟨_, path⟩⟩ | ⟨_, _, graft | ⟨_, r, hr, h, h'⟩⟩⟩
    · exact .inr (.inl graft)
    · exact .inl path
    · exact .inr (.inr ⟨hq, graft⟩)
    exact .inl ⟨r, hr, h', h⟩
  rintro (path | graft | ⟨hq, graft⟩)
  · obtain ⟨r, hr, hp, hq⟩ := path
    exact ⟨drawing_white ⟨r, hr, hq⟩, .inl ⟨hb.1, hb.2, .inr ⟨near _ _, r, hr, hp, hq⟩⟩⟩
  · obtain ⟨-, inside, free, -⟩ := guide_step hb.1 hb.2 graft.1
    exact ⟨graft.2.symm ▸ (show (piece m (some s)).white _ from ⟨inside, free⟩),
      .inl ⟨hb.1, hb.2, .inl graft⟩⟩
  exact ⟨hq, .inr ⟨hq.1, hq.2, .inl graft⟩⟩

private theorem off_board (m : Shape) (s : Option Bool) :
    ∀ p ∈ (pairs m s).map Prod.fst, ¬ (piece m s).white (p + delta (portSide p)) := by
  rcases s with _ | (_ | _)
  · simp only [pairs, piece, spacer, Box.Has]; decide +kernel
  all_goals simp only [piece, Hole, Box.Has]; cases m <;> decide +kernel

private noncomputable def picture (m : Shape) (s : Option Bool) :
    Picture (piece m s) (lines m s) (pairs m s) := by
  cases s with
  | none =>
    refine ⟨by change Tile.Run.simple tracks = true; decide +kernel, treeOrder m none, ?_, ?_,
      fun _ h => h, ?_, off_board m none,
      slide, fun p => p.1.natAbs, fun p h e => ?_, spacer_used⟩
    · simp only [pairs, lines]; decide +kernel
    · simp only [pairs, ClosedPairs]; decide +kernel
    · exact fun _ => track_white
    obtain ⟨a, -, d⟩ := slide_step p h e
    exact ⟨a, d⟩
  | some s =>
    refine ⟨?_, treeOrder m (some s), ?_, ?_, fun _ h => h.1, fun _ => drawing_white,
      off_board m (some s), guide m s, Tile.rank m, fun _ h e => ?_, drawing_used m s⟩
    · cases s
      · exact gate_simple m
      · exact signal_simple m
    · cases s
      · exact gate_follows m
      · exact signal_follows m
    · cases s
      · exact gate_closed m
      · exact signal_closed m
    obtain ⟨a, -, -, d⟩ := guide_step h.1 h.2 e
    exact ⟨a, d⟩

variable {S : Sewing} {rs : List Tile.Run} {L : List (Point × Point)}
  {a b c e p : Point} {d : Fin 4}

private abbrev seg (a b : Point) := (Tile.Run.mk a b).box

private def dir (a b : Point) : Fin 4 := ⟨heading a b, by unfold heading; split_ifs <;> decide⟩

private def gapTo (a p : Point) := (a.1 - p.1).natAbs + (a.2 - p.2).natAbs

private theorem forward (ax : (Tile.Run.mk a b).axial) (hp : (seg a b).Has p) (hne : p ≠ b) :
    let q := p + delta (dir a b)
    (seg a b).Has q ∧ q ≠ a ∧ gapTo a q = gapTo a p + 1 ∧ gapTo b q + 1 = gapTo b p := by
  simp [Tile.Run.axial] at ax
  simp only [seg, Tile.Run.box, Box.Has, Prod.ext_iff, ne_eq] at hp hne
  simp only [dir, heading]
  split_ifs <;> simp [seg, Tile.Run.box, Box.Has, delta, gapTo, Prod.ext_iff] <;> omega

private theorem sides (ax : (Tile.Run.mk a b).axial) (hp : (seg a b).Has p)
    (hq : (seg a b).Has (p + delta d)) :
    (d = dir a b ∧ p ≠ b) ∨ (d = dir b a ∧ p ≠ a) := by
  simp [Tile.Run.axial] at ax
  simp only [seg, Tile.Run.box, Box.Has] at hp hq
  fin_cases d <;> simp [delta] at hq <;> simp [dir, heading, Prod.ext_iff, Fin.ext_iff] <;>
    split_ifs <;> omega

private theorem opposite (ax : (Tile.Run.mk a b).axial) : dir b a = dir a b + 2 := by
  simp [Tile.Run.axial] at ax
  apply Fin.ext
  simp only [dir, heading, Fin.val_add]
  split_ifs <;> first | rfl | omega

private theorem seg_flip (a b : Point) : seg b a = seg a b := by
  simp only [seg, Tile.Run.box, min_comm b.1 a.1, min_comm b.2 a.2, max_comm b.1 a.1,
    max_comm b.2 a.2]

private theorem flip_dart (h : (a, b) ∈ darts rs) : (b, a) ∈ darts rs := by
  obtain ⟨r, hr, h⟩ := dart_iff.mp h
  exact dart_iff.mpr ⟨r, hr, by tauto⟩

private theorem underlying (h : (a, b) ∈ darts rs) :
    ∃ r ∈ rs, r.box = seg a b ∧ ((a = r.a ∧ b = r.b) ∨ (a = r.b ∧ b = r.a)) := by
  obtain ⟨r, hr, h⟩ := dart_iff.mp h
  refine ⟨r, hr, ?_, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  exact seg_flip _ _

private theorem occupied (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p) : On rs p := by
  obtain ⟨r, hr, eq, -⟩ := underlying h
  exact ⟨r, hr, eq.symm ▸ hp⟩

private theorem orient (hs : Tile.Run.simple rs) (h : Road rs p d) :
    ∃ a b, (a, b) ∈ darts rs ∧ (seg a b).Has p ∧ p ≠ b ∧ d = dir a b := by
  obtain ⟨r, hr, hp, hq⟩ := h
  rcases sides ((Tile.Run.simple_spec hs).1 r hr) hp hq with ⟨e, hn⟩ | ⟨e, hn⟩
  · exact ⟨r.a, r.b, dart_iff.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩, hp, hn, e⟩
  exact ⟨r.b, r.a, dart_iff.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩, by rw [seg_flip]; exact hp, hn, e⟩

namespace Picture

variable (P : Picture S rs L)

include P

private theorem axial (h : (a, b) ∈ darts rs) : (Tile.Run.mk a b).axial := by
  obtain ⟨r, hr, h⟩ := dart_iff.mp h
  have ax := (Tile.Run.simple_spec P.simple).1 r hr
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ax
  simp [Tile.Run.axial] at ax ⊢
  omega

private theorem exit_iff : b ∈ exits rs a ↔ (a, b) ∈ darts rs := by
  rw [exits, List.mem_filterMap, dart_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have ax := (Tile.Run.simple_spec P.simple).1 r hr
  have ne : r.a ≠ r.b := by simp [Tile.Run.axial, Prod.ext_iff] at ax ⊢; omega
  split_ifs <;> simp_all only [Option.some.injEq] <;> grind

private theorem meeting (h : (a, b) ∈ darts rs) (g : (c, e) ∈ darts rs)
    (hp : (seg a b).Has p) (gp : (seg c e).Has p) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) ∨ ((p = a ∨ p = b) ∧ (p = c ∨ p = e)) := by
  obtain ⟨r, hr, eq, ends⟩ := underlying h
  obtain ⟨t, ht, eq', ends'⟩ := underlying g
  by_cases rt : r = t
  · grind
  let meet (r t : Tile.Run) := ∀ x, r.box.Has x → t.box.Has x → r.End x ∧ t.End x
  have : Std.Symm meet := ⟨fun _ _ H x i j => (H x j i).symm⟩
  have all : rs.Pairwise meet := (Tile.Run.simple_spec P.simple).2
  have ht' := all.forall hr ht rt p (eq.symm ▸ hp) (eq'.symm ▸ gp)
  unfold Tile.Run.End at ht'
  grind

private theorem start (h : (a, b) ∈ darts rs) : a ≠ b := by
  have ne := (P.order _ h).1
  rintro rfl
  exact ne rfl

private theorem street (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p) (hn : p ≠ b) :
    Road rs p (dir a b) := by
  obtain ⟨r, hr, eq, -⟩ := underlying h
  exact ⟨r, hr, eq.symm ▸ hp, eq.symm ▸ (forward (P.axial h) hp hn).1⟩

private theorem first_side (h : (a, b) ∈ darts rs) (rd : Road rs a d) :
    ∃ c, c ∈ exits rs a ∧ d = dir a c := by
  obtain ⟨c, e, g, gp, ne, rfl⟩ := orient P.simple rd
  have hd := P.meeting h g (Tile.Run.end_mem (.inl rfl)) gp
  have eq : a = c := by grind
  subst c
  exact ⟨e, P.exit_iff.mpr g, rfl⟩

private theorem contact (hp : p ∈ L.map Prod.fst) :
    ∃ q, (p, q) ∈ darts rs ∧ exits rs p = [q] := by
  obtain ⟨⟨_, z⟩, h, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q, eq, -⟩ := (first_return P.tours P.stops h).1
  exact ⟨q, P.exit_iff.mp (by rw [eq]; exact List.mem_singleton_self q), eq⟩

private theorem marked_on (hp : p ∈ L.map Prod.fst) : On rs p := by
  obtain ⟨_, h, -⟩ := P.contact hp
  exact occupied h (Tile.Run.end_mem (.inl rfl))

private abbrev number (rs : List Tile.Run) (L : List (Point × Point)) (p : Point) :=
  (visits rs L).idxOf p

private theorem uphill (hp : On rs p) :
    ∃ x : Point × Point, x ∈ darts rs ∧ (seg x.1 x.2).Has p ∧
      number rs L x.1 < number rs L x.2 := by
  obtain ⟨r, hr, h⟩ := hp
  have e : (r.a, r.b) ∈ darts rs := dart_iff.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩
  rcases lt_or_gt_of_ne (P.order _ e).1 with lt | gt
  · exact ⟨_, e, h, lt⟩
  exact ⟨_, flip_dart e, by change (seg r.b r.a).Has p; rw [seg_flip]; exact h, gt⟩

-- Leave enough space between levels for every intermediate block in one run.
private def along (rs : List Tile.Run) (L : List (Point × Point)) (a b p : Point) :=
  if p = b then 1041 * number rs L b else 1041 * number rs L a + gapTo a p

private noncomputable def depth (p : Point) := by
  classical
  exact if h : On rs p then
    let x := (P.uphill h).choose
    along rs L x.1 x.2 p
  else 1041 * ((visits rs L).length + 1) + P.height p

private theorem depth_on (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p)
    (lt : number rs L a < number rs L b) : P.depth p = along rs L a b p := by
  have on := occupied h hp
  rw [depth, dite_eq_left on]
  generalize hx : (P.uphill on).choose = x
  obtain ⟨c, e⟩ := x
  have hs := (P.uphill on).choose_spec
  rw [hx] at hs
  obtain ⟨g, gp, lt'⟩ := hs
  change number rs L c < number rs L e at lt'
  change along rs L c e p = _
  rcases P.meeting h g hp gp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨f, k⟩
  · rfl
  · exact (not_lt_of_ge lt.le lt').elim
  rcases f with rfl | rfl <;> rcases k with rfl | rfl <;>
    simp [along, gapTo, P.start h, P.start g]

private theorem bound (hp : On rs p) : P.depth p < 1041 * ((visits rs L).length + 1) := by
  obtain ⟨⟨a, b⟩, h, ha, lt⟩ := P.uphill hp
  rw [P.depth_on h ha lt]
  have hb : number rs L b ≤ (visits rs L).length := List.idxOf_le_length
  change number rs L a < number rs L b at lt
  have sq := P.bounded _ (P.white _ hp)
  have sa := P.bounded _ (P.white _ (occupied h (Tile.Run.end_mem (.inl rfl))))
  simp only [square, Box.Has] at sq sa
  unfold along gapTo
  split <;> omega

private theorem rise (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p) (hne : p ≠ b)
    (lt : number rs L a < number rs L b) : P.depth p < P.depth (p + delta (dir a b)) := by
  obtain ⟨hq, -, more, -⟩ := forward (P.axial h) hp hne
  rw [P.depth_on h hp lt, P.depth_on h hq lt]
  have sq := P.bounded _ (P.white _ (occupied h hp))
  have sa := P.bounded _ (P.white _ (occupied h (Tile.Run.end_mem (.inl rfl))))
  simp only [square, Box.Has] at sq sa
  have le : gapTo a p ≤ 1040 := by unfold gapTo; omega
  rw [along, ite_eq_right hne, along]
  split <;> omega

private theorem fall (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p) (hne : p ≠ b)
    (lt : number rs L b < number rs L a) : P.depth (p + delta (dir a b)) < P.depth p := by
  obtain ⟨hq, ne, -⟩ := forward (P.axial h) hp hne
  rw [← seg_flip] at hq
  have down := P.rise (flip_dart h) hq ne lt
  rw [opposite (P.axial h)] at down
  have eq (i : Fin 4) : p + delta i + delta (i + 2) = p := by
    fin_cases i <;> simp [delta, Prod.ext_iff]
  rwa [eq] at down

private theorem filler (hp : S.white p) (off : ¬ On rs p) : P.depth (P.parent p) < P.depth p := by
  conv => rhs; rw [depth, dite_eq_right off]
  by_cases h : On rs (P.parent p)
  · exact (P.bound h).trans_le (Nat.le_add_right _ _)
  rw [depth, dite_eq_right h]
  exact Nat.add_lt_add_left (P.step p hp off).2 _

private theorem descending (x : S.White) (u : S.Used x d)
    (le : P.depth (x.val + delta d) ≤ P.depth x.val) :
    (¬ On rs x.val ∧ x.val + delta d = P.parent x.val) ∨
    ∃ a b, (a, b) ∈ darts rs ∧ (seg a b).Has x.val ∧ x.val ≠ b ∧ d = dir a b ∧
      number rs L b < number rs L a := by
  rcases (P.used x d).mp u with rd | f | ⟨hw, off, eq⟩
  · obtain ⟨a, b, h, hp, ne, rfl⟩ := orient P.simple rd
    refine .inr ⟨a, b, h, hp, ne, rfl, ?_⟩
    exact lt_of_not_ge fun ge =>
      (not_lt_of_ge le) (P.rise h hp ne (lt_of_le_of_ne ge (P.order _ h).1))
  · exact .inl f
  have lt := P.filler hw off
  rw [← eq] at lt
  exact (not_lt_of_ge le lt).elim

private theorem unique (x : S.White) (d f : Fin 4) (u : S.Used x d) (v : S.Used x f)
    (le : P.depth (x.val + delta d) ≤ P.depth x.val)
    (le' : P.depth (x.val + delta f) ≤ P.depth x.val) : d = f := by
  rcases P.descending x u le with ⟨off, eq⟩ | ⟨a, b, h, hp, ne, rfl, lt⟩ <;>
    rcases P.descending x v le' with ⟨off', eq'⟩ | ⟨c, e, g, gp, ne', rfl, lt'⟩
  · exact (by decide : ∀ i j : Fin 4, delta i = delta j → i = j) _ _
      (add_left_cancel (eq.trans eq'.symm))
  · exact (off (occupied g gp)).elim
  · exact (off' (occupied h hp)).elim
  rcases P.meeting h g hp gp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨eq, eq'⟩
  · rfl
  · exact (not_lt_of_ge lt.le lt').elim
  have same := (eq.resolve_right ne).symm.trans (eq'.resolve_right ne')
  subst c
  have be : e = b := (P.order _ h).2.1 lt e (P.exit_iff.mpr g) lt'
  rw [be]

private theorem forest : S.seams.Forest := by
  classical
  let down (x : S.White) (d : Fin 4) := S.Used x d ∧
    P.depth (x.val + delta d) ≤ P.depth x.val
  refine ⟨fun x => P.depth x.val, fun x => Classical.epsilon (down x), ?_⟩
  intro x d ne changed
  by_cases u : S.Used x d
  · change P.depth x.val < P.depth (S.exchange (x, d)).1.val
    rw [S.cross u]
    change P.depth x.val < P.depth (x.val + delta d)
    by_contra! le
    have spec := Classical.epsilon_spec (p := down x) ⟨d, u, le⟩
    exact ne (P.unique x _ _ u spec.1 le spec.2)
  exact (changed (S.fixed u)).elim

private theorem lower (x : S.White) (unmarked : x.val ∉ L.map Prod.fst) :
    ∃ d, S.Used x d ∧ P.depth (x.val + delta d) < P.depth x.val := by
  by_cases on : On rs x.val
  · obtain ⟨⟨a, b⟩, h, hp, lt⟩ := P.uphill on
    by_cases first : x.val = a
    · subst a
      obtain ⟨y, hy, less⟩ := (P.order _ h).2.2.resolve_left unmarked
      have he := P.exit_iff.mp hy
      have hm : (seg x.val y).Has x.val := Tile.Run.end_mem (.inl rfl)
      exact ⟨_, (P.used x _).mpr (.inl (P.street he hm (P.start he))),
        P.fall he hm (P.start he) less⟩
    have hm : (seg b a).Has x.val := by rw [seg_flip]; exact hp
    exact ⟨_, (P.used x _).mpr (.inl (P.street (flip_dart h) hm first)),
      P.fall (flip_dart h) hm first lt⟩
  obtain ⟨hn, -⟩ := P.step _ x.property on
  have he : ∃ d, x.val + delta d = P.parent x.val := by
    rcases hn with ⟨_, f | f⟩ | ⟨_, f | f⟩
    · exact ⟨2, by simp [delta, Prod.ext_iff]; omega⟩
    · exact ⟨0, by simp [delta, Prod.ext_iff]; omega⟩
    · exact ⟨1, by simp [delta, Prod.ext_iff]; omega⟩
    · exact ⟨3, by simp [delta, Prod.ext_iff]; omega⟩
  obtain ⟨d, eq⟩ := he
  exact ⟨d, (P.used x d).mpr (.inr (.inl ⟨on, eq⟩)), by rw [eq]; exact P.filler x.property on⟩

private theorem finite : Finite S.White := by
  apply Set.Finite.to_subtype (s := {p | S.white p})
  apply (Set.finite_Icc square.lo square.hi).subset
  intro p hp
  obtain ⟨a, b, c, e⟩ := P.bounded p hp
  exact ⟨⟨a, c⟩, b, e⟩

private abbrev Stop (L : List (Point × Point)) := {p : Point // p ∈ L.map Prod.fst}

private def port (k : Stop L) : S.White × Fin 4 :=
  (⟨k.val, P.white _ (P.marked_on k.property)⟩, portSide k.val)

private theorem fixed (k : Stop L) : S.seams.across (P.port k) = P.port k :=
  S.fixed (fun h => P.outside _ k.property h.1)

private theorem cover (x : S.White × Fin 4) : ∃ k, Orbit.ToMark S.seams.contour P.port k x := by
  have := P.finite
  apply S.seams.reaches P.forest _ x
  refine ⟨fun b => P.depth b.val, fun b => ?_⟩
  by_cases h : b.val ∈ L.map Prod.fst
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  obtain ⟨d, u, lt⟩ := P.lower b h
  refine .inr ⟨d, ?_⟩
  change P.depth (S.exchange (b, d)).1.val < _
  rw [S.cross u]
  exact lt

-- A side with no run and no port may still open onto an entire filler subtree.
private def Blank (rs : List Tile.Run) (L : List (Point × Point)) (p : Point) (d : Fin 4) :=
  ¬ Road rs p d ∧ (p ∈ L.map Prod.fst → d ≠ portSide p)

private abbrev Walk (z : Stop L) (p : Point) (d : Fin 4) :=
  ∀ h : S.white p, Orbit.ToMark S.seams.contour P.port z (⟨p, h⟩, d)

private theorem free {x : S.White} (h : x.val ∈ L.map Prod.fst → d ≠ portSide x.val) :
    ∀ k, (x, d) ≠ P.port k := by
  intro k eq
  have pos : x.val = k.val := congrArg Subtype.val (Prod.mk.inj eq).1
  have side : d = portSide k.val := (Prod.mk.inj eq).2
  exact h (pos.symm ▸ k.property) (by rw [pos, side])

omit P in
private theorem next (x : S.White × Fin 4) :
    S.seams.contour x = ((S.exchange x).1, (S.exchange x).2 + 1) := by
  change ((S.exchange x).1, finRotate 4 (S.exchange x).2) = _
  rw [finRotate_apply]

private theorem skip {z : Stop L} (on : On rs p) (blank : Blank rs L p d)
    (rest : P.Walk z p (d + 1)) : P.Walk z p d := by
  let rel (x y : S.White) := P.depth y.val < P.depth x.val
  have := P.finite
  have : IsTrans S.White rel := ⟨fun _ _ _ h k => lt_trans k h⟩
  have : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
  suffices pass : ∀ (x : S.White) i, Blank rs L x.val i →
      (¬ On rs x.val → x.val + delta i ≠ P.parent x.val) →
      Orbit.ToMark S.seams.contour P.port z (x, i + 1) →
      Orbit.ToMark S.seams.contour P.port z (x, i) from
    fun h => pass ⟨_, h⟩ d blank (fun off => (off on).elim) (rest h)
  intro x
  induction x using (Finite.wellFounded_of_trans_of_irrefl rel).induction with
  | h x ih =>
    intro i clear noParent tail
    refine .step (P.free clear.2) ?_
    rw [next]
    by_cases u : S.Used x i
    · let y := S.other x i u
      let j := i + 2
      have back : S.exchange (y, j) = (x, i) := by
        rw [show (y, j) = S.exchange (x, i) from (S.cross u).symm, S.invol]
      rw [S.cross u]
      rcases (P.used x i).mp u with path | ⟨off, eq⟩ | ⟨hw, off, eq⟩
      · exact (clear.1 path).elim
      · exact (noParent off eq).elim
      have lt := P.filler hw off
      rw [← eq] at lt
      change Orbit.ToMark S.seams.contour P.port z (y, j + 1)
      have empty (k) : Blank rs L y.val k :=
        ⟨fun ⟨r, hr, h, _⟩ => off ⟨r, hr, h⟩, fun h => (off (P.marked_on h)).elim⟩
      have child (k : Fin 4) (ne : k ≠ j) := ih y lt k (empty k) (by
        intro _ up
        have rev : y.val + delta j = x.val := by
          rw [S.cross (S.facing x i u)] at back
          exact congrArg Subtype.val (Prod.mk.inj back).1
        exact ne ((by decide : ∀ a b : Fin 4, delta a = delta b → a = b) _ _
          (add_left_cancel (up.trans (rev.trans eq).symm))))
      refine child _ ((by decide : ∀ j : Fin 4, j + 1 ≠ j) j) ?_
      refine child _ ((by decide : ∀ j : Fin 4, j + 1 + 1 ≠ j) j) ?_
      refine child _ ((by decide : ∀ j : Fin 4, j + 1 + 1 + 1 ≠ j) j) ?_
      rw [(by decide : ∀ j : Fin 4, j + 1 + 1 + 1 + 1 = j) j]
      exact .step (P.free (empty j).2) (by rw [next, back]; exact tail)
    rw [S.fixed u]
    exact tail

private def delay (d i : Fin 4) := (i.val + 7 - d.val) % 4

-- The fold defining `turn` starts with the reverse dart as its candidate.
omit P in
private theorem minimum (h : a ∈ exits rs b) : turn rs a b ∈ exits rs b ∧
    ∀ c ∈ exits rs b, delay (dir b a) (dir b (turn rs a b)) ≤ delay (dir b a) (dir b c) := by
  let r (z) := delay (dir b a) (dir b z)
  have ht : turn rs a b ∈ (a :: exits rs b).argmin r := by
    rw [List.argmin, List.foldl_cons]
    change (exits rs b).foldl (List.argAux fun x y => r x < r y) (some a) = some (turn rs a b)
    apply List.foldl_hom some (g₁ := fun x y => if r y < r x then y else x)
    intro x y
    simp [List.argAux]; split <;> rfl
  refine ⟨?_, fun c hc => List.le_of_mem_argmin (f := r) (List.mem_cons_of_mem a hc) ht⟩
  rcases List.mem_cons.mp (List.argmin_mem ht) with e | e
  · rwa [e]
  exact e

variable {z : Stop L}

private theorem scan (on : On rs p) (i j : Fin 4)
    (clear : ∀ k, delay i k < delay i j → Blank rs L p k)
    (rest : P.Walk z p j) : P.Walk z p (i + 1) := by
  induction j using (measure (delay i)).wf.induction with
  | h j ih =>
    by_cases eq : j = i + 1
    · rwa [← eq]
    have lt := (by decide : ∀ i j : Fin 4, j ≠ i + 1 → delay i (j + 3) < delay i j) i j eq
    apply ih _ lt (fun k h => clear k (h.trans lt))
    apply P.skip on (clear _ lt)
    rwa [(by decide : ∀ j : Fin 4, j + 3 + 1 = j) j]

omit P in
private theorem earlier {i j k : Fin 4} (lt : delay i k < delay i j) : k ≠ i ∧ k ≠ j :=
  (by decide : ∀ i j k : Fin 4, delay i k < delay i j → k ≠ i ∧ k ≠ j) i j k lt

private theorem single (h : (a, b) ∈ darts rs) (stop : a ∈ L.map Prod.fst)
    (rd : Road rs a d) : d = dir a b := by
  obtain ⟨_, -, eq⟩ := P.contact stop
  obtain ⟨y, hy, rfl⟩ := P.first_side h rd
  have hb := P.exit_iff.mpr h
  rw [eq, List.mem_singleton] at hy hb
  rw [hy, hb]

private theorem bend (h : (a, b) ∈ darts rs) (no : b ∉ L.map Prod.fst)
    (rest : P.Walk z b (dir b (turn rs a b))) : P.Walk z b (dir b a + 1) := by
  have g := flip_dart h
  have mn := (minimum (P.exit_iff.mpr g)).2
  refine P.scan (occupied g (Tile.Run.end_mem (.inl rfl))) _ _ ?_ rest
  intro k lt
  refine ⟨fun rd => ?_, fun e => (no e).elim⟩
  obtain ⟨c, hc, rfl⟩ := P.first_side g rd
  exact (mn c hc).not_gt lt

private theorem finish (h : (a, z.val) ∈ darts rs) : P.Walk z z.val (dir z.val a + 1) := by
  refine P.scan (P.marked_on z.property) _ (portSide z.val) ?_ (fun _ => .here)
  intro k lt
  exact ⟨fun rd => (earlier lt).1 (P.single (flip_dart h) z.property rd), fun _ => (earlier lt).2⟩

private theorem straight (h : (a, b) ∈ darts rs) (hp : (seg a b).Has p)
    (na : p ≠ a) (nb : p ≠ b) (rest : P.Walk z p (dir a b)) :
    P.Walk z p (dir b a + 1) := by
  refine P.scan (occupied h hp) _ _ ?_ rest
  intro k lt
  obtain ⟨ne, ne'⟩ := earlier lt
  constructor
  · intro rd
    obtain ⟨c, e, g, gp, _, rfl⟩ := orient P.simple rd
    have := P.meeting h g hp gp
    grind
  intro mark
  obtain ⟨c, g, -⟩ := P.contact mark
  have := P.meeting h g hp (Tile.Run.end_mem (.inl rfl))
  grind

-- Lift one directed run, counting down the distance to its terminal junction.
private theorem run (h : (a, b) ∈ darts rs) (rest : P.Walk z b (dir b a + 1)) :
    P.Walk z a (dir a b) := by
  suffices path : ∀ p, (seg a b).Has p → p ≠ b → P.Walk z p (dir a b) from
    path a (Tile.Run.end_mem (.inl rfl)) (P.start h)
  intro p
  induction p using (measure (gapTo b)).wf.induction with
  | h p ih =>
    intro hp ne hw
    let x : S.White := ⟨p, hw⟩
    have u : S.Used x (dir a b) := (P.used x _).mpr (.inl (P.street h hp ne))
    refine .step (P.free (x := x) (fun m e => ?_)) ?_
    · exact P.outside _ m (by rw [← e]; exact u.1)
    change Orbit.ToMark S.seams.contour P.port z (S.seams.contour (x, dir a b))
    rw [next, S.cross u]
    let q := p + delta (dir a b)
    have tail : P.Walk z q (dir b a + 1) := by
      by_cases eq : q = b
      · rwa [eq]
      obtain ⟨hq, na, -, down⟩ := forward (P.axial h) hp ne
      exact P.straight h hq na eq (ih q (Nat.succ_le_iff.mp down.le) hq eq)
    rw [opposite (P.axial h)] at tail
    exact tail u.1

private theorem lift {x : Point × Point} (path : Arrives rs (L.map Prod.fst) z.val x)
    (h : x ∈ darts rs) : P.Walk z x.1 (dir x.1 x.2) := by
  induction path with
  | stop => exact P.run h (P.finish h)
  | next no _ ih =>
    have ht := (minimum (P.exit_iff.mpr (flip_dart h))).1
    exact P.run h (P.bend h no (ih (P.exit_iff.mp ht)))

private theorem successor (k z : Stop L) (h : (k.val, z.val) ∈ L) :
    Orbit.ToMark S.seams.contour P.port z (S.seams.contour (P.port k)) := by
  obtain ⟨b, eq, path⟩ := (first_return P.tours P.stops h).1
  have g : (k.val, b) ∈ darts rs := P.exit_iff.mp (by rw [eq]; exact List.mem_singleton_self _)
  have start : P.Walk z k.val (portSide k.val + 1) := by
    refine P.scan (P.marked_on k.property) _ _ ?_ (P.lift path g)
    intro i lt
    exact ⟨fun rd => (earlier lt).2 (P.single g k.property rd), fun _ => (earlier lt).1⟩
  rw [next, show S.exchange (P.port k) = P.port k from P.fixed k]
  exact start (P.port k).1.property

end Picture

/-- Verify the eight closed exteriors and the straight spacer. -/
public theorem closed : Closed := by
  intro m s
  let P := picture m s
  exact ⟨P.forest, P.port, fun k => ⟨rfl, rfl, P.fixed k⟩, P.cover, P.successor⟩

end ExteriorTransfer
end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
