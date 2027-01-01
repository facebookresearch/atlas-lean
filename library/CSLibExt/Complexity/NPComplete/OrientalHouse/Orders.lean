/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Tiles

/-!
# Clockwise order of the exterior contacts

A straight run can be followed all at once until it reaches a junction. At
that junction take the first occupied side clockwise after the arrival side,
returning down the same run if the junction is a leaf. Stop at the first
contact. We check the returns between contacts and cover both orientations
of every run. In particular no unused circuit can be hidden in a template.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

/-- The two orientations of every drawn run. -/
def darts (rs : List Run) : List (Point × Point) := rs.flatMap fun r => [(r.a, r.b), (r.b, r.a)]

/-- Side of departure, numbered from north in clockwise order, for a nonempty axial run. -/
def heading (p q : Point) : ℕ :=
  if q.2 < p.2 then 0 else if p.1 < q.1 then 1 else if p.2 < q.2 then 2 else 3

/-- At a junction, the possible destinations incident with this point. -/
def exits (rs : List Run) (p : Point) : List Point :=
  rs.filterMap fun r => if p = r.a then some r.b else if p = r.b then some r.a else none

/-- Take the first incident direction strictly clockwise from the reverse dart. -/
def turn (rs : List Run) (p q : Point) : Point :=
  let rank (z : Point) := (heading q z + 7 - heading q p) % 4
  (exits rs q).foldl (fun y z => if rank z < rank y then z else y) p

/-- A list of desired successive pairs of contacts, closed at the end. -/
def circle {α : Type} (ps : List α) : List (α × α) := ps.zip (ps.drop 1 ++ ps.take 1)

/-- Contacts in clockwise order around the central circle and each sector. -/
def gatePairs (m : Shape) : List (Point × Point) :=
  let cs := centers m
  circle (cs.map fun c => terminal c 0) ++
    if m = .north then circle [terminal 0 (-20), terminal 0 (-8)] ++
      circle [terminal 0 8, terminal 0 20]
    else (circle cs).flatMap fun z => circle [terminal z.1 8, terminal z.1 20,
      terminal z.2 (-20), terminal z.2 (-8)]

/-- The contact just above the main switch core, at the given arm and slot. -/
def mainPort (m : Shape) (j k : ℕ) : Point :=
  let w : ℤ := 2 * (centers m).length
  let n : ℤ := 4 * j + k
  (middle m + (if n < w then -5 * (w - n) else 7 + 5 * (n - w)), 180)

/-- Each of the five arm contacts connects to its own slot. The private
circle contains the main dummy and the two inner auxiliary slots. -/
def signalPairs (m : Shape) : List (Point × Point) :=
  let cs := centers m
  cs.zipIdx.flatMap fun z =>
    let c := z.1
    let j := z.2
    let e := (cs[j + 1]?).getD (c + 86) - 27
    let next := (cs[j + 1]?).getD (cs.headD 0)
    circle [terminal c (-8), mainPort m j 0] ++ circle [terminal c 0, mainPort m j 1] ++
    circle [terminal c 8, mainPort m j 2] ++ circle [terminal c 20, (c + 20, 68)] ++
    circle [terminal next (-20), (e + 7, 68)] ++
    circle [mainPort m j 3, (c + 32, 68), (e - 5, 68)]

/-- Directed runs to the first contact, with a bound on the number of runs. -/
def trace (rs : List Run) (stops : List Point) : ℕ → Point → Point → List (Point × Point)
  | 0, _, _ => []
  | k + 1, p, q => (p, q) :: if q ∈ stops then [] else trace rs stops k q (turn rs p q)

/-- A contact must have exactly one incident run. -/
def tour (rs : List Run) (stops : List Point) (p : Point) : List (Point × Point) :=
  match exits rs p with
  | [q] => trace rs stops 24 p q
  | _ => []

/-- Check both the order of first returns and the absence of any missing dart. -/
def follows (rs : List Run) (pairs : List (Point × Point)) : Bool :=
  let stops := pairs.map Prod.fst
  let routes := pairs.map fun e => tour rs stops e.1
  pairs.all (fun e => (tour rs stops e.1).getLast?.map Prod.snd == some e.2) &&
    (darts rs).all (fun d => routes.flatten.contains d)

theorem follows_spec {rs : List Run} {pairs : List (Point × Point)} (h : follows rs pairs) :
    let stops := pairs.map Prod.fst
    (∀ e ∈ pairs, (tour rs stops e.1).getLast?.map Prod.snd = some e.2) ∧
    ∀ d ∈ darts rs, ∃ e ∈ pairs, d ∈ tour rs stops e.1 := by
  simp only [follows, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.mem_flatten, List.mem_map] at h
  refine ⟨h.1, fun d hd => ?_⟩
  obtain ⟨_, ⟨e, he, rfl⟩, hk⟩ := h.2 d hd
  exact ⟨e, he, hk⟩

/-- The gate runs realize the central and sector circles, including the two
separate sectors in the unary case. -/
theorem gate_follows (m : Shape) : follows (gate m) (gatePairs m) := by
  cases m <;> decide +kernel

/-- The signal runs realize all arm connections and the cyclic order of the
gap contacts. -/
theorem signal_follows (m : Shape) : follows (signal m) (signalPairs m) := by
  cases m <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
